// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/scanner"
	"go/token"
	"go/types"
	"io"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"code.hybscloud.com/koto/internal/paths"
	"code.hybscloud.com/koto/internal/process"
)

type packageInfo struct {
	Dir            string
	ImportPath     string
	Name           string
	Export         string
	GoFiles        []string
	IgnoredGoFiles []string
	InvalidGoFiles []string
	TestGoFiles    []string
	XTestGoFiles   []string
	EmbedFiles     []string
	CgoFiles       []string
	DepOnly        bool
	ImportMap      map[string]string
	Module         *struct{ GoVersion string }
	Error          *packageError
}

type packageError struct{ Pos, Err string }

// HostEvidence records structural typing, not a behavioral host refinement.
type HostEvidence struct {
	Package         string            `json:"package"`
	Methods         map[string]string `json:"methods"`
	Sources         map[string]string `json:"source_sha256"`
	GoBlock         string            `json:"go_block_sha256,omitempty"`
	Embedded        map[string]string `json:"embedded_sha256,omitempty"`
	EmbeddedOutputs map[string]string `json:"embedded_outputs,omitempty"`
	GOOS            string            `json:"goos"`
	GOARCH          string            `json:"goarch"`
}

// CheckHost checks the selected package and exact concrete method signatures.
// Dependencies must already be available; it neither installs nor downloads.
func CheckHost(ctx context.Context, dir, output string, code []byte, binding Binding) (HostEvidence, error) {
	return checkHost(ctx, dir, output, code, binding, EndpointABI)
}

// CheckPortHost checks ordinal arguments even for a user type named bool or unit.
func CheckPortHost(ctx context.Context, dir, output string, code []byte, binding Binding) (HostEvidence, error) {
	return checkHost(ctx, dir, output, code, binding, ProtocolABI)
}

// Line directives can map several tokens to one location or drop columns
// entirely. For diagnostics only, disable them without moving any tokens.
func diagnosticSource(code []byte) []byte {
	file := token.NewFileSet().AddFile("", -1, len(code))
	var lex scanner.Scanner
	lex.Init(file, code, nil, scanner.ScanComments)
	var source []byte
	for {
		at, tok, lit := lex.Scan()
		if tok == token.EOF {
			return source
		}
		if tok != token.COMMENT {
			continue
		}
		pos := file.PositionFor(at, false)
		if strings.HasPrefix(lit, "/*line ") || pos.Column == 1 && strings.HasPrefix(lit, "//line ") {
			if source == nil {
				source = bytes.Clone(code)
			}
			source[pos.Offset+2] = ' '
		}
	}
}

// The compiler names the overlay's backing file. The package loader can
// name the proposed output instead, with a separate position for the
// import or embed pattern that failed.
func (b Binding) buildDiagnostic(problem *packageError, candidate, output string, code []byte, abi HostABI) string {
	message := problem.Err
	if problem.Pos != "" {
		message = problem.Pos + ": " + message
	}
	base := filepath.Base(output)
	if !strings.Contains(message, filepath.Base(candidate)+":") && !strings.Contains(message, base+":") {
		return message
	}
	names := []string{candidate, output}
	// Match a shortened loader position only at the start. Another file
	// in the package can end in a space followed by the same basename.
	if strings.HasPrefix(message, base+":") {
		names = append(names, base)
	}
	if rel, err := filepath.Rel(filepath.Dir(output), candidate); err == nil {
		names = append(names, "."+string(filepath.Separator)+rel, rel)
	}
	var positions map[[2]int]token.Position
	if b.goHost != nil {
		positions = b.goHost.SourcePositions()
	}
	header := strings.Count(b.header(), "\n")
	// A diagnostic may cite another declaration on the same line. Translate
	// each location in the original text, including parenthesized references.
	var out strings.Builder
	var generated []token.Position
	start := 0
	coordinates := regexp.MustCompile(`:[0-9]+(:[0-9]+)?`)
	for _, span := range coordinates.FindAllStringIndex(message, -1) {
		prefix, ok := diagnosticPrefix(message[start:span[0]], names)
		if !ok {
			continue
		}
		out.WriteString(prefix)
		location := message[span[0]:span[1]]
		row, col, _ := strings.Cut(location[1:], ":")
		r, _ := strconv.Atoi(row)
		c, _ := strconv.Atoi(col)
		if src, found := positions[[2]int{r - header, c}]; found {
			out.WriteString(src.String())
		} else {
			out.WriteString("generated " + filepath.Base(output) + location)
			generated = append(generated, token.Position{Line: r, Column: c})
		}
		start = span[1]
	}
	out.WriteString(message[start:])
	if len(generated) == 0 {
		return out.String()
	}
	// Go may flag each use of a result rather than the call that produced it.
	// Add the required type once per affected method, keeping Go's details.
	for _, key := range b.failedActions(code, generated) {
		fmt.Fprintf(&out, "\n%s requires host.%s with signature %s", key, b.Methods[key], abi.signature(key))
	}
	return out.String()
}

// Match a whole path even when it contains spaces. A real package file
// named candidate.go must keep its own location.
func diagnosticPrefix(text string, names []string) (string, bool) {
	for _, name := range names {
		prefix, ok := strings.CutSuffix(text, name)
		if ok && (prefix == "" || strings.ContainsAny(prefix[len(prefix)-1:], " \t\n")) {
			return prefix, true
		}
	}
	return "", false
}

// Each action in Step occupies one switch case. Restrict the lookup to
// those cases, since authored helpers can also call a variable named host.
func (b Binding) failedActions(code []byte, locations []token.Position) []string {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "", code, parser.SkipObjectResolution)
	if err != nil {
		return nil
	}
	step, err := generatedStep(file)
	if err != nil {
		return nil
	}
	source := fset.File(step.Pos())
	var positions []token.Pos
	for _, loc := range locations {
		if loc.Line > 0 && loc.Line <= source.LineCount() && loc.Column > 0 {
			positions = append(positions, source.LineStart(loc.Line)+token.Pos(loc.Column-1))
		}
	}
	methods := make(map[string]bool)
	for node := range ast.Preorder(step) {
		clause, ok := node.(*ast.CaseClause)
		if !ok || !slices.ContainsFunc(positions, func(p token.Pos) bool { return clause.Pos() <= p && p < clause.End() }) {
			continue
		}
		for expr := range ast.Preorder(clause) {
			if method := hostMethod(expr); method != nil {
				methods[method.Sel.Name] = true
			}
		}
	}
	var keys []string
	for key, name := range b.Methods {
		if methods[name] {
			keys = append(keys, key)
		}
	}
	slices.Sort(keys)
	return keys
}

func checkHost(ctx context.Context, dir, output string, code []byte, binding Binding, abi HostABI) (HostEvidence, error) {
	var evidence HostEvidence
	dir, err := paths.Resolve(dir)
	if err != nil {
		return evidence, err
	}
	output = filepath.Join(dir, filepath.Base(output))
	command := func(args ...string) ([]byte, error) {
		cmd := process.Command(ctx, "go", args...)
		// Derive PWD from the resolved directory so Go sees the overlay
		// even when the caller entered the host through a symlink.
		cmd.Dir = dir
		cmd.Env = append(cmd.Environ(), "GOTOOLCHAIN=local", "GOPROXY=off", "GOSUMDB=off")
		var stderr bytes.Buffer
		cmd.Stderr = &stderr
		data, err := cmd.Output()
		if err != nil {
			return nil, fmt.Errorf("go %s: %w: %s", args[0], process.WithContextError(ctx, err), stderr.String())
		}
		return data, nil
	}
	data, err := command("env", "-json", "GOOS", "GOARCH", "GOFLAGS", "GOMODCACHE")
	if err != nil {
		return evidence, err
	}
	var target struct{ GOOS, GOARCH, GOFLAGS, GOMODCACHE string }
	if err := json.Unmarshal(data, &target); err != nil {
		return evidence, err
	}
	view, err := ReadBuildView(dir, target.GOFLAGS)
	if err != nil {
		return evidence, err
	}
	if _, replaced := view.overlay[output]; replaced {
		return evidence, fmt.Errorf("output path is replaced by the caller's Go overlay: %s", output)
	}
	stage, err := paths.MkdirTemp("koto-host-")
	if err != nil {
		return evidence, err
	}
	defer os.RemoveAll(stage)
	candidate := filepath.Join(stage, "candidate.go")
	dataFile := filepath.Join(stage, "data")
	outputs := hostOutputs{
		output:                 {"target", candidate},
		output + ".proof.lean": {"certificate", dataFile},
		output + ".json":       {"report", dataFile},
	}
	if view.overlayFile != "" {
		if err := outputs.checkInput(view.overlayFile); err != nil {
			return evidence, fmt.Errorf("host overlay: %w", err)
		}
	}
	if err := os.WriteFile(candidate, code, 0600); err != nil {
		return evidence, err
	}
	// Go checks the number and kind of embedded files. The report and proof
	// are checked separately. Their stand-in must never compile as Go.
	if err := os.WriteFile(dataFile, []byte("{}\n"), 0600); err != nil {
		return evidence, err
	}
	buildView := outputs.overlay(dir, view)
	// TMPDIR may be inside a directory selected by //go:embed. Go forbids
	// overlays in its module cache, where a module boundary stops the walk.
	if rel, err := filepath.Rel(target.GOMODCACHE, stage); err == nil && filepath.IsLocal(rel) {
		if err := os.WriteFile(filepath.Join(stage, "go.mod"), nil, 0600); err != nil {
			return evidence, err
		}
	} else {
		buildView[stage] = ""
	}
	overlayPath := filepath.Join(stage, "overlay.json")
	args := []string{"list", "-e", "-export", "-deps", "-overlay", overlayPath}
	// Go selects vendor or readonly by default. Preserve that source view,
	// but keep an explicit request for module updates readonly.
	if view.Mod == "mod" {
		args = append(args, "-mod=readonly")
	}
	// Only the original build decides acceptance. If the host fails and a
	// directive could hide its locations, ask Go for physical positions on
	// the same overlay. Keep the original error if the replay fails.
	buildError := func(info *packageInfo) *packageError {
		if binding.goHost == nil || info.DepOnly && info.Error.Pos == "" {
			return info.Error
		}
		src := diagnosticSource(code)
		if src == nil || os.WriteFile(candidate, src, 0600) != nil {
			return info.Error
		}
		// Go attaches a missing import's position to the dependency.
		data, err := command(append(args, "-json=ImportPath,Error", ".")...)
		if err != nil {
			return info.Error
		}
		decoder := json.NewDecoder(bytes.NewReader(data))
		for {
			var retry packageInfo
			if decoder.Decode(&retry) != nil {
				return info.Error
			}
			if retry.ImportPath == info.ImportPath && retry.Error != nil {
				return retry.Error
			}
		}
	}
	packages, err := outputs.listPackages(overlayPath, buildView, func() ([]byte, error) {
		return command(append(args, "-json", ".")...)
	})
	if err != nil {
		return evidence, err
	}
	archives := make(map[string]string)
	var root packageInfo
	for _, info := range packages {
		if info.Error != nil {
			message := binding.buildDiagnostic(buildError(&info), candidate, output, code, abi)
			return evidence, fmt.Errorf("host build %s: %s", info.ImportPath, message)
		}
		if info.Export != "" {
			archives[info.ImportPath] = info.Export
		}
		if !info.DepOnly {
			root = info
		}
	}
	if root.Name != binding.Package || len(root.GoFiles) < 2 && binding.goHost == nil {
		return evidence, fmt.Errorf("host must be an existing Go package named %q", binding.Package)
	}
	if len(root.CgoFiles) != 0 {
		return evidence, fmt.Errorf("cgo hosts are outside this binding fragment")
	}
	if !slices.Contains(root.GoFiles, filepath.Base(output)) {
		return evidence, fmt.Errorf("output filename is excluded by the active Go build environment: %s", output)
	}
	// Publishing the target or its companions must also preserve tests and
	// ignored sources. Go can exclude a file by name without opening it.
	for _, names := range [][]string{root.IgnoredGoFiles, root.TestGoFiles, root.XTestGoFiles} {
		for _, name := range names {
			if err := outputs.checkInput(view.Source(filepath.Join(dir, name))); err != nil && !os.IsNotExist(err) {
				return evidence, fmt.Errorf("host source %s: %w", name, err)
			}
		}
	}
	fset := token.NewFileSet()
	var files []*ast.File
	sources := make(map[string]string)
	for _, name := range root.GoFiles {
		path := filepath.Join(dir, name)
		if path == output {
			continue
		}
		backing := view.Source(path)
		if err := outputs.checkInput(backing); err != nil {
			return evidence, fmt.Errorf("host source %s: %w", name, err)
		}
		data, err := os.ReadFile(backing)
		if err != nil {
			return evidence, err
		}
		sources[name] = fmt.Sprintf("%x", sha256.Sum256(data))
		file, err := parser.ParseFile(fset, path, data, 0)
		if err != nil {
			return evidence, err
		}
		files = append(files, file)
	}
	generated, err := parser.ParseFile(fset, output, code, 0)
	if err != nil {
		return evidence, err
	}
	files = append(files, generated)
	config := types.Config{
		Sizes: types.SizesFor("gc", target.GOARCH),
		Importer: importer.ForCompiler(fset, "gc", func(path string) (io.ReadCloser, error) {
			if mapped := root.ImportMap[path]; mapped != "" {
				path = mapped
			}
			archive, found := archives[path]
			if !found {
				return nil, fmt.Errorf("no compiled export data for %q", path)
			}
			return os.Open(archive)
		}),
	}
	if root.Module != nil && root.Module.GoVersion != "" {
		config.GoVersion = "go" + root.Module.GoVersion
	}
	info := types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
		Scopes:     make(map[ast.Node]*types.Scope),
	}
	pkg, err := config.Check(root.ImportPath, fset, files, &info)
	if err != nil {
		return evidence, fmt.Errorf("host typing: %w", err)
	}
	// The target recognizer assigns these names their predeclared meanings.
	for _, name := range []string{"bool", "error", "uint32", "uint64", "true", "false", "nil"} {
		if pkg.Scope().Lookup(name) != nil || info.Scopes[generated].Lookup(name) != nil {
			return evidence, fmt.Errorf("host package shadows required predeclared identifier %q", name)
		}
	}
	object, ok := pkg.Scope().Lookup(binding.Host).(*types.TypeName)
	if !ok {
		return evidence, fmt.Errorf("host %q is not a named type", binding.Host)
	}
	named, ok := types.Unalias(object.Type()).(*types.Named)
	if !ok {
		return evidence, fmt.Errorf("host %q must be a concrete named type", binding.Host)
	}
	if _, isInterface := named.Underlying().(*types.Interface); isInterface {
		return evidence, fmt.Errorf("host interfaces are not admitted")
	}
	step, err := generatedStep(generated)
	if err != nil {
		return evidence, err
	}
	signatures, err := hostCallSignatures(step, types.NewPointer(named), &info)
	if err != nil {
		return evidence, err
	}
	evidence = HostEvidence{Package: root.ImportPath, Methods: make(map[string]string), Sources: sources, GOOS: target.GOOS, GOARCH: target.GOARCH}
	if binding.goHost != nil {
		evidence.GoBlock = fmt.Sprintf("%x", sha256.Sum256([]byte(binding.goHost.Declarations)))
	}
	for _, key := range slices.Sorted(maps.Keys(binding.Methods)) {
		method := binding.Methods[key]
		sig := signatures[method]
		if sig == nil {
			return evidence, fmt.Errorf("generated endpoint has no call to host method %s", method)
		}
		if want := abi.signature(key); !types.Identical(sig, want) {
			return evidence, fmt.Errorf("method %s has incompatible signature %s for %s, want %s", method, sig, key, want)
		}
		evidence.Methods[key] = types.TypeString(sig, nil)
	}
	if err := evidence.recordEmbeds(dir, outputs, root.EmbedFiles, view); err != nil {
		return evidence, err
	}
	return evidence, nil
}

func generatedStep(generated *ast.File) (*ast.FuncDecl, error) {
	if len(generated.Decls) < 2 {
		return nil, fmt.Errorf("expected generated machine and Step method")
	}
	step, ok := generated.Decls[len(generated.Decls)-1].(*ast.FuncDecl)
	if !ok || step.Recv == nil || step.Name.Name != "Step" {
		return nil, fmt.Errorf("expected generated Step method")
	}
	return step, nil
}

func hostMethod(node ast.Node) *ast.SelectorExpr {
	call, ok := node.(*ast.CallExpr)
	if !ok {
		return nil
	}
	method, ok := call.Fun.(*ast.SelectorExpr)
	if !ok || !ident(method.X, "host") {
		return nil
	}
	return method
}

// A generic method can have different instances in the host's own code.
// Only calls in the generated endpoint supply evidence for its bindings.
func hostCallSignatures(target *ast.FuncDecl, receiver types.Type, info *types.Info) (map[string]*types.Signature, error) {
	signatures := make(map[string]*types.Signature)
	for node := range ast.Preorder(target) {
		method := hostMethod(node)
		if method == nil {
			continue
		}
		name := method.Sel.Name
		selection := info.Selections[method]
		if selection == nil || selection.Kind() != types.MethodVal || len(selection.Index()) != 1 || !types.Identical(selection.Recv(), receiver) {
			return nil, fmt.Errorf("%s must be a direct concrete host method", name)
		}
		sig := info.TypeOf(method).(*types.Signature)
		if previous := signatures[name]; previous != nil && !types.Identical(previous, sig) {
			return nil, fmt.Errorf("host method %s has different signatures at endpoint calls", name)
		}
		signatures[name] = sig
	}
	return signatures, nil
}

type hostOutputs map[string]struct{ role, staged string }

// Go reads overlay backing files directly. Give dependencies the staged
// outputs wherever their overlay entries refer to those files.
func (outputs hostOutputs) overlay(dir string, view BuildView) map[string]string {
	build := maps.Clone(view.overlay)
	for name, file := range outputs {
		if _, supplied := view.overlay[name]; !supplied {
			build[name] = file.staged
		}
	}
	for name, backing := range view.overlay {
		if backing == "" {
			continue
		}
		// Keep host sources intact for Go's selection and checkInput below.
		if filepath.Dir(name) == dir && strings.HasSuffix(name, ".go") {
			continue
		}
		entry, err := outputs.resolve(backing)
		if file, ok := outputs[entry]; err == nil && ok {
			build[name] = file.staged
		}
	}
	return build
}

// Go applies overlays by filename, before following symbolic links. A
// dependency can therefore read an old machine through a different name.
// Recompute imports, errors and exports whenever we discover such a name.
func (outputs hostOutputs) listPackages(path string, build map[string]string, list func() ([]byte, error)) ([]packageInfo, error) {
	for {
		overlay, err := json.Marshal(struct{ Replace map[string]string }{build})
		if err != nil {
			return nil, err
		}
		if err := os.WriteFile(path, overlay, 0600); err != nil {
			return nil, err
		}
		data, err := list()
		if err != nil {
			return nil, err
		}
		decoder := json.NewDecoder(bytes.NewReader(data))
		var packages []packageInfo
		before := len(build)
		for {
			var info packageInfo
			if err := decoder.Decode(&info); err == io.EOF {
				break
			} else if err != nil {
				return nil, err
			}
			if info.DepOnly {
				outputs.linkSources(build, &info)
			}
			packages = append(packages, info)
		}
		if len(build) == before {
			return packages, nil
		}
	}
}

func (outputs hostOutputs) linkSources(build map[string]string, pkg *packageInfo) {
	// A directory link exposes a new output before Go can list it. On
	// replacement the file itself looks regular under both package paths.
	if dir, err := filepath.EvalSymlinks(pkg.Dir); err == nil && dir != pkg.Dir {
		for name, file := range outputs {
			alias := filepath.Join(pkg.Dir, filepath.Base(name))
			if _, mapped := build[alias]; !mapped && filepath.Dir(name) == dir {
				build[alias] = file.staged
			}
		}
	}
	// A first build leaves a dangling link in InvalidGoFiles. An old build
	// constraint can put the same source in IgnoredGoFiles.
	for _, files := range [][]string{pkg.GoFiles, pkg.CgoFiles, pkg.IgnoredGoFiles, pkg.InvalidGoFiles} {
		for _, name := range files {
			path := filepath.Join(pkg.Dir, name)
			if _, mapped := build[path]; mapped {
				continue
			}
			info, err := os.Lstat(path)
			if err != nil || info.Mode()&os.ModeSymlink == 0 {
				continue
			}
			entry, err := outputs.resolve(path)
			if file, ok := outputs[entry]; err == nil && ok {
				build[path] = file.staged
			}
		}
	}
}

// Resolve links only up to the first output entry. Publication replaces that
// entry even if it is a symlink. A separate hard link keeps its old contents.
func (outputs hostOutputs) resolve(path string) (string, error) {
	var links []string
	for {
		entry, err := paths.Entry(path)
		if err != nil {
			return "", err
		}
		if _, ok := outputs[entry]; ok {
			return entry, nil
		}
		info, err := os.Lstat(entry)
		if err != nil || info.Mode()&os.ModeSymlink == 0 {
			return entry, err
		}
		if slices.Contains(links, entry) {
			return "", fmt.Errorf("symbolic link cycle at %s", entry)
		}
		links = append(links, entry)
		path, err = os.Readlink(entry)
		if err != nil {
			return "", err
		}
		if !filepath.IsAbs(path) {
			dir, _ := filepath.Split(entry)
			path = dir + path
		}
	}
}

func (outputs hostOutputs) checkInput(path string) error {
	entry, err := outputs.resolve(path)
	if err != nil {
		return err
	}
	if _, ok := outputs[entry]; ok {
		return fmt.Errorf("output %q would overwrite input %q", entry, path)
	}
	return nil
}

// Keep Go's package-relative names even when several names select one file.
func (e *HostEvidence) recordEmbeds(dir string, outputs hostOutputs, names []string, view BuildView) error {
	if len(names) == 0 {
		return nil
	}
	e.Embedded = make(map[string]string, len(names))
	e.EmbeddedOutputs = make(map[string]string)
	for _, name := range names {
		backing, err := outputs.resolve(view.Source(filepath.Join(dir, name)))
		if err != nil {
			return fmt.Errorf("embedded host file %s: %w", name, err)
		}
		if file, ok := outputs[backing]; ok {
			e.EmbeddedOutputs[name] = file.role
			continue
		}
		digest, ok := e.Sources[name]
		if !ok {
			digest, err = fileDigest(backing)
			if err != nil {
				return fmt.Errorf("embedded host file %s: %w", name, err)
			}
		}
		e.Embedded[name] = digest
	}
	return nil
}

func fileDigest(path string) (string, error) {
	file, err := os.Open(path)
	if err != nil {
		return "", err
	}
	defer file.Close()
	hash := sha256.New()
	if _, err := io.Copy(hash, file); err != nil {
		return "", err
	}
	return fmt.Sprintf("%x", hash.Sum(nil)), nil
}
