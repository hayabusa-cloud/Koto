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
	"go/token"
	"go/types"
	"io"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"code.hybscloud.com/koto/internal/process"
)

type packageInfo struct {
	ImportPath string
	Name       string
	Export     string
	GoFiles    []string
	EmbedFiles []string
	CgoFiles   []string
	DepOnly    bool
	ImportMap  map[string]string
	Module     *struct{ GoVersion string }
	Error      *struct{ Err string }
}

// HostEvidence records structural typing, not a behavioral host refinement.
type HostEvidence struct {
	Package         string            `json:"package"`
	Methods         map[string]string `json:"methods"`
	Sources         map[string]string `json:"source_sha256"`
	Embedded        map[string]string `json:"embedded_sha256,omitempty"`
	EmbeddedOutputs map[string]string `json:"embedded_outputs,omitempty"`
	GOOS            string            `json:"goos"`
	GOARCH          string            `json:"goarch"`
}

func goEnvironment() []string {
	var env []string
	for _, value := range os.Environ() {
		key, _, _ := strings.Cut(value, "=")
		if key != "GOTOOLCHAIN" && key != "GOPROXY" && key != "GOSUMDB" {
			env = append(env, value)
		}
	}
	return append(env, "GOTOOLCHAIN=local", "GOPROXY=off", "GOSUMDB=off")
}

// CheckHost checks the selected package and exact concrete method signatures.
// Dependencies must already be available; it neither installs nor downloads.
func CheckHost(ctx context.Context, dir, output string, code []byte, binding Binding) (HostEvidence, error) {
	return checkHost(ctx, dir, output, code, binding, false)
}

// CheckPortHost checks ordinal arguments even for a user type named bool or unit.
func CheckPortHost(ctx context.Context, dir, output string, code []byte, binding Binding) (HostEvidence, error) {
	return checkHost(ctx, dir, output, code, binding, true)
}

func checkHost(ctx context.Context, dir, output string, code []byte, binding Binding, port bool) (HostEvidence, error) {
	var evidence HostEvidence
	dir, err := filepath.EvalSymlinks(dir)
	if err != nil {
		return evidence, err
	}
	dir, err = filepath.Abs(dir)
	if err != nil {
		return evidence, err
	}
	output = filepath.Join(dir, filepath.Base(output))
	env := goEnvironment()
	command := func(args ...string) ([]byte, error) {
		cmd := process.Command(ctx, "go", args...)
		cmd.Dir, cmd.Env = dir, env
		var stderr bytes.Buffer
		cmd.Stderr = &stderr
		data, err := cmd.Output()
		if err != nil {
			return nil, fmt.Errorf("go %s: %w: %s", args[0], err, stderr.String())
		}
		return data, nil
	}
	data, err := command("env", "-json", "GOOS", "GOARCH", "GOFLAGS")
	if err != nil {
		return evidence, err
	}
	var target struct{ GOOS, GOARCH, GOFLAGS string }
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
	stage, err := os.MkdirTemp("", "koto-host-")
	if err != nil {
		return evidence, err
	}
	defer os.RemoveAll(stage)
	candidate := filepath.Join(stage, "candidate.go")
	if err := os.WriteFile(candidate, code, 0600); err != nil {
		return evidence, err
	}
	// Let Go resolve embed patterns against the files that compile publishes.
	// The two companions are opaque data to Go's type checker. Their contents
	// are checked separately, and the caller's explicit overlays still apply.
	buildView := maps.Clone(view.overlay)
	buildView[output] = candidate
	for _, suffix := range []string{".json", ".proof.lean"} {
		if _, supplied := view.overlay[output+suffix]; !supplied {
			buildView[output+suffix] = candidate
		}
	}
	overlay, err := json.Marshal(struct{ Replace map[string]string }{buildView})
	if err != nil {
		return evidence, err
	}
	overlayPath := filepath.Join(stage, "overlay.json")
	if err := os.WriteFile(overlayPath, overlay, 0600); err != nil {
		return evidence, err
	}
	args := make([]string, 0, 9)
	args = append(args, "list", "-e", "-deps", "-export", "-json", "-overlay", overlayPath)
	// Go selects vendor or readonly by default. Preserve that source view,
	// but keep an explicit request for module updates readonly.
	if view.Mod == "mod" {
		args = append(args, "-mod=readonly")
	}
	data, err = command(append(args, ".")...)
	if err != nil {
		return evidence, err
	}
	decoder := json.NewDecoder(bytes.NewReader(data))
	archives := make(map[string]string)
	var root packageInfo
	for {
		var info packageInfo
		if err := decoder.Decode(&info); err == io.EOF {
			break
		} else if err != nil {
			return evidence, err
		}
		if info.Error != nil {
			return evidence, fmt.Errorf("host build %s: %s", info.ImportPath, info.Error.Err)
		}
		if info.Export != "" {
			archives[info.ImportPath] = info.Export
		}
		if !info.DepOnly {
			root = info
		}
	}
	if root.Name != binding.Package || len(root.GoFiles) < 2 {
		return evidence, fmt.Errorf("host must be an existing Go package named %q", binding.Package)
	}
	if len(root.CgoFiles) != 0 {
		return evidence, fmt.Errorf("cgo hosts are outside this binding fragment")
	}
	if !slices.Contains(root.GoFiles, filepath.Base(output)) {
		return evidence, fmt.Errorf("output filename is excluded by the active Go build environment: %s", output)
	}
	fset := token.NewFileSet()
	var files []*ast.File
	sources := make(map[string]string)
	for _, name := range root.GoFiles {
		path := filepath.Join(dir, name)
		if filepath.Clean(path) == filepath.Clean(output) {
			continue
		}
		data, err := os.ReadFile(view.Source(path))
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
	}
	pkg, err := config.Check(root.ImportPath, fset, files, &info)
	if err != nil {
		return evidence, fmt.Errorf("host typing: %w", err)
	}
	// The target recognizer assigns these names their predeclared meanings.
	for _, name := range []string{"bool", "error", "uint32", "uint64", "true", "false", "nil"} {
		if pkg.Scope().Lookup(name) != nil {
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
	signatures, err := hostCallSignatures(generated, types.NewPointer(named), &info)
	if err != nil {
		return evidence, err
	}
	evidence = HostEvidence{Package: root.ImportPath, Methods: make(map[string]string), Sources: sources, GOOS: target.GOOS, GOARCH: target.GOARCH}
	for key, method := range binding.Methods {
		sig := signatures[method]
		if sig == nil {
			return evidence, fmt.Errorf("generated endpoint has no call to host method %s", method)
		}
		var parameters []types.Type
		if !port && key == "send.bool" {
			parameters = []types.Type{types.Typ[types.Bool]}
		} else if port && strings.HasPrefix(key, "send.") {
			parameters = []types.Type{types.Typ[types.Uint32]}
		}
		results := []types.Type{types.Typ[types.Uint64], types.Universe.Lookup("error").Type()}
		if !port && key == "recv.bool" {
			results = append([]types.Type{types.Typ[types.Bool]}, results...)
		} else if port && strings.HasPrefix(key, "recv.") {
			results = append([]types.Type{types.Typ[types.Uint32]}, results...)
		}
		if sig.Variadic() || !tupleMatches(sig.Params(), parameters) || !tupleMatches(sig.Results(), results) {
			return evidence, fmt.Errorf("method %s has incompatible signature %s for %s", method, sig, key)
		}
		evidence.Methods[key] = types.TypeString(sig, nil)
	}
	if err := evidence.recordEmbeds(dir, output, root.EmbedFiles, view); err != nil {
		return evidence, err
	}
	return evidence, nil
}

// A generic method can have different instances in the host's own code.
// Only calls in the generated endpoint supply evidence for its bindings.
func hostCallSignatures(target *ast.File, receiver types.Type, info *types.Info) (map[string]*types.Signature, error) {
	signatures := make(map[string]*types.Signature)
	for node := range ast.Preorder(target) {
		call, ok := node.(*ast.CallExpr)
		if !ok {
			continue
		}
		method, ok := call.Fun.(*ast.SelectorExpr)
		if !ok || !ident(method.X, "host") {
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

// Keep Go's package-relative names even when several names select one file.
func (e *HostEvidence) recordEmbeds(dir, output string, names []string, view BuildView) error {
	if len(names) == 0 {
		return nil
	}
	e.Embedded = make(map[string]string, len(names))
	e.EmbeddedOutputs = make(map[string]string)
	outputs := map[string]string{output: "target", output + ".proof.lean": "certificate", output + ".json": "report"}
	for _, name := range names {
		logical := filepath.Join(dir, name)
		backing := view.Source(logical)
		if _, generated := outputs[backing]; !generated && backing != logical {
			// Go follows symlinks in the backing path of an explicit overlay.
			resolved, err := filepath.EvalSymlinks(backing)
			if err != nil {
				return fmt.Errorf("embedded host file %s: %w", name, err)
			}
			backing = resolved
		}
		if role, ok := outputs[backing]; ok {
			e.EmbeddedOutputs[name] = role
			continue
		}
		digest, ok := e.Sources[name]
		if !ok {
			var err error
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

func tupleMatches(tuple *types.Tuple, want []types.Type) bool {
	if tuple.Len() != len(want) {
		return false
	}
	for i, t := range want {
		if !types.Identical(tuple.At(i).Type(), t) {
			return false
		}
	}
	return true
}
