// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"bytes"
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"time"
	"unicode"

	"code.hybscloud.com/koto"
	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/paths"
	"code.hybscloud.com/koto/internal/verify"
)

// A first proof can require a full build and audit of the embedded Lean library.
const defaultProofTimeout = 30 * time.Minute

func main() {
	if err := run(os.Args[1:]); err != nil {
		fmt.Fprintln(os.Stderr, "koto:", err)
		os.Exit(1)
	}
}

func reportf(format string, args ...any) error {
	_, err := fmt.Printf(format, args...)
	return err
}

func readInput(path string) ([]byte, error) {
	if path == "-" {
		return io.ReadAll(os.Stdin)
	}
	return os.ReadFile(path)
}

func readProgramInputs(path, from, routes string) (current, companion []byte, err error) {
	if from != "" && routes != "" {
		return nil, nil, fmt.Errorf("select only one of -from and -routes")
	}
	side := from
	if routes != "" {
		if routes != "-" && filepath.Ext(routes) != ".json" {
			return nil, nil, fmt.Errorf("-routes requires a .json policy or '-'")
		}
		side = routes
	} else if from != "" && from != "-" && filepath.Ext(from) != ".kir" {
		return nil, nil, fmt.Errorf("-from requires a previous .kir utility or '-'")
	}
	if side != "" {
		if side == "-" && path == "-" {
			return nil, nil, fmt.Errorf("only one utility can come from stdin")
		}
		companion, err = readInput(side)
		if err != nil {
			return nil, nil, err
		}
	}
	current, err = readInput(path)
	return current, companion, err
}

// Empty string flags must not silently select another operation. A flag.Func
// validates its argument during parsing and has no stored value to inspect here.
func parsePathFlags(flags *flag.FlagSet, args []string) error {
	if err := flags.Parse(args); err != nil {
		return err
	}
	var err error
	flags.Visit(func(f *flag.Flag) {
		if value, ok := f.Value.(flag.Getter); ok && err == nil && value.Get() == "" {
			kind := "path"
			switch f.Name {
			case "role", "package", "transport":
				kind = "name"
			}
			err = fmt.Errorf("-%s requires a nonempty %s", f.Name, kind)
		}
	})
	return err
}

// A target must name executable source even when its bytes match the proof.
func checkTargetName(path string) error {
	ext := filepath.Ext(path)
	if err := verify.CheckTargetExtension(ext); err != nil {
		return fmt.Errorf("%q: %w", path, err)
	}
	name := filepath.Base(path)
	switch ext {
	case ".go":
		// The concrete host check also tests membership in the active build.
		first := rune(name[0])
		if first == '.' || first == '_' {
			return fmt.Errorf("Go ignores %q because the filename starts with %q", path, first)
		}
		// Go's package loader restricts only the first byte when it is ASCII.
		if first <= unicode.MaxASCII && !unicode.IsLetter(first) && !unicode.IsDigit(first) {
			return fmt.Errorf("Go rejects %q because the filename starts with %q\n  Start the filename with a letter or digit", path, first)
		}
	case ".ts":
		if strings.Contains(name, ".d.") {
			return fmt.Errorf("TypeScript treats %q as a declaration file\n  Choose a .ts filename without %q", path, ".d.")
		}
	}
	return nil
}

// Resolve the package and the target's parent in filesystem order. The
// final name is the entry to publish, even when it is itself a symlink.
func resolveHostTarget(host, output string) (string, string, error) {
	dir, err := paths.Resolve(host)
	if err != nil {
		return "", "", err
	}
	target, err := paths.Entry(output)
	if err != nil {
		return "", "", err
	}
	if filepath.Dir(target) != dir || strings.HasSuffix(target, "_test.go") {
		return "", "", fmt.Errorf("target must be a non-test Go file directly inside the host package")
	}
	return dir, target, nil
}

func run(args []string) error {
	if len(args) == 0 {
		return fmt.Errorf("expected a command; run 'koto help' for usage")
	}
	command, args := args[0], args[1:]
	if command == "help" {
		switch len(args) {
		case 0:
			return printRootHelp()
		case 1:
			command, args = args[0], []string{"-h"}
		default:
			return errors.New("usage: " + helpUsage)
		}
	}
	if len(args) == 0 && (command == "-h" || command == "--help") {
		return printRootHelp()
	}
	switch command {
	case "guide":
		if len(args) == 0 {
			_, err := io.WriteString(os.Stdout, koto.AgentGuide())
			return err
		}
		if len(args) == 1 && (args[0] == "-h" || args[0] == "--help") {
			return reportf("Usage: %s\nPrint the packaged guide and host runtime setup.\n", guideUsage)
		}
		return errors.New("usage: " + guideUsage)
	case "doctor":
		return doctor(args)
	case "fmt":
		return formatSource(args)
	case "infer":
		return inferConstructor(args)
	case "link":
		return linkEndpoints(args)
	case "specialize":
		return specializePure(args)
	case "refine":
		return refineSource(args)
	case "relocate":
		return relocateEndpoint(args)
	case "handoff":
		return handoff(args)
	case "ir", "check", "compile", "trace":
		return runEndpoint(command, args)
	default:
		return fmt.Errorf("unknown command %q; run 'koto help' for usage", command)
	}
}

func runEndpoint(command string, args []string) error {
	flags := commandFlags(command)
	var bindingPath, host, output, target, against, events, admission, issuer, replacement, retryPolicy, edit, traceProof, updates string
	var jsonOutput, checkIR, compact, portable bool
	var maxSilent *uint64
	var utility utilityOptions
	if command == "ir" {
		flags.BoolVar(&compact, "compact", false, "share equivalent recurring addresses")
		flags.StringVar(&output, "o", "", "portable .kir output with an adjacent Lean proof (required)")
		flags.BoolVar(&checkIR, "check", false, "check the saved image and its proof against the input without rewriting them")
	}
	if command == "check" {
		flags.BoolVar(&jsonOutput, "json", false, "report checked source, remaining obligations, required Go signatures, and proof identity as JSON")
	}
	if command == "trace" {
		flags.StringVar(&admission, "admission", "", "physical resource admission contract JSON")
		flags.StringVar(&issuer, "issuer", "", "derive physical borrowing routes from Go issuer source")
		flags.StringVar(&replacement, "next-issuer", "", "replacement Go issuer for the same incarnation")
		flags.StringVar(&traceProof, "proof", "", "write the checked execution certificate to a .lean file")
		flags.StringVar(&retryPolicy, "retry-policy", "", "check a candidate worker policy at the recorded cutover and retry budget")
		flags.StringVar(&edit, "edit", "", "check whether the proposed `body.koto` can reuse the current instruction")
		flags.StringVar(&events, "events", "", "reported execution trace JSON (required)")
		flags.StringVar(&updates, "updates", "", "derive protocol report updates for a finite population and symbol budgets")
	}
	if command == "compile" || command == "check" {
		utility.register(flags)
		flags.Func("max-silent", "maximum consecutive internal reductions in a recurring role", func(value string) error {
			n, err := strconv.ParseUint(value, 10, 64)
			if err != nil {
				return fmt.Errorf("expected a nonnegative integer")
			}
			maxSilent = &n
			return nil
		})
		flags.BoolVar(&portable, "portable", false, "project a Go endpoint without its embedded Go host")
		flags.StringVar(&against, "against", "", "require a reference service's laws and initial state in the proof")
		flags.StringVar(&bindingPath, "binding", "", "concrete Go host binding JSON")
		flags.StringVar(&host, "host", "", "Go host package directory")
		if command == "compile" {
			flags.StringVar(&target, "target", "", "go (default), cpp, cs, ts or wasm")
			flags.StringVar(&output, "o", "", "output file (default source_koto plus the target extension)")
		} else {
			flags.StringVar(&output, "target", "", "recheck a generated artifact and its evidence without writing")
		}
	}
	timeout := flags.Duration("timeout", defaultProofTimeout, "compilation and proof-checking timeout")
	if err := parsePathFlags(flags, args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return printEndpointHelp(flags)
		}
		return fmt.Errorf("%s: %w; run 'koto %s -h' for usage", command, err, command)
	}
	if flags.NArg() != 1 {
		return fmt.Errorf("%s requires one input file or '-' after all flags", command)
	}
	if *timeout <= 0 {
		return fmt.Errorf("timeout must be positive")
	}
	if command == "ir" && filepath.Ext(output) != ".kir" {
		return fmt.Errorf("ir requires -o with a .kir output path")
	}
	sourcePath := flags.Arg(0)
	if against != "" && filepath.Ext(against) != ".koto" {
		return fmt.Errorf("-against requires a .koto reference service")
	}
	replay := command == "check" && output != ""
	if replay && jsonOutput {
		return fmt.Errorf("-json is for source checks, omit -target")
	}
	if command == "check" && !replay && (bindingPath != "" || host != "") {
		return fmt.Errorf("check requires -target to recheck a Go host binding")
	}
	defaultOutput := command == "compile" && output == ""
	if command == "compile" {
		var err error
		output, err = compileOutput(sourcePath, output, target, host)
		if err != nil {
			return err
		}
	} else if replay {
		if ext := targetSuffix(output); ext != "" {
			return fmt.Errorf("check -target expects a generated file such as player%[1]s\n  To create it, use koto compile -o player%[1]s", ext)
		}
	}
	artifactRequested := command == "compile" || replay
	if artifactRequested {
		if (bindingPath == "") != (host == "") {
			return fmt.Errorf("supply -binding and -host together")
		}
		if host != "" && (filepath.Ext(output) != ".go" || strings.HasSuffix(output, "_test.go")) {
			return fmt.Errorf("-host requires a non-test Go file")
		}
	}
	if portable && (host != "" || filepath.Ext(output) != ".go") {
		return fmt.Errorf("-portable requires a Go target without -binding or -host")
	}
	utilityOnly, err := utility.requireImage(flags, output)
	if err != nil {
		return err
	}
	// The flags or the image itself can select a utility. Report the same
	// conflict as soon as we know which kind of input the caller supplied.
	var utilityConflict string
	switch {
	case maxSilent != nil:
		utilityConflict = "-max-silent requires a recurring role"
	case host != "" || against != "" || portable:
		utilityConflict = "utility images do not accept host or service options"
	}
	if utilityOnly && utilityConflict != "" {
		return errors.New(utilityConflict)
	}
	// A utility binding already has a checked JSON output path.
	if artifactRequested && utility.module == "" {
		if err := checkTargetName(output); err != nil {
			return err
		}
	}
	// Only a named source can select an implicit Go host. Reject known
	// portable output conflicts before reading the program or its companion.
	if host != "" {
		host, output, err = resolveHostTarget(host, output)
		if err != nil {
			return err
		}
	} else if command == "compile" && (portable || utilityOnly || sourcePath == "-") {
		if err := checkProjectionOutput(output, false); err != nil {
			return err
		}
	}
	tracePolicy := admission != "" || issuer != "" || retryPolicy != ""
	if command == "trace" {
		if events == "" {
			return fmt.Errorf("trace requires -events")
		}
		if traceProof != "" && filepath.Ext(traceProof) != ".lean" {
			return fmt.Errorf("-proof requires a .lean file")
		}
		if replacement != "" && issuer == "" {
			return fmt.Errorf("-next-issuer requires -issuer")
		}
		if updates != "" && (edit != "" || tracePolicy) {
			return fmt.Errorf("-updates selects a protocol trace and cannot be combined with -edit, -admission, -issuer or -retry-policy")
		}
	}
	data, companion, err := readProgramInputs(sourcePath, utility.from, utility.routes)
	if err != nil {
		return err
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	if artifactRequested {
		if lang.IsUtilityImage(sourcePath, data) {
			if utilityConflict != "" {
				return errors.New(utilityConflict)
			}
			return utility.project(ctx, sourcePath, output, data, companion, replay)
		}
		if utility.block != "" {
			return fmt.Errorf("-block requires a koto/roles/1 role body")
		}
		if utilityOnly {
			return fmt.Errorf("-bind and -fuel require a utility image")
		}
	}
	port, err := lang.ReadProtocol(sourcePath, data)
	if err != nil {
		return err
	}
	if port != nil && command == "trace" {
		if edit != "" {
			return fmt.Errorf("-edit requires a finite endpoint")
		}
		if tracePolicy {
			return fmt.Errorf("protocol traces take the loan and worker history in -events")
		}
		return tracePort(ctx, port, data, sourcePath, events, updates, traceProof)
	}
	if updates != "" {
		return fmt.Errorf("-updates requires a protocol")
	}
	if command == "ir" {
		if port == nil {
			return exportIR(ctx, sourcePath, output, data, checkIR, compact)
		}
		if compact {
			return fmt.Errorf("-compact requires a recurring role")
		}
	}
	var endpoint lang.Endpoint
	var role *lang.Role
	if port == nil {
		endpoint, role, err = lang.ReadProgram(sourcePath, data)
		if err != nil {
			return err
		}
	}
	if maxSilent != nil {
		if role == nil {
			return fmt.Errorf("-max-silent requires a recurring role")
		}
		if uint64(role.MaxSilent) > *maxSilent {
			return fmt.Errorf("role %s exceeds -max-silent %d (minimum %d)\n  %s", role.Name, *maxSilent, role.MaxSilent, role.SilentExample())
		}
	}
	if against != "" {
		if role == nil || role.Contract == nil {
			return fmt.Errorf("-against requires a service")
		}
		reference, err := os.ReadFile(against)
		if err != nil {
			return err
		}
		required, err := lang.ReadRole(against, reference)
		if err != nil {
			return err
		}
		role, err = role.WithContract(required)
		if err != nil {
			return err
		}
	}
	if artifactRequested {
		embedded := endpoint.GoHost != nil || port != nil && port.GoHost != nil
		if host == "" && !portable && embedded && filepath.Ext(output) == ".go" {
			if sourcePath == "-" {
				return fmt.Errorf("Go blocks on stdin require -binding and -host")
			}
			host, output, err = resolveHostTarget(parentDir(sourcePath), output)
			if err != nil {
				return err
			}
			bindingPath = filepath.Join(host, "host.json")
		}
		if host == "" {
			certificate, description, err := endpointProjection(port, endpoint, role, data)
			if err != nil {
				return err
			}
			return emitProjection(ctx, proofEntry(role), certificate, description, [][]byte{data}, output, replay, sourcePath, against)
		}
		bindingPath = namedInput(bindingPath)
		if defaultOutput {
			if err := checkRecordedPair(output); err != nil {
				return fmt.Errorf("%w\n  Restore the previous build, or back up your edits and choose -o explicitly to replace it", err)
			}
		}
	}
	if port != nil {
		return runPort(ctx, port, command, sourcePath, output, host, bindingPath, data, checkIR, jsonOutput)
	}
	if command == "trace" {
		if role != nil {
			if edit != "" {
				return fmt.Errorf("-edit requires a finite endpoint")
			}
			if tracePolicy {
				return fmt.Errorf("admission, issuer and retry policy flags require a sequence or branch trace")
			}
			return traceRole(ctx, role, data, sourcePath, events, traceProof)
		}
		return checkTrace(ctx, endpoint, data, sourcePath, events, admission, issuer, replacement, retryPolicy, edit, traceProof)
	}
	program := endpoint.Program
	var tree *lang.Tree
	var out lang.BranchResult
	var graph []lang.Instruction
	var image []byte
	if endpoint.Image != nil {
		image = data
	}
	if role != nil {
		graph, out.Type = role.Code, lang.Unit
	} else {
		tree, out, err = endpoint.Check()
		if err != nil {
			return err
		}
		graph = endpoint.Graph(tree)
	}
	residual := out.Residual
	if command == "check" && !replay {
		if role != nil {
			return checkRole(ctx, sourcePath, data, role, image, jsonOutput, against)
		}
		var certificate string
		count, unit := len(program.Actions), "action"
		if graph != nil {
			certificate = graphCertificate(endpoint, tree, out, graph)
			count, unit = len(graph), "graph instruction"
		} else {
			certificate = lang.Certificate(endpoint, residual, program.Actions)
		}
		proof, err := verify.CheckImage(ctx, certificate, image)
		if err != nil {
			return err
		}
		if jsonOutput {
			if graph != nil {
				return reportBranchCheck(sourcePath, data, endpoint, out, graph, proof)
			}
			return reportCheck(sourcePath, data, program, residual, proof)
		}
		if count != 1 {
			unit += "s"
		}
		return reportf("checked %s: %d %s\nat return: %s\n%s",
			sourcePath, count, unit, residualSummary(residual), hostNotice(program.GoHost))
	}
	bindingData, err := os.ReadFile(bindingPath)
	if err != nil {
		return err
	}
	binding, err := gogen.ReadBinding(bytes.NewReader(bindingData), program, graph)
	if err != nil {
		return fmt.Errorf("binding %s: %w", bindingPath, err)
	}
	var code []byte
	direct, straight := program.Direct(tree)
	useDirect := role == nil && image == nil && straight
	if replay {
		code, err = os.ReadFile(output)
		if err == nil {
			code, err = binding.MachineCode(code)
		}
	} else if useDirect {
		code, err = gogen.GenerateDirect(direct, binding)
	} else {
		code, err = gogen.GenerateGraph(program, binding, out.Type, graph)
	}
	if err != nil {
		return err
	}
	var certificate string
	var count int
	unit := "actions"
	if graph != nil {
		var recovered []lang.Instruction
		if useDirect {
			recovered, err = gogen.RecognizeDirectGraph(code, direct, binding)
		} else {
			recovered, err = gogen.RecognizeGraph(code, program, binding, out.Type, len(graph))
		}
		if err != nil {
			return err
		}
		if !lang.SameGraph(graph, recovered) {
			return fmt.Errorf("Go target differs from the checked endpoint graph")
		}
		if role != nil {
			certificate = role.Certificate(recovered, false, false)
		} else {
			certificate = lang.BranchCertificate(endpoint, tree, out, recovered)
		}
		count, unit = len(recovered), "graph instructions"
	} else {
		actions, err := gogen.RecognizeDirect(code, program, binding)
		if err != nil {
			return err
		}
		certificate, count = lang.Certificate(endpoint, residual, actions), len(actions)
	}
	code, err = binding.WithHost(code)
	if err != nil {
		return err
	}
	certificate = endpoint.HostCertificate(certificate, role, graph != nil, useDirect, bindingData, code)
	var saved evidence
	if replay {
		stored, err := os.ReadFile(output + ".proof.lean")
		if err != nil {
			return err
		}
		saved, err = readEvidence(output + ".json")
		if err != nil {
			return err
		}
		if string(stored) != certificate {
			if err := saved.checkArtifacts(verify.Digest(data), verify.Digest(bindingData), verify.Digest(code)); err != nil {
				return err
			}
			return fmt.Errorf("certificate does not match the canonical source/target claim")
		}
	}
	typed, err := gogen.CheckHost(ctx, host, output, code, binding)
	if err != nil {
		return err
	}
	record := currentEvidence(data, bindingData, code, typed, residual)
	if role != nil {
		record.Format = "koto/role-go/1"
		record.Guarantees = append(roleChecks(role), "direct Go graph recovered from the artifact", "concrete Go host signatures")
	} else if graph != nil {
		record.Format = "koto/F_branch/3"
		record.Guarantees = []string{"all-arm source typing and uniform residuals", "checked surface specialization", "recovered control graph represents the specialized source", "same-reply surface execution and exact returned values", "abstract machine preservation and returned type/residual", "conditional polling bound by maximum path length", "direct Go control skeleton", "concrete Go host signatures"}
		if program.HasDelimitedControl() {
			record.Guarantees = append(record.Guarantees, frameCheck)
		}
		if image != nil {
			record.Format = "koto/ir-go/1"
		}
		record.Guarantees = appendLayoutChecks(record.Guarantees, graph, image != nil)
	}
	record.Guarantees = append(record.Guarantees, "independent Lean replay of source bytes and bound Go method")
	record.Assumptions = append(record.Assumptions, sourceAssumption)
	record.recordGoBlock()
	if replay {
		record.Proof, err = verify.Identity(certificate)
		if err != nil {
			return err
		}
		if err := saved.matches(record); err != nil {
			return err
		}
	}
	record.Proof, err = proofEntry(role).CheckImage(ctx, certificate, image)
	if err != nil {
		return err
	}
	if replay {
		if err := saved.matches(record); err != nil {
			return err
		}
		return reportf("verified %s: %d %s; current artifacts, Lean, and Go checks passed\n", output, count, unit)
	}
	metadata, err := record.CanonicalBytes()
	if err != nil {
		return err
	}
	files := []artifact{{output, code}, {output + ".proof.lean", []byte(certificate)}, {output + ".json", metadata}}
	if err := writeArtifacts(files, sourcePath, bindingPath, against); err != nil {
		return err
	}
	return reportf("compiled %s: %d %s; Lean and Go checks passed\n", output, count, unit)
}

func graphCertificate(e lang.Endpoint, t *lang.Tree, out lang.BranchResult, code []lang.Instruction) string {
	if e.Image != nil {
		return lang.ImageCertificate(e, t, out, code)
	}
	return lang.BranchCertificate(e, t, out, code)
}

type artifact struct {
	path string
	data []byte
}

func checkArtifacts(files []artifact) error {
	if err := compareArtifacts(files); err != nil {
		return err
	}
	return reportf("verified %s\n", files[0].path)
}

// Compare saved artifacts without running or replacing them.
func compareArtifacts(files []artifact) error {
	for _, file := range files {
		saved, err := os.ReadFile(file.path)
		if err != nil {
			return err
		}
		if !bytes.Equal(saved, file.data) {
			return fmt.Errorf("%s differs from the checked projection", file.path)
		}
	}
	return nil
}

// Only readInput treats "-" as stdin. Keep files opened by name distinct
// when comparing them with the destinations of a command.
func namedInput(path string) string {
	if path == "-" {
		return "./-"
	}
	return path
}

// A manifest and every path resolved from it name files, never stdin.
func writeManifestArtifacts(files []artifact, inputs []string) error {
	if slices.Contains(inputs, "-") {
		inputs = slices.Clone(inputs)
		for i, name := range inputs {
			inputs[i] = namedInput(name)
		}
	}
	return writeArtifacts(files, inputs...)
}

// Renaming onto a pipe would remove it without writing to its reader.
// Check the destination kind before comparing it with named or redirected inputs.
func matchingInput(output string, inputs ...string) (string, error) {
	dest, err := os.Stat(output)
	if errors.Is(err, os.ErrNotExist) {
		return "", nil
	}
	if err != nil {
		return "", err
	}
	if dest.IsDir() {
		return "", fmt.Errorf("output %q is a directory", output)
	}
	if !dest.Mode().IsRegular() {
		return "", fmt.Errorf("output %q is not a regular file", output)
	}
	for _, path := range inputs {
		if path == "" {
			continue
		}
		var input os.FileInfo
		if path == "-" {
			input, err = os.Stdin.Stat()
		} else {
			input, err = os.Stat(path)
		}
		if err != nil {
			return "", err
		}
		if os.SameFile(dest, input) {
			return path, nil
		}
	}
	return "", nil
}

// Split without cleaning so the filesystem traverses the same directory
// as the original path. An empty directory would send CreateTemp to TMPDIR.
func parentDir(path string) string {
	dir, _ := filepath.Split(path)
	if dir == "" {
		return "."
	}
	return dir
}

// Prepare all files before replacement. Validation failure never writes output;
// filesystem failures are reported, including a partial rename if one occurs.
func writeArtifacts(files []artifact, inputs ...string) error {
	for _, file := range files {
		input, err := matchingInput(file.path, inputs...)
		if err != nil {
			return err
		}
		if input != "" {
			return fmt.Errorf("output %q would overwrite input %q", file.path, input)
		}
	}
	var temporary []string
	defer func() {
		for _, path := range temporary {
			os.Remove(path)
		}
	}()
	for _, file := range files {
		tmp, err := os.CreateTemp(parentDir(file.path), ".koto-output-*")
		if err != nil {
			return err
		}
		temporary = append(temporary, tmp.Name())
		_, writeErr := tmp.Write(file.data)
		modeErr := tmp.Chmod(0644)
		closeErr := tmp.Close()
		if writeErr != nil {
			return writeErr
		}
		if modeErr != nil {
			return modeErr
		}
		if closeErr != nil {
			return closeErr
		}
	}
	for i, file := range files {
		if err := os.Rename(temporary[i], file.path); err != nil {
			return fmt.Errorf("publish artifact %s: %w", file.path, err)
		}
	}
	return nil
}
