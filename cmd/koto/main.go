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
	"strings"
	"time"

	"code.hybscloud.com/koto"
	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/verify"
)

func main() {
	if err := run(os.Args[1:]); err != nil {
		fmt.Fprintln(os.Stderr, "koto:", err)
		os.Exit(1)
	}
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

func readEndpoint(path string, data []byte) (lang.Endpoint, error) {
	if path == "-" {
		return lang.ReadEndpointStream(data)
	}
	return lang.ReadEndpoint(path, data)
}

// A recurring role uses the same image format but supplies its own graph.
func readProgram(path string, data []byte) (lang.Endpoint, *lang.Role, error) {
	role, err := lang.ReadRole(path, data)
	if err != nil {
		return lang.Endpoint{}, nil, err
	}
	if role == nil {
		endpoint, err := readEndpoint(path, data)
		return endpoint, nil, err
	}
	endpoint := lang.Endpoint{Program: role.Program, Source: role.Source}
	if role.Image {
		endpoint.Image = role.Code
	}
	return endpoint, role, nil
}

// These commands reserve string flags for paths. A flag.Func validates its
// argument during parsing and has no stored value to inspect here.
func parsePathFlags(flags *flag.FlagSet, args []string) error {
	if err := flags.Parse(args); err != nil {
		return err
	}
	var err error
	flags.Visit(func(f *flag.Flag) {
		if value, ok := f.Value.(flag.Getter); ok && err == nil && value.Get() == "" {
			err = fmt.Errorf("-%s requires a nonempty path", f.Name)
		}
	})
	return err
}

func run(args []string) error {
	if len(args) == 0 {
		return fmt.Errorf("expected a command; run 'koto help' for usage")
	}
	if args[0] == "help" {
		switch len(args) {
		case 1:
			args = []string{"-h"}
		case 2:
			args = []string{args[1], "-h"}
		default:
			return fmt.Errorf("usage: koto help [guide|fmt|doctor|infer|ir|target|relocate|refine|specialize|check|compile|verify|trace|handoff|link]")
		}
	}
	if len(args) == 1 && (args[0] == "-h" || args[0] == "--help") {
		fmt.Print(rootHelp)
		return nil
	}
	if args[0] == "guide" {
		if len(args) == 1 {
			_, err := io.WriteString(os.Stdout, koto.AgentGuide())
			return err
		}
		if len(args) == 2 && (args[1] == "-h" || args[1] == "--help") {
			_, err := fmt.Println("Usage: koto guide\nPrint the packaged guide and host runtime setup.")
			return err
		}
		return errors.New("usage: koto guide")
	}
	if args[0] == "fmt" {
		return formatSource(args[1:])
	}
	if args[0] == "infer" {
		return inferConstructor(args[1:])
	}
	if args[0] == "handoff" {
		return handoff(args[1:])
	}
	if args[0] == "link" {
		return linkEndpoints(args[1:])
	}
	if args[0] == "doctor" {
		return doctor(args[1:])
	}
	if args[0] == "target" {
		return projectTarget(args[1:])
	}
	if args[0] == "relocate" {
		return relocateEndpoint(args[1:])
	}
	if args[0] == "refine" {
		return refineSource(args[1:])
	}
	if args[0] == "specialize" {
		return specializePure(args[1:])
	}
	if args[0] != "ir" && args[0] != "check" && args[0] != "compile" && args[0] != "verify" && args[0] != "trace" {
		return fmt.Errorf("unknown command %q; run 'koto help' for usage", args[0])
	}
	command := args[0]
	flags := flag.NewFlagSet(command, flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	var bindingPath, host, output, events, admission, issuer, replacement, retryPolicy, traceProof, updates string
	var jsonOutput, checkIR bool
	if command == "ir" {
		flags.StringVar(&output, "o", "", "portable .kir output with an adjacent Lean proof (required)")
		flags.BoolVar(&checkIR, "check", false, "check the saved image and its proof against the input without rewriting them")
	}
	if command == "check" {
		flags.BoolVar(&jsonOutput, "json", false, "report checked source, residual obligations, and proof identity as JSON")
	}
	if command == "trace" {
		flags.StringVar(&admission, "admission", "", "physical resource admission contract JSON")
		flags.StringVar(&issuer, "issuer", "", "derive physical borrowing routes from Go issuer source")
		flags.StringVar(&replacement, "next-issuer", "", "replacement Go issuer for the same incarnation")
		flags.StringVar(&traceProof, "proof", "", "write the checked execution certificate to a .lean file")
		flags.StringVar(&retryPolicy, "retry-policy", "", "check a candidate worker policy at the recorded cutover and retry budget")
		flags.StringVar(&events, "events", "", "reported execution trace JSON (required)")
		flags.StringVar(&updates, "updates", "", "derive protocol report updates for a finite population and symbol budgets")
	}
	if command == "compile" || command == "verify" {
		flags.StringVar(&bindingPath, "binding", "", "concrete host binding JSON (required)")
		flags.StringVar(&host, "host", "", "existing Go host package directory (required)")
		if command == "compile" {
			flags.StringVar(&output, "o", "", "Go output file inside the host package (required)")
		} else {
			flags.StringVar(&output, "target", "", "existing Go artifact inside the host package (required)")
		}
	}
	timeout := flags.Duration("timeout", 2*time.Minute, "compilation and proof-checking timeout")
	if err := parsePathFlags(flags, args[1:]); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			fmt.Printf("Usage: koto %s [flags] source.koto | endpoint.kir | -\n\n", command)
			if command == "ir" {
				fmt.Println("Export a checked endpoint graph and a standalone Lean replay, or recheck the saved pair.")
				fmt.Println("Use the same .kir path for input and output to write only the proof.")
			} else if command == "check" {
				fmt.Println("Check source typing and residual obligations with Lean.")
			} else if command == "verify" {
				fmt.Println("Recheck saved Go, Lean, and evidence artifacts against current inputs.")
			} else if command == "trace" {
				fmt.Println("Check a reported source execution and resource-loan trace with Lean.")
			} else {
				fmt.Println("Check a concrete Go host and emit Go, a Lean certificate, and evidence JSON.")
			}
			fmt.Println("Use '-' to read endpoint source or a portable endpoint image from standard input.")
			fmt.Println("\nFlags:")
			flags.SetOutput(os.Stdout)
			flags.PrintDefaults()
			return nil
		}
		return fmt.Errorf("%s: %w; run 'koto %s -h' for usage", command, err, command)
	}
	if flags.NArg() != 1 {
		return fmt.Errorf("%s requires one endpoint file or '-' after all flags", command)
	}
	if *timeout <= 0 {
		return fmt.Errorf("timeout must be positive")
	}
	if command == "ir" && filepath.Ext(output) != ".kir" {
		return fmt.Errorf("ir requires -o with a .kir output path")
	}
	if command == "compile" && (bindingPath == "" || host == "" || output == "") {
		return fmt.Errorf("compile requires -binding, -host, and -o")
	}
	if command == "verify" && (bindingPath == "" || host == "" || output == "") {
		return fmt.Errorf("verify requires -binding, -host, and -target")
	}
	if command == "trace" && events == "" {
		return fmt.Errorf("trace requires -events")
	}
	sourcePath := flags.Arg(0)
	data, err := readInput(sourcePath)
	if err != nil {
		return err
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	if port, err := lang.ReadProtocol(sourcePath, data); err != nil {
		return err
	} else if port != nil {
		if command == "trace" {
			if admission != "" || issuer != "" || replacement != "" || retryPolicy != "" {
				return fmt.Errorf("protocol traces take the loan and worker history in -events")
			}
			return tracePort(ctx, port, data, sourcePath, events, updates, traceProof)
		}
		return runPort(ctx, port, command, sourcePath, output, host, bindingPath, data, checkIR, jsonOutput)
	}
	if updates != "" {
		return fmt.Errorf("-updates requires a protocol")
	}
	if command == "ir" {
		return exportIR(ctx, sourcePath, output, data, checkIR)
	}
	endpoint, role, err := readProgram(sourcePath, data)
	if err != nil {
		return err
	}
	if command == "trace" {
		if role != nil {
			return fmt.Errorf("trace requires a finite endpoint, got recurring role %s", role.Name)
		}
		return checkTrace(ctx, endpoint, data, sourcePath, events, admission, issuer, replacement, retryPolicy, traceProof)
	}
	program := endpoint.Program
	var tree *lang.Tree
	var out lang.BranchResult
	var residual lang.Residual
	var graph []lang.Instruction
	var image []byte
	if endpoint.Image != nil {
		image = data
	}
	if role != nil {
		graph, out.Type = role.Code, lang.Unit
	} else if image != nil || program.Extended() {
		tree, out, err = endpoint.Elaborate()
		if err != nil {
			return err
		}
		residual = out.Residual
		graph = endpoint.Graph(tree)
	} else {
		residual, err = lang.Check(program)
		if err != nil {
			return err
		}
	}
	if command == "check" {
		if role != nil {
			return checkRole(ctx, sourcePath, data, role, image, jsonOutput)
		}
		var certificate string
		count, unit := len(program.Actions), "actions"
		if graph != nil {
			certificate = graphCertificate(endpoint, tree, out, graph)
			count, unit = len(graph), "graph instructions"
		} else {
			certificate = lang.Certificate(program, residual, program.Actions)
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
		fmt.Printf("checked %s: %d %s; %d residual resources; session present: %t\n", sourcePath, count, unit, len(residual.Resources), residual.HasSession)
		return nil
	}
	dir, err := filepath.Abs(host)
	if err != nil {
		return err
	}
	target, err := filepath.Abs(output)
	if err != nil {
		return err
	}
	if filepath.Dir(target) != dir || filepath.Ext(target) != ".go" || strings.HasSuffix(target, "_test.go") {
		return fmt.Errorf("target must be a non-test Go file directly inside the host package")
	}
	bindingData, err := os.ReadFile(bindingPath)
	if err != nil {
		return err
	}
	binding, err := gogen.ReadBinding(bytes.NewReader(bindingData), program)
	if err != nil {
		return fmt.Errorf("binding %s: %w", bindingPath, err)
	}
	var code []byte
	direct, straight := program.Direct(tree)
	useDirect := role == nil && image == nil && straight
	if command == "verify" {
		code, err = os.ReadFile(target)
	} else if useDirect {
		code, err = gogen.Generate(direct, binding)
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
		if (role != nil || image != nil) && !lang.SameGraph(graph, recovered) {
			return fmt.Errorf("Go target differs from the supplied IR graph")
		}
		if role != nil {
			certificate = role.Certificate(recovered, role.Image, false)
		} else {
			certificate = graphCertificate(endpoint, tree, out, recovered)
		}
		count, unit = len(recovered), "graph instructions"
	} else {
		actions, err := gogen.Recognize(code, program, binding)
		if err != nil {
			return err
		}
		certificate, count = lang.Certificate(program, residual, actions), len(actions)
	}
	var saved evidence
	if command == "verify" {
		stored, err := os.ReadFile(target + ".proof.lean")
		if err != nil {
			return err
		}
		if string(stored) != certificate {
			return fmt.Errorf("certificate does not match the canonical source/target claim")
		}
		saved, err = readEvidence(target + ".json")
		if err != nil {
			return err
		}
	}
	typed, err := gogen.CheckHost(ctx, dir, target, code, binding)
	if err != nil {
		return err
	}
	record := currentEvidence(data, bindingData, code, typed, residual)
	if role != nil {
		record.Format = "koto/role-go/1"
		record.Guarantees = append(roleChecks(), "direct Go graph recovered from the artifact", "concrete Go host signatures")
		record.Assumptions = append(record.Assumptions, roleAssumption)
	} else if graph != nil {
		record.Format = "koto/F_branch/3"
		record.Guarantees = []string{"all-arm source typing and uniform residuals", "checked surface specialization", "recovered control graph represents the specialized source", "same-reply surface execution and exact returned values", "abstract machine preservation and returned type/residual", "conditional polling bound by maximum path length", "direct Go control skeleton", "concrete Go host signatures"}
		record.Assumptions = append(record.Assumptions, "source parser and direct surface encoding correspondence")
		if image != nil {
			record.Format = "koto/ir-go/1"
			record.Guarantees = append(record.Guarantees, "all supplied graph addresses reachable", "independent Lean replay of the IR input")
		}
	}
	if command == "verify" {
		record.Proof, err = verify.Identity(certificate)
		if err != nil {
			return err
		}
		if err := saved.matches(record); err != nil {
			return err
		}
	}
	record.Proof, err = verify.CheckImage(ctx, certificate, image)
	if err != nil {
		return err
	}
	if command == "verify" {
		if err := saved.matches(record); err != nil {
			return err
		}
		fmt.Printf("verified %s: %d %s; current artifacts, Lean, and Go checks passed\n", target, count, unit)
		return nil
	}
	metadata, err := record.bytes()
	if err != nil {
		return err
	}
	files := []artifact{{target, code}, {target + ".proof.lean", []byte(certificate)}, {target + ".json", metadata}}
	if err := writeArtifacts(files, sourcePath, bindingPath); err != nil {
		return err
	}
	fmt.Printf("compiled %s: %d %s; Lean and Go checks passed\n", target, count, unit)
	return nil
}

func graphCertificate(e lang.Endpoint, t *lang.Tree, out lang.BranchResult, code []lang.Instruction) string {
	if e.Image != nil {
		return lang.ImageCertificate(e, t, out, code)
	}
	return lang.BranchCertificate(e.Program, t, out, code)
}

const rootHelp = `Koto checks finite endpoints and recurring roles and compiles them for servers and clients.

Usage:
  koto fmt [-w | -check] source.koto
  koto fmt [-check] -
  koto doctor [-json] [-timeout duration]
  koto ir [-check] -o endpoint.kir [flags] source.koto | endpoint.kir | -
  koto target [-check] [-fuel steps] [-block stem|period|round|resume [-from old.kir|-routes policy.json]] -o file.{go,hpp,cs,ts,wasm} source.koto | program.kir | -
  koto target [-check] [-fuel steps] [-block stem|period|round|resume] -bind module.wasm [-phase n|-routes policy.json] -o bindings.json utility.kir | -
  koto relocate [-check [-host-report target.go.json]] [-history] -o resume.json OLD NEW
  koto relocate [-check] -pc address -o change.lean OLD NEW
       OLD and NEW each accept a .koto source or .kir image. Use - for one input on stdin.
  koto refine -o proof.lean iox|http2|websocket|quic|quic-varint-decode|quic-byte-field source.go
  koto refine -o proof.lean quic-vote|quic-vote-end vote_end.go vote.go
  koto refine -o proof.lean websocket-text receiver.go [declarations.go ...]
  koto refine -o proof.lean urex stream_backend.go cqe_extended_unix.go cqe_flags_unix.go io_uring_linux.go [backend.go]
  koto refine -layout ranges.json -o proof.lean issuer original.go [revised.go ...]
  koto check [flags] source.koto
  koto compile -binding host.json -host directory -o target.go [flags] source.koto
  koto verify -binding host.json -host directory -target target.go [flags] source.koto
  koto trace -events trace.json [flags] source.koto
  koto handoff [-proof path.lean] [-monitor path.go] [-timeout duration] handoff.json
  koto link [flags] network.json
  koto link -protocol -role NAME -transport framed|stream -o main.go [-check] network.json
  koto infer 'expression'
  koto specialize [-check] [-prefix|-cycle|-growth [-from old.kir|-routes policy.json [-from-routes old.json]]|-profile] [-fuel steps] -o result.json program.kir | -
  koto guide
  koto help [guide|fmt|doctor|infer|ir|target|relocate|refine|specialize|check|compile|verify|trace|handoff|link]

Commands:
  guide    Print the packaged guide and host runtime setup.
  fmt      Format source with comments preserved; no Lean installation required.
  doctor   Diagnose installed Go and pinned Lean/Lake without building proofs.
  ir       Export or recheck a portable endpoint graph and its independently replayable Lean proof.
  target   Project endpoint source, a checked graph, or a completed pure utility to a native target.
  relocate Derive a table of certified resume addresses or check one live address.
  refine   Extract a supported Go decision procedure and check its protocol or host contract.
  specialize  Certify a pure utility or derive a role schedule.
  check    Check source typing and residual obligations with Lean.
  compile  Check a concrete host and emit Go, a Lean certificate, and evidence JSON.
  verify   Recheck saved artifacts and evidence against current source and host inputs.
  trace    Check a reported execution prefix and resource loans with Lean.
  handoff  Derive a minimum message between workers from retained protocol views.
  infer    Infer a principal scheme for a closed data constructor expression.
  link     Derive and check a joint execution of wired endpoint sources.

For ir, check, compile, verify and trace, pass a .koto file, a .kir endpoint
image, or '-' to read either format from standard input.
Use link -discover policy.json to check a pair across changing rosters.
Add -applied log.json to check a handoff or a change of publication rules and list enabled changes.
Add -receipts N to derive the smallest shared reply for a rollout with at most N grouped keys.
Recurring roles support fmt, check, ir, target, compile, verify, relocate and link -repeat.
Use link -repeat -fifo or link -repeat -placements for bounded queues between roles.
Use link -repeat -pool budget.json for optimal admission under a shared slot budget.
Add -local to emit one instruction per role bit instead of the full graph.
Link manifests may select either finite endpoint format. Put flags before the source path.
Use 'koto <command> -h' for flags.
`

type artifact struct {
	path string
	data []byte
}

// Compare saved artifacts with the trusted projection without running or replacing them.
func checkArtifacts(files []artifact) error {
	for _, file := range files {
		saved, err := os.ReadFile(file.path)
		if err != nil {
			return err
		}
		if !bytes.Equal(saved, file.data) {
			return fmt.Errorf("%s differs from the checked projection", file.path)
		}
	}
	fmt.Printf("verified %s\n", files[0].path)
	return nil
}

// Compare file identities so aliases and redirected input work like named files.
func matchingInput(output string, inputs ...string) (string, error) {
	dest, err := os.Stat(output)
	if errors.Is(err, os.ErrNotExist) {
		return "", nil
	}
	if err != nil {
		return "", err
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
		tmp, err := os.CreateTemp(filepath.Dir(file.path), ".koto-output-*")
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
