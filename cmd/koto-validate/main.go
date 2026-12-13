// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// koto-validate runs standalone acceptance without installing dependencies.
package main

import (
	"bytes"
	"context"
	"encoding/json"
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

	"code.hybscloud.com/koto/internal/acceptance"
	"code.hybscloud.com/koto/internal/process"
)

func main() {
	if err := run(os.Args[1:]); err != nil {
		fmt.Fprintln(os.Stderr, "koto-validate:", err)
		os.Exit(1)
	}
}

func run(args []string) error {
	flags := flag.NewFlagSet("koto-validate", flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	root := flags.String("root", ".", "Koto source distribution directory")
	var lobby string
	flags.BoolFunc("lobby", "also validate the multiplayer application (pipe, tcp, or sess)", func(value string) error {
		switch value {
		case "pipe", "tcp", "sess":
			lobby = value
		default:
			enabled, err := strconv.ParseBool(value)
			if err != nil {
				return errors.New("expected pipe, tcp, sess, or a Boolean")
			}
			lobby = ""
			if enabled {
				lobby = "pipe"
			}
		}
		return nil
	})
	static := flags.Bool("static", false, "check only Go/Koto formatting and local documentation")
	timeout := flags.Duration("timeout", 10*time.Minute, "timeout for acceptance subprocesses")
	if err := flags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			fmt.Print(usage)
			flags.SetOutput(os.Stdout)
			flags.PrintDefaults()
			return nil
		}
		return fmt.Errorf("%w; run 'koto-validate -h' for usage", err)
	}
	if flags.NArg() != 0 {
		return fmt.Errorf("unexpected positional arguments; use -root to select a distribution")
	}
	if *timeout <= 0 {
		return fmt.Errorf("timeout must be positive")
	}
	if *static && lobby != "" {
		return fmt.Errorf("-static and -lobby select different checks")
	}
	return validate(*root, *static, lobby, *timeout)
}

const usage = `Usage: koto-validate [-root directory] [-static | -lobby[=pipe|tcp|sess]] [-timeout duration]

Validate a Koto source distribution without installing dependencies.
The default runs acceptance from a fresh temporary copy and requires Go,
a native race-enabled target with a C compiler, and the pinned Lean toolchain.
Use -static for formatting and documentation checks without Go or Lean.

Flags:
`

func validate(root string, static bool, lobby string, timeout time.Duration) error {
	root, err := filepath.Abs(root)
	if err != nil {
		return err
	}
	if !static {
		stage, err := os.MkdirTemp("", "koto-acceptance-")
		if err != nil {
			return err
		}
		defer os.RemoveAll(stage)
		if err := acceptance.CopyDistribution(root, stage); err != nil {
			return err
		}
		root = stage
	}
	inventory, err := acceptance.Static(root)
	if err != nil {
		return err
	}
	fmt.Printf("PASS static: %d Go and %d Koto files formatted; %d documents reachable; %d local links/anchors\n", inventory.GoFiles, inventory.KotoFiles, inventory.Documents, inventory.Links)
	if static {
		return nil
	}
	ctx, cancel := context.WithTimeout(context.Background(), timeout)
	defer cancel()
	var env []string
	for _, value := range os.Environ() {
		key, _, _ := strings.Cut(value, "=")
		switch key {
		case "GOWORK", "GOTOOLCHAIN", "GOPROXY", "GOSUMDB", "GOFLAGS", "GOENV", "KOTO_REQUIRE_LEAN":
		default:
			env = append(env, value)
		}
	}
	env = append(env, "GOWORK=off", "GOTOOLCHAIN=local", "GOPROXY=off", "GOSUMDB=off", "GOFLAGS=-buildvcs=false", "GOENV=off", "KOTO_REQUIRE_LEAN=1")
	fmt.Println("RUN go mod edit -json")
	moduleCommand := process.Command(ctx, "go", "mod", "edit", "-json")
	moduleCommand.Dir, moduleCommand.Env = root, env
	data, err := moduleCommand.CombinedOutput()
	if err != nil {
		return fmt.Errorf("read module: %w\n%s", err, data)
	}
	var module struct{ Module *struct{ Path string } }
	if err := json.Unmarshal(data, &module); err != nil {
		return fmt.Errorf("read module: %w", err)
	}
	if module.Module == nil || module.Module.Path != "code.hybscloud.com/koto" {
		return fmt.Errorf("-root must name a Koto source distribution")
	}
	for _, args := range [][]string{
		{"vet", "./..."},
		{"run", "./cmd/koto", "doctor", "-json"},
		{"test", "-race", "-count=1", "./..."},
		{"run", "./cmd/koto", "infer", "(inl (), inr true)"},
		{"run", "./cmd/koto", "check", "-json", "examples/compiler/exchange.koto"},
		{"run", "./cmd/koto", "verify", "-binding", "examples/compiler/host.json", "-host", "examples/compiler/exchange", "-target", "examples/compiler/exchange/exchange_koto.go", "examples/compiler/exchange.koto"},
		{"run", "./cmd/koto", "check", "-json", "examples/branching/echo.koto"},
		{"run", "./cmd/koto", "ir", "-check", "-o", "examples/branching/echo.kir", "examples/branching/echo.koto"},
		{"run", "./cmd/koto", "check", "-json", "examples/branching/echo.kir"},
		{"run", "./cmd/koto", "verify", "-binding", "examples/branching/host.json", "-host", "examples/branching", "-target", "examples/branching/echo_koto.go", "examples/branching/echo.koto"},
		{"run", "./cmd/koto", "trace", "-events", "examples/execution/release.json", "examples/execution/release.koto"},
		{"run", "./cmd/koto", "trace", "-events", "examples/execution/retry-cut.json", "-retry-policy", "examples/execution/worker-policy.json", "examples/execution/release.koto"},
		{"run", "./cmd/koto", "trace", "-events", "examples/execution/copied.json", "examples/execution/release.koto"},
		{"run", "./cmd/koto", "trace", "-admission", "examples/execution/admission.json", "-events", "examples/execution/permissions.json", "examples/execution/release.koto"},
		{"run", "./cmd/koto", "trace", "-issuer", "examples/execution/testdata/issuer.go", "-events", "examples/execution/issued.json", "examples/execution/release.koto"},
		{"run", "./cmd/koto", "trace", "-events", "examples/execution/owned.json", "examples/execution/owned.koto"},
		{"run", "./cmd/koto", "trace", "-events", "examples/execution/handoff.json", "examples/execution/handoff.koto"},
		{"run", "./cmd/koto", "trace", "-events", "examples/execution/cutover.json", "examples/execution/handoff.koto"},
		{"run", "./cmd/koto", "trace", "-events", "examples/execution/blocked.json", "examples/execution/handoff.koto"},
		{"run", "./cmd/koto", "trace", "-events", "examples/branching/trace.json", "examples/branching/echo.koto"},
		{"run", "./cmd/koto", "trace", "-events", "examples/branching/trace.json", "examples/branching/echo.kir"},
	} {
		if err := runGo(ctx, root, env, os.Stdout, args...); err != nil {
			return err
		}
	}
	targetDir, err := os.MkdirTemp(root, ".target-")
	if err != nil {
		return err
	}
	var exclusion bytes.Buffer
	if err = runGo(ctx, root, env, &exclusion, "run", "./cmd/koto", "refine", "-layout", "examples/execution/exclusion.json", "-o", filepath.Join(targetDir, "ranges.lean"), "issuer", "examples/execution/testdata/issuer.go"); err != nil {
		return err
	}
	var choice struct {
		Minimum   []int
		Interface struct {
			Masked       []int
			Requirements [][]int
		}
		Acquisition struct {
			Minimum []int
			Order   map[string][]int
		}
	}
	if err = json.Unmarshal(exclusion.Bytes(), &choice); err != nil {
		return err
	}
	if !slices.Equal(choice.Minimum, []int{1}) || !slices.Equal(choice.Interface.Masked, []int{0, 2}) || len(choice.Interface.Requirements) != 1 || !slices.Equal(choice.Interface.Requirements[0], choice.Minimum) {
		return fmt.Errorf("unexpected issuer ranges: %s", exclusion.Bytes())
	}
	if !slices.Equal(choice.Acquisition.Minimum, []int{1}) || !slices.Equal(choice.Acquisition.Order["Archive"], []int{0, 1}) || !slices.Equal(choice.Acquisition.Order["Mark"], []int{0, 2}) {
		return fmt.Errorf("unexpected issuer acquisition order: %s", exclusion.Bytes())
	}
	for _, example := range []struct {
		source string
		flags  []string
		want   string
	}{
		{"identity", []string{"-fuel", "3"}, `{"calls_removed":2,"term":0}`},
		{"identity", []string{"-profile", "-fuel", "3"}, `{"per_call":2,"setup":0}`},
		{"identity-setup", []string{"-profile", "-fuel", "3"}, `{"per_call":1,"setup":1}`},
		{"roles", []string{"-fuel", "3"}, `{"calls_removed":1,"protocol":["score","award"],"term":["app",1,["app",2,0]]}`},
		{"roles", []string{"-prefix", "-fuel", "2"}, `{"complete":false,"local_calls":1,"next_role":"award","protocol":["score"]}`},
	} {
		output := filepath.Join(targetDir, "expression.json")
		for _, flags := range [][]string{{"-o", output}, {"-check", "-o", output}} {
			args := append([]string{"run", "./cmd/koto", "specialize"}, example.flags...)
			args = append(args, flags...)
			if err := runGo(ctx, root, env, os.Stdout, append(args, "examples/"+example.source+".kir")...); err != nil {
				return err
			}
		}
		result, err := os.ReadFile(output)
		if err != nil {
			return err
		}
		if strings.TrimSpace(string(result)) != example.want {
			return fmt.Errorf("unexpected %s specialization: %s", example.source, result)
		}
	}
	for _, job := range []struct {
		source, output string
		flags          []string
	}{
		{"examples/branching/echo.kir", "echo.wasm", nil},
		{"examples/roles.kir", "utility.go", []string{"-fuel", "3"}},
	} {
		target := filepath.Join(targetDir, job.output)
		for _, mode := range [][]string{{"-o", target}, {"-check", "-o", target}} {
			args := append([]string{"run", "./cmd/koto", "target"}, job.flags...)
			args = append(args, mode...)
			if err := runGo(ctx, root, env, os.Stdout, append(args, job.source)...); err != nil {
				return err
			}
		}
	}
	if err := runGo(ctx, root, env, os.Stdout, "run", "./cmd/koto", "relocate", "-pc", "2",
		"-o", filepath.Join(targetDir, "change.lean"), "examples/branching/echo.kir", "examples/branching/echo-revised.kir"); err != nil {
		return err
	}
	table := filepath.Join(targetDir, "resume.json")
	for _, flags := range [][]string{{"-o", table}, {"-check", "-o", table}} {
		args := append([]string{"run", "./cmd/koto", "relocate"}, flags...)
		if err := runGo(ctx, root, env, os.Stdout, append(args, "examples/branching/echo.kir", "examples/branching/echo-revised.kir")...); err != nil {
			return err
		}
	}
	rows, err := os.ReadFile(table)
	if err != nil {
		return err
	}
	if strings.TrimSpace(string(rows)) != "[null,8,7,6,5,null,null,null,null]" {
		return fmt.Errorf("unexpected revised echo resume table: %s", rows)
	}
	if err := validateLinks(ctx, root, env, lobby); err != nil {
		return err
	}
	if err := runCommand(ctx, root, env, os.Stdout, "lake", "build", "Proof.Audit"); err != nil {
		return err
	}
	if err := validateExamples(ctx, root, env, lobby); err != nil {
		return err
	}
	fmt.Println("PASS standalone acceptance: formatting, documentation, vet, race tests, fresh Lean audit, saved artifacts, and execution trace")
	return nil
}

func validateExamples(ctx context.Context, root string, env []string, lobby string) error {
	for _, example := range []string{
		"suspension", "environment", "indices", "utility-costs", "gallery/Admission",
		"port-support", "optional-reports", "participation", "penalty-kick/series/Memory",
		"lobby/testdata/views/Order", "lobby/testdata/views/Precedence", "lobby/testdata/views/Switch",
		"lobby/testdata/views/SignalCut",
		"resize-equivalence", "exchange-support", "replanning",
		"lobby/referee/pending", "lobby/referee/withdrawal", "lobby/referee/routes",
		"lobby/referee/mixed", "lobby/referee/cycle", "execution/retry-policy", "penalty-kick/inequality", "protocol/vote",
	} {
		source := "examples/" + example + ".lean"
		args := []string{"env", "lean", "-DwarningAsError=true"}
		// Precedence and Switch import Order, which imports Participation.
		// Keep their objects beside Proof.Audit in this disposable distribution.
		switch example {
		case "participation":
			args = append(args, "-o", ".lake/build/lib/lean/Participation.olean")
		case "lobby/testdata/views/Order":
			args = append(args, "-o", ".lake/build/lib/lean/Order.olean")
		}
		if example == "lobby/referee/cycle" && lobby == "sess" {
			args = append(args, "--run", source, filepath.Join(root, "cyclic-observations.txt"))
		} else {
			args = append(args, source)
		}
		if err := runCommand(ctx, root, env, os.Stdout, "lake", args...); err != nil {
			return err
		}
	}
	return nil
}
