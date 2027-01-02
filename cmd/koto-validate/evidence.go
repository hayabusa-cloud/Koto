// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"maps"
	"os"
	"path"
	"slices"
	"strings"

	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/jsoninput"
	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/process"
	"code.hybscloud.com/koto/internal/verify"
)

// Keep the files compared before the race suite and the later target checks
// on the same paths. The exchange keeps its Go host in a child directory.
type goExample struct {
	source, host string
}

var (
	exchange      = goExample{"examples/compiler/exchange.koto", "examples/compiler/exchange"}
	echo          = goExample{"examples/branching/echo.koto", "examples/branching"}
	lobbyExamples = []goExample{lobbyRole("ready"), lobbyRole("away"), lobbyRole("table"), lobbyRole("referee")}
)

func lobbyRole(name string) goExample {
	dir := "examples/lobby/" + name
	return goExample{dir + "/role.koto", dir}
}

func (e goExample) binding() string { return path.Dir(e.source) + "/host.json" }

func (e goExample) target() string {
	return e.host + "/" + strings.TrimSuffix(path.Base(e.source), ".koto") + "_koto.go"
}

func (e goExample) args(command string) []string {
	args := []string{"run", "./cmd/koto", command, "-binding", e.binding(), "-host", e.host}
	if command == "check" {
		args = append(args, "-target", e.target())
	}
	// Let compile infer the output so it checks the saved pair before replacing it.
	return append(args, e.source)
}

type exampleInputs struct {
	proof struct {
		Toolchain string `json:"lean_toolchain"`
		Inputs    string `json:"proof_inputs_sha256"`
	}
	target struct{ GOOS, GOARCH string }
}

// Use the selected distribution's compiler, which can differ from the one
// that built the validator. Matching inputs still require full target checks.
func checkExampleProofs(ctx context.Context, root string, env []string, doctor io.Reader) error {
	var selected exampleInputs
	if err := jsoninput.ReadFields(doctor, &selected.proof); err != nil {
		return fmt.Errorf("read koto doctor report: %w", err)
	}
	if selected.proof.Toolchain == "" || selected.proof.Inputs == "" {
		return errors.New("koto doctor did not identify the Lean toolchain and proof inputs")
	}
	// Use the same Go environment as the host checks. The validator itself
	// may have been built for a different target.
	var target bytes.Buffer
	if err := runGo(ctx, root, env, &target, "env", "-json", "GOOS", "GOARCH"); err != nil {
		return err
	}
	if err := json.Unmarshal(target.Bytes(), &selected.target); err != nil {
		return fmt.Errorf("read Go target: %w", err)
	}
	examples := []goExample{
		echo, exchange,
		{"examples/framed/gate/gate.koto", "examples/framed/gate"},
		{"examples/framed/send.koto", "examples/framed"},
	}
	var stale []string
	for _, example := range append(examples, lobbyExamples...) {
		problem, err := example.compare(ctx, root, env, selected)
		if err != nil {
			if ctx.Err() != nil {
				return process.WithContextError(ctx, err)
			}
			problem = err.Error()
		}
		if problem != "" {
			stale = append(stale, problem)
		}
	}
	if len(stale) != 0 {
		return fmt.Errorf("check the saved Go examples in the selected source directory\n  %s", strings.Join(stale, "\n  "))
	}
	return nil
}

func (e goExample) compare(ctx context.Context, root string, env []string, selected exampleInputs) (string, error) {
	dist := os.DirFS(root)
	target := e.target()
	certificate := target + ".proof.lean"
	name := target + ".json"
	data, err := fs.ReadFile(dist, name)
	if errors.Is(err, os.ErrNotExist) {
		// A shipped source still needs its saved build even if all three
		// generated files were left out of the distribution.
		for _, file := range []string{e.source, target, certificate} {
			if _, err := fs.Stat(dist, file); err == nil {
				return name + " is missing. Restore the matching Go file, certificate and record for " + e.source, nil
			} else if !errors.Is(err, os.ErrNotExist) {
				return "", err
			}
		}
		return "", nil
	}
	if err != nil {
		return "", err
	}
	saved, err := verify.DecodeGoRecord(data)
	if err != nil {
		return "", fmt.Errorf("read %s: %w\n    Restore the matching record before recompiling.", name, err)
	}
	var changes []string
	if err := saved.CheckEmbeddedReport(data); err != nil {
		changes = append(changes, err.Error())
	}
	switch {
	case saved.Proof.Toolchain != selected.proof.Toolchain:
		changes = append(changes, "Lean toolchain changed")
	case saved.Proof.InputsSHA256 != selected.proof.Inputs:
		changes = append(changes, "proof inputs changed")
	}
	sameTarget := saved.Host.GOOS == selected.target.GOOS && saved.Host.GOARCH == selected.target.GOARCH
	if !sameTarget {
		changes = append(changes, fmt.Sprintf("saved Go target %s/%s differs from current target %s/%s",
			saved.Host.GOOS, saved.Host.GOARCH, selected.target.GOOS, selected.target.GOARCH))
	}

	required := map[string]string{
		e.source:    saved.SourceSHA256,
		e.binding(): saved.BindingSHA256,
		target:      saved.TargetSHA256,
		certificate: saved.Proof.CertificateSHA256,
	}
	files := maps.Clone(required)
	if err := e.addHostInputs(files, saved.Host); err != nil {
		return "", fmt.Errorf("read %s: %w", name, err)
	}

	// A former input can now be a directory. Let Go identify the current
	// files before opening paths from the saved host record.
	var current *hostSelection
	var selectionErr error
	if sameTarget {
		current, selectionErr = e.selectHost(ctx, root, env, saved.Host)
		if selectionErr != nil && ctx.Err() != nil {
			return "", selectionErr
		}
	}
	intact := true
	for _, file := range slices.Sorted(maps.Keys(files)) {
		if _, fixed := required[file]; !fixed && current != nil && !current.inputs[file] {
			continue
		}
		data, err := fs.ReadFile(dist, file)
		switch {
		case errors.Is(err, os.ErrNotExist):
			changes = append(changes, file+" missing")
			intact = false
		case err != nil:
			return "", err
		case verify.Digest(data) != files[file]:
			changes = append(changes, file+" changed")
			if file == target || file == certificate {
				intact = false
			}
		}
	}
	if intact && sameTarget {
		if selectionErr != nil {
			return "", selectionErr
		}
		changes = append(changes, current.changes...)
	}
	if len(changes) == 0 {
		return "", nil
	}
	var next string
	switch {
	case !intact:
		next = "Review the files and restore a matching set before recompiling."
	case !sameTarget:
		next = "Check GOOS and GOARCH before recompiling."
	default:
		next = "GOWORK=off go " + strings.Join(e.args("compile"), " ")
	}
	return name + " (" + strings.Join(changes, ", ") + ")\n    " + next, nil
}

// Go records paths relative to the host package. A source can also be an
// embedded input. Embedded outputs already have their own artifact checks.
func (e goExample) addHostInputs(files map[string]string, host gogen.HostEvidence) error {
	for _, group := range []map[string]string{host.Sources, host.Embedded} {
		for name, digest := range group {
			if !fs.ValidPath(name) || name == "." {
				return fmt.Errorf("invalid host path %q", name)
			}
			file := e.host + "/" + name
			if previous, ok := files[file]; ok && previous != digest {
				return fmt.Errorf("conflicting digests for %s", file)
			}
			files[file] = digest
		}
	}
	return nil
}

type hostSelection struct {
	inputs  map[string]bool
	changes []string
}

// A new source or a new match for //go:embed can change the package while
// every recorded digest still matches. Let Go apply the build constraints.
func (e goExample) selectHost(ctx context.Context, root string, env []string, host gogen.HostEvidence) (*hostSelection, error) {
	cmd := process.Command(ctx, "go", "-C", e.host, "list", "-find", "-json=ImportPath,GoFiles,CgoFiles,EmbedFiles", ".")
	cmd.Dir, cmd.Env = root, env
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	data, err := cmd.Output()
	if err != nil {
		return nil, fmt.Errorf("go list in %s: %w\n%s", e.host, process.WithContextError(ctx, err), stderr.String())
	}
	var pkg struct {
		ImportPath                    string
		GoFiles, CgoFiles, EmbedFiles []string
	}
	if err := json.Unmarshal(data, &pkg); err != nil {
		return nil, fmt.Errorf("read go list in %s: %w", e.host, err)
	}
	if len(pkg.CgoFiles) != 0 {
		return nil, fmt.Errorf("%s: cgo hosts are outside this binding fragment", e.host)
	}
	// The host may have moved from a separate Go file into the endpoint.
	if len(pkg.GoFiles) == 1 && pkg.GoFiles[0] == path.Base(e.target()) {
		source, err := fs.ReadFile(os.DirFS(root), e.source)
		if err != nil {
			return nil, err
		}
		endpoint, _, err := lang.ReadProgram(e.source, source)
		if err != nil {
			return nil, err
		}
		if endpoint.GoHost == nil {
			return nil, fmt.Errorf("%s: restore the Go host or check its build constraints before recompiling", e.host)
		}
	}

	inputs := make(map[string]bool)
	var changes []string
	if pkg.ImportPath != host.Package {
		changes = append(changes, fmt.Sprintf("Go package changed from %s to %s", host.Package, pkg.ImportPath))
	}
	compare := func(kind string, current []string, groups ...map[string]string) {
		saved := make(map[string]string)
		for _, group := range groups {
			maps.Copy(saved, group)
		}
		for _, name := range current {
			inputs[e.host+"/"+name] = true
			if _, ok := saved[name]; !ok {
				changes = append(changes, e.host+"/"+name+" added to "+kind)
			}
			delete(saved, name)
		}
		for name := range saved {
			changes = append(changes, e.host+"/"+name+" removed from "+kind)
		}
	}
	base := path.Base(e.target())
	compare("Go sources", pkg.GoFiles, host.Sources, map[string]string{base: ""})
	compare("embedded files", pkg.EmbedFiles, host.Embedded, host.EmbeddedOutputs)
	// The staged build has no symlinks or Go overlays. Each embedded
	// output must therefore have the file name for its recorded role.
	outputs := map[string]string{"target": base, "certificate": base + ".proof.lean", "report": base + ".json"}
	for file, role := range host.EmbeddedOutputs {
		if outputs[role] != file {
			changes = append(changes, fmt.Sprintf("embedded file %s does not match output %q", file, role))
		}
	}
	slices.Sort(changes)
	return &hostSelection{inputs: inputs, changes: changes}, nil
}
