// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package verify checks each compilation in a fresh product-owned Lean project.
package verify

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strings"

	"code.hybscloud.com/koto"
	"code.hybscloud.com/koto/internal/paths"
	"code.hybscloud.com/koto/internal/process"
)

type Evidence struct {
	Toolchain         string `json:"toolchain"`
	InputsSHA256      string `json:"inputs_sha256"`
	CertificateSHA256 string `json:"certificate_sha256"`
}

func Digest(data []byte) string { sum := sha256.Sum256(data); return hex.EncodeToString(sum[:]) }

// Identity identifies the pinned inputs and certificate without accepting a proof.
func Identity(certificate string) (Evidence, error) {
	var evidence Evidence
	inputs := koto.ProofFiles()
	selector, err := fs.ReadFile(inputs, "lean-toolchain")
	if err != nil {
		return evidence, err
	}
	evidence.Toolchain = strings.TrimSpace(string(selector))
	hash := sha256.New()
	err = fs.WalkDir(inputs, ".", func(path string, entry fs.DirEntry, walkErr error) error {
		if walkErr != nil || entry.IsDir() {
			return walkErr
		}
		data, err := fs.ReadFile(inputs, path)
		if err != nil {
			return err
		}
		fmt.Fprintf(hash, "%s\x00%d\x00", path, len(data))
		hash.Write(data)
		return nil
	})
	if err != nil {
		return evidence, err
	}
	evidence.InputsSHA256 = hex.EncodeToString(hash.Sum(nil))
	evidence.CertificateSHA256 = Digest([]byte(certificate))
	return evidence, nil
}

func Check(ctx context.Context, certificate string) (Evidence, error) {
	return Main.replay(ctx, certificate, nil)
}

// CheckImage additionally runs the certificate's Lean reader on the supplied file.
func CheckImage(ctx context.Context, certificate string, image []byte) (Evidence, error) {
	return Main.CheckImage(ctx, certificate, image)
}

// A revision is imported beside its reference. Only the temporary executable
// can introduce a second main. The saved certificate remains an importable
// library, and its digest covers precisely the bytes given to the client.
type Entry uint8

const (
	Main Entry = iota
	Revision
)

func (entry Entry) CheckImage(ctx context.Context, certificate string, image []byte) (Evidence, error) {
	if image == nil {
		return Check(ctx, certificate)
	}
	return entry.replay(ctx, certificate, nil, image)
}

// RenderRetryPolicy reopens the proposed policy and any portable endpoint image,
// then reads the decision computed at the certified cut.
func RenderRetryPolicy(ctx context.Context, certificate string, image, policy []byte) ([]byte, Evidence, error) {
	if image == nil {
		return Main.render(ctx, certificate, "decision.json", policy)
	}
	return Main.render(ctx, certificate, "decision.json", image, policy)
}

// RenderEdit checks the proposed continuation against the source checkpoint.
// Supply the image first and a simultaneous retry policy last, when present.
func RenderEdit(ctx context.Context, certificate string, image, edit, policy []byte) ([]byte, Evidence, error) {
	var inputs [][]byte
	if image != nil {
		inputs = append(inputs, image)
	}
	inputs = append(inputs, edit)
	if policy != nil {
		inputs = append(inputs, policy)
	}
	return Main.render(ctx, certificate, "decision.json", inputs...)
}

// RenderUpdates binds the finite population to the protocol and its history.
func RenderUpdates(ctx context.Context, certificate string, input, history, policy []byte) ([]byte, Evidence, error) {
	return Main.render(ctx, certificate, "updates.json", input, history, policy)
}

// CheckImageSource also supplies the original source bytes to the Lean image reader.
func CheckImageSource(ctx context.Context, certificate string, image, source []byte) (Evidence, error) {
	return Main.replay(ctx, certificate, nil, image, source)
}

// CheckReplacement independently reads both endpoint inputs in one Lean replay.
func CheckReplacement(ctx context.Context, certificate string, oldInput, newInput []byte) (Evidence, error) {
	return Main.replay(ctx, certificate, nil, oldInput, newInput)
}

// RenderRelocationTable checks every operand in order in Lean before reading the
// endpoint relocation table or the handoff requirements for a role change.
func RenderRelocationTable(ctx context.Context, certificate string, inputs ...[]byte) ([]byte, error) {
	data, _, err := Main.render(ctx, certificate, "resume.json", inputs...)
	return data, err
}

// VerifyServiceChange binds both endpoints to the same reference source.
// Lean writes the table unless the proof selects a single instruction.
func VerifyServiceChange(ctx context.Context, certificate string, oldInput, newInput, reference []byte, single bool) ([]byte, error) {
	if single {
		_, err := Main.replay(ctx, certificate, nil, oldInput, newInput, reference)
		return nil, err
	}
	return RenderRelocationTable(ctx, certificate, oldInput, newInput, reference)
}

// RenderUtilityBindings checks the captured source and WebAssembly bytes before
// reading the inferred callback names in the module's import order.
func RenderUtilityBindings(ctx context.Context, certificate string, source, wasm []byte) ([]byte, error) {
	data, _, err := Main.render(ctx, certificate, "bindings.json", source, wasm)
	return data, err
}

// RenderRouteBindings replays the original role body, route policy and
// module before returning the import offsets and reachable site schedules.
func RenderRouteBindings(ctx context.Context, certificate string, source, routes, wasm []byte) ([]byte, error) {
	data, _, err := Main.render(ctx, certificate, "installation.json", source, routes, wasm)
	return data, err
}

// RenderRouteTransfer replays the source followed by the old and new policies.
func RenderRouteTransfer(ctx context.Context, certificate string, source, previous, routes []byte) ([]byte, error) {
	data, _, err := Main.render(ctx, certificate, "transfer.json", source, previous, routes)
	return data, err
}

// CheckPortLink reopens the manifest, each protocol and any reported cut in Lean.
func CheckPortLink(ctx context.Context, certificate, manifest, history string) (Evidence, error) {
	paths := []string{manifest}
	if history != "" {
		paths = append(paths, history)
	}
	_, evidence, err := replayLink(ctx, certificate, "", paths...)
	return evidence, err
}

// RenderClient checks the linked sources before emitting the selected role.
func RenderClient(ctx context.Context, certificate, manifest, ext string) ([]byte, error) {
	if err := CheckTargetExtension(ext); err != nil {
		return nil, err
	}
	code, _, err := replayLink(ctx, certificate, "endpoint"+ext, manifest)
	return code, err
}

// CheckBackend checks the actual Go bytes and reopens every linked source.
func CheckBackend(ctx context.Context, certificate, manifest string, code []byte) (Evidence, error) {
	path, err := paths.Absolute(manifest)
	if err != nil {
		return Evidence{}, err
	}
	return Main.replay(ctx, certificate, &renderedTarget{externalInputs: []string{path}}, code)
}

// RenderTransport returns the residual computed by Lean from the linked calls.
func RenderTransport(ctx context.Context, certificate, manifest, history string) ([]byte, Evidence, error) {
	return replayLink(ctx, certificate, "transport.json", manifest, history)
}

// RenderRoleChange reopens the two manifests and their named inputs in Lean.
func RenderRoleChange(ctx context.Context, certificate, network, request string) ([]byte, Evidence, error) {
	return replayLink(ctx, certificate, "change.json", network, request)
}

// CheckDiscovery reopens the pair, policy and optional log of visible changes.
func CheckDiscovery(ctx context.Context, certificate, network, policy, applied string) (Evidence, error) {
	paths := []string{network, policy}
	if applied != "" {
		paths = append(paths, applied)
	}
	_, evidence, err := replayLink(ctx, certificate, "", paths...)
	return evidence, err
}

// RenderReceipts reopens the same inputs and returns the checked reply table.
func RenderReceipts(ctx context.Context, certificate, network, policy, applied string) ([]byte, Evidence, error) {
	return replayLink(ctx, certificate, "receipts.json", network, policy, applied)
}

// RenderHandoff reopens the joint population and each local source and history.
func RenderHandoff(ctx context.Context, certificate, manifest string) ([]byte, Evidence, error) {
	return replayLink(ctx, certificate, "handoff.json", manifest)
}

func replayLink(ctx context.Context, certificate, filename string, inputs ...string) ([]byte, Evidence, error) {
	target := renderedTarget{filename: filename}
	for _, path := range inputs {
		abs, err := paths.Absolute(path)
		if err != nil {
			return nil, Evidence{}, err
		}
		target.externalInputs = append(target.externalInputs, abs)
	}
	evidence, err := Main.replay(ctx, certificate, &target)
	return target.data, evidence, err
}

// RenderSpecialization obtains the checked expression and its source call count.
func RenderSpecialization(ctx context.Context, certificate string, image []byte) ([]byte, error) {
	data, _, err := Main.render(ctx, certificate, "expression.json", image)
	return data, err
}

// RenderPoolPlan obtains the local instructions from the checked role slots.
func RenderPoolPlan(ctx context.Context, certificate string) ([]byte, Evidence, error) {
	return Main.render(ctx, certificate, "plan.json")
}

// RenderExclusion runs the checked issuer calculation on its embedded layout.
func RenderExclusion(ctx context.Context, certificate string) ([]byte, error) {
	data, _, err := Main.render(ctx, certificate, "exclusion.json")
	return data, err
}

type renderedTarget struct {
	filename       string
	data           []byte
	externalInputs []string
}

// RenderTarget checks the source or pair of sources in order before emission.
func (entry Entry) RenderTarget(ctx context.Context, certificate string, sources [][]byte, ext string) ([]byte, error) {
	if err := CheckTargetExtension(ext); err != nil {
		return nil, err
	}
	data, _, err := entry.render(ctx, certificate, "endpoint"+ext, sources...)
	return data, err
}

// CheckTargetExtension accepts the code formats shared by endpoints and linked roles.
func CheckTargetExtension(ext string) error {
	switch ext {
	case ".go", ".hpp", ".cs", ".ts", ".wasm":
		return nil
	}
	return fmt.Errorf("target output requires .go, .hpp, .cs, .ts or .wasm")
}

func (entry Entry) render(ctx context.Context, certificate, filename string, inputs ...[]byte) ([]byte, Evidence, error) {
	target := renderedTarget{filename: filename}
	evidence, err := entry.replay(ctx, certificate, &target, inputs...)
	return target.data, evidence, err
}

// Each supplied file occupies one argument, even when empty. Linked paths
// follow the captured bytes. The output path, when present, comes last.
func (entry Entry) replay(ctx context.Context, certificate string, target *renderedTarget, files ...[]byte) (Evidence, error) {
	evidence, err := Identity(certificate)
	if err != nil {
		return evidence, err
	}
	if err := installedToolchain(ctx, evidence.Toolchain); err != nil {
		return evidence, err
	}
	dir, err := paths.MkdirTemp("koto-proof-")
	if err != nil {
		return evidence, err
	}
	defer os.RemoveAll(dir)
	inputs := koto.ProofFiles()
	err = fs.WalkDir(inputs, ".", func(path string, entry fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if entry.IsDir() {
			return os.MkdirAll(filepath.Join(dir, path), 0700)
		}
		data, err := fs.ReadFile(inputs, path)
		if err != nil {
			return err
		}
		return os.WriteFile(filepath.Join(dir, path), data, 0600)
	})
	if err != nil {
		return evidence, err
	}
	env := leanEnvironment()
	run := func(input string, args ...string) error {
		cmd := process.Command(ctx, "elan", append([]string{"run", evidence.Toolchain, "lake"}, args...)...)
		cmd.Dir, cmd.Env = dir, env
		cmd.Stdin = strings.NewReader(input)
		// A reader reports a rejected input on stderr after printing the
		// certificate's axiom dependencies on stdout. Lead with the failure.
		var stdout, stderr bytes.Buffer
		cmd.Stdout, cmd.Stderr = &stdout, &stderr
		if err := cmd.Run(); err != nil {
			detail := strings.TrimSpace(stderr.String() + "\n" + stdout.String())
			return fmt.Errorf("Lean validation: %w\n%s", process.WithContextError(ctx, err), detail)
		}
		if bytes.Contains(stdout.Bytes(), []byte("sorryAx")) || bytes.Contains(stderr.Bytes(), []byte("sorryAx")) {
			return fmt.Errorf("Lean validation admitted sorryAx")
		}
		return nil
	}
	if err := run("", "build"); err != nil {
		return evidence, err
	}
	if len(files) != 0 || target != nil {
		if entry == Revision {
			certificate += "\ndef main := Candidate.replay\n"
		}
		if err := os.WriteFile(filepath.Join(dir, "Image.lean"), []byte(certificate), 0600); err != nil {
			return evidence, err
		}
		args := []string{"env", "lean", "-DwarningAsError=true", "--run", "Image.lean"}
		for i, input := range files {
			name := fmt.Sprintf("input-%d", i)
			if err := os.WriteFile(filepath.Join(dir, name), input, 0600); err != nil {
				return evidence, err
			}
			args = append(args, name)
		}
		if target != nil {
			args = append(args, target.externalInputs...)
			if target.filename != "" {
				args = append(args, target.filename)
			}
		}
		err = run("", args...)
		if err == nil && target != nil && target.filename != "" {
			target.data, err = os.ReadFile(filepath.Join(dir, target.filename))
		}
	} else {
		err = run(certificate, "env", "lean", "-DwarningAsError=true", "--stdin")
	}
	if err != nil {
		return evidence, err
	}
	return evidence, nil
}

// InspectToolchain runs only version queries for the installed, embedded pin.
// Success is tool availability, not acceptance of the proof library.
func InspectToolchain(ctx context.Context) (string, error) {
	selector, err := fs.ReadFile(koto.ProofFiles(), "lean-toolchain")
	if err != nil {
		return "", err
	}
	toolchain := strings.TrimSpace(string(selector))
	if err := installedToolchain(ctx, toolchain); err != nil {
		return "", err
	}
	var versions []string
	for _, tool := range []string{"lean", "lake"} {
		cmd := process.Command(ctx, "elan", "run", toolchain, tool, "--version")
		cmd.Env = leanEnvironment()
		output, err := cmd.CombinedOutput()
		if err != nil {
			return "", fmt.Errorf("inspect pinned %s: %w\n%s", tool, process.WithContextError(ctx, err), output)
		}
		versions = append(versions, strings.TrimSpace(string(output)))
	}
	return strings.Join(versions, "; "), nil
}

func installedToolchain(ctx context.Context, selector string) error {
	cmd := process.Command(ctx, "elan", "toolchain", "list")
	installed, err := cmd.Output()
	if err != nil {
		return fmt.Errorf("inspect installed Lean toolchains: %w", process.WithContextError(ctx, err))
	}
	for line := range strings.SplitSeq(string(installed), "\n") {
		fields := strings.Fields(line)
		if len(fields) != 0 && fields[0] == selector {
			return nil
		}
	}
	return fmt.Errorf("required toolchain %s is not installed", selector)
}

func leanEnvironment() []string {
	var env []string
	for _, setting := range os.Environ() {
		key, _, _ := strings.Cut(setting, "=")
		if key != "LEAN_PATH" && key != "LEAN_SRC_PATH" && key != "LEAN_SYSROOT" && key != "ELAN_TOOLCHAIN" {
			env = append(env, setting)
		}
	}
	return env
}
