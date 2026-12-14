// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"context"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"code.hybscloud.com/koto/internal/link"
)

// Explicit and inferred declarations must yield the same observed execution.
// The separate lobby module is present in a full source distribution.
func sameLobby(a, b link.Report) bool {
	if len(a.Participants) != len(b.Participants) || !slices.Equal(a.Messages, b.Messages) {
		return false
	}
	for i, x := range a.Participants {
		y := b.Participants[i]
		if x.Name != y.Name || x.SourceSHA256 != y.SourceSHA256 || x.Value != y.Value {
			return false
		}
	}
	return true
}

// The link report crosses the same file boundary as a downstream application.
// Each host runs the saved machines without linking the Koto frontend.
func validateLinks(ctx context.Context, root string, env []string, transport string) error {
	call := func(dir string, out io.Writer, args ...string) error {
		return runGo(ctx, dir, env, out, args...)
	}
	demo := filepath.Join(root, "examples", "lobby")
	runNative := func(command string, args ...string) error {
		flags := []string{command, "-mod=vendor"}
		if transport == "sess" {
			flags = append(flags, "-tags=koto_sess")
		}
		if command == "run" {
			flags = append(flags, ".", "-transport", transport)
		}
		return call(demo, os.Stdout, append(flags, args...)...)
	}
	if transport != "" {
		if err := runNative("vet", "./..."); err != nil {
			return err
		}
		if err := runNative("test", "-race", "-count=1", "./..."); err != nil {
			return err
		}
		for _, role := range []string{"ready", "away", "table", "referee"} {
			d := "examples/lobby/" + role
			if err := call(root, os.Stdout, "run", "./cmd/koto", "verify", "-binding", d+"/host.json", "-host", d, "-target", d+"/role_koto.go", d+"/role.koto"); err != nil {
				return err
			}
		}
	}
	var split link.Report
	for _, name := range []string{"split", "unanimous", "inferred"} {
		path := "examples/lobby/" + name + ".json"
		file, err := os.CreateTemp(root, "link-*.json")
		if err != nil {
			return err
		}
		err = call(root, file, "run", "./cmd/koto", "link", path)
		closeErr := file.Close()
		if err != nil {
			return err
		}
		if closeErr != nil {
			return closeErr
		}
		if name != "unanimous" {
			data, err := os.ReadFile(file.Name())
			if err != nil {
				return err
			}
			var report link.Report
			if err := json.Unmarshal(data, &report); err != nil {
				return err
			}
			if name == "split" {
				split = report
			} else if !sameLobby(split, report) {
				return fmt.Errorf("inferred and explicit lobbies have different participants, messages or returns")
			}
		}
		if transport != "" && name == "inferred" {
			calls := filepath.Join(root, "inferred-calls.json")
			if err := runNative("run", "-network", name+".json", "-expect", file.Name(), "-rooms", "32",
				"-handoff=true", "-lose-reply", "-record-calls", calls); err != nil {
				return err
			}
			if err := call(root, os.Stdout, "run", "./cmd/koto", "link", "-calls", calls, path); err != nil {
				return err
			}
		}
		if transport == "sess" && name == "inferred" {
			calls := filepath.Join(root, "pending-ballot-calls.json")
			withdrawal := filepath.Join(root, "withdrawal")
			menus := filepath.Join(root, "scheduled-ballot-calls.json")
			routes := filepath.Join(root, "route-ballot-calls.json")
			mixed := filepath.Join(root, "mixed-ballot-calls.json")
			cyclic := filepath.Join(root, "cyclic-ballot-calls.json")
			growing := filepath.Join(root, "growing-ballot-calls.json")
			inspect := filepath.Join(root, "inspect-ballot-calls.json")
			resume := filepath.Join(root, "resume-ballot")
			evidence := filepath.Join(root, "cyclic-observations.txt")
			if err := runNative("test", "-race", "-count=1", "-run", "^Test(Pending|Withdrawn|Scheduled|Route|Mixed|Cyclic|Growing|Resume)BallotHandoff$", ".",
				"-args", "-review-calls", calls, "-withdrawal-calls", withdrawal, "-menu-calls", menus, "-route-calls", routes, "-mixed-calls", mixed,
				"-cycle-calls", cyclic, "-cycle-evidence", evidence,
				"-growing-calls", growing, "-inspect-calls", inspect, "-growing-evidence", filepath.Join(root, "growing-observations.txt"),
				"-resume-calls", resume, "-resume-evidence", filepath.Join(root, "resume-observations.txt")); err != nil {
				return err
			}
			for _, history := range []string{calls, withdrawal + "-original.json", withdrawal + "-revised.json",
				menus, routes, mixed, cyclic, growing, inspect, resume + "-cs.json", resume + "-ccs.json"} {
				if err := call(root, os.Stdout, "run", "./cmd/koto", "link", "-calls", history, path); err != nil {
					return err
				}
			}
		}
		if transport == "tcp" && name != "split" {
			calls := filepath.Join(root, name+"-receipt-calls.json")
			if err := call(demo, os.Stdout, "run", "-mod=vendor", ".", "-transport", "receipt-cuts",
				"-network", name+".json", "-expect", file.Name(), "-rooms", "32", "-record-calls", calls); err != nil {
				return err
			}
			if err := call(root, os.Stdout, "run", "./cmd/koto", "link", "-calls", calls, path); err != nil {
				return err
			}
		}
		if transport != "" {
			for _, handoff := range []string{"false", "true"} {
				if err := runNative("run", "-network", name+".json", "-expect", file.Name(), "-rooms", "32", "-handoff="+handoff); err != nil {
					return err
				}
			}
		}
	}
	if transport == "sess" {
		if err := validateBallots(ctx, root, env); err != nil {
			return err
		}
	}
	if transport != "" {
		if err := validatePortableLobby(ctx, root, env, runNative); err != nil {
			return err
		}
		if transport == "sess" {
			return validateSynthesizedPeer(ctx, root, env)
		}
	}
	return nil
}

// The portable lobby has installed the handler-derived referee and built its
// proof library. Derive the other role for a split vote and run the pair.
func validateSynthesizedPeer(ctx context.Context, root string, env []string) error {
	const lobby = "examples/lobby"
	const dir = lobby + "/witness"
	const image = dir + "/role.kir"
	if err := runCommand(ctx, root, env, os.Stdout, "lake", "env", "lean", "--run",
		lobby+"/referee/handler.lean", "--peer", "true", "false", image); err != nil {
		return err
	}
	if err := runGo(ctx, root, env, os.Stdout, "run", "./cmd/koto", "compile", "-binding", dir+"/host.json",
		"-host", dir, "-o", dir+"/role_koto.go", image); err != nil {
		return err
	}
	return runGo(ctx, filepath.Join(root, lobby), env, os.Stdout, "test", "-mod=vendor", "-race",
		"-tags=koto_sess,koto_peer", "-count=1", "-run=^TestSynthesizedPeer$", ".")
}

// Compare the buffered predictions with the compiled roles on actual bounded
// session queues. Only the staged distribution receives the generated files.
func validateBallots(ctx context.Context, root string, env []string) error {
	const example = "examples/lobby/testdata/ballots"
	dir := filepath.Join(root, example)
	report := func(flags ...string) (string, error) {
		file, err := os.CreateTemp(root, "ballot-*.json")
		if err != nil {
			return "", err
		}
		args := append([]string{"run", "./cmd/koto", "link"}, flags...)
		err = runGo(ctx, root, env, file, append(args, example+"/ring.json")...)
		closeErr := file.Close()
		if err != nil {
			return "", err
		}
		return file.Name(), closeErr
	}
	uniform, err := report("-fifo")
	if err != nil {
		return err
	}
	placements, err := report("-placements")
	if err != nil {
		return err
	}
	blocked, err := report("-resize", example+"/blocked.json")
	if err != nil {
		return err
	}
	published, err := report("-resize", example+"/published.json")
	if err != nil {
		return err
	}
	guard, err := report("-resize", example+"/resize.json")
	if err != nil {
		return err
	}
	for _, role := range []string{"home", "away"} {
		d := example + "/" + role
		if err := runGo(ctx, root, env, os.Stdout, "run", "./cmd/koto", "compile", "-binding", d+"/host.json", "-host", d, "-o", d+"/role_koto.go", d+"/role.koto"); err != nil {
			return err
		}
	}
	return runGo(ctx, dir, env, os.Stdout, "run", "-race", "-mod=vendor", ".", "-expect", uniform, "-placements", placements,
		"-blocked-cut", blocked, "-published-cut", published, "-report-cut", guard, "-rooms", "32")
}

// Install the four policies from portable images in the staged distribution.
// The application selects each machine using the digest in its compiled evidence.
func validatePortableLobby(ctx context.Context, root string, env []string, runNative func(string, ...string) error) error {
	const lobby = "examples/lobby"
	demo := filepath.Join(root, lobby)
	for _, role := range []string{"ready", "away", "table", "referee"} {
		dir := lobby + "/" + role
		image := dir + "/role.kir"
		if role == "referee" {
			if err := runCommand(ctx, root, env, os.Stdout, "lake", "build", "Proof.Audit"); err != nil {
				return err
			}
			if err := runCommand(ctx, root, env, os.Stdout, "lake", "env", "lean", "--run", dir+"/handler.lean", image); err != nil {
				return err
			}
		} else if err := runGo(ctx, root, env, os.Stdout, "run", "./cmd/koto", "ir", "-o", image, dir+"/role.koto"); err != nil {
			return err
		}
		if err := runGo(ctx, root, env, os.Stdout, "run", "./cmd/koto", "compile", "-binding", dir+"/host.json", "-host", dir, "-o", dir+"/role_koto.go", image); err != nil {
			return err
		}
	}
	d := lobby + "/table"
	if err := runGo(ctx, root, env, os.Stdout, "run", "./cmd/koto", "verify", "-binding", d+"/host.json", "-host", d, "-target", d+"/role_koto.go", d+"/role.kir"); err != nil {
		return err
	}
	manifest, err := link.Read(filepath.Join(demo, "inferred.json"))
	if err != nil {
		return err
	}
	for i, role := range manifest.Roles {
		manifest.Roles[i].Source = strings.TrimSuffix(role.Source, ".koto") + ".kir"
	}
	data, err := json.Marshal(manifest)
	if err != nil {
		return err
	}
	if err := os.WriteFile(filepath.Join(demo, "portable.json"), data, 0600); err != nil {
		return err
	}
	file, err := os.CreateTemp(root, "portable-lobby-*.json")
	if err != nil {
		return err
	}
	err = runGo(ctx, root, env, file, "run", "./cmd/koto", "link", lobby+"/portable.json")
	closeErr := file.Close()
	if err != nil {
		return err
	}
	if closeErr != nil {
		return closeErr
	}
	for _, handoff := range []string{"false", "true"} {
		if err := runNative("run", "-network", "portable.json", "-expect", file.Name(), "-rooms", "32", "-handoff="+handoff); err != nil {
			return err
		}
	}
	return nil
}
