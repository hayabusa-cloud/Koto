// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package refine_test

import (
	"crypto/sha256"
	_ "embed"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto"
	"code.hybscloud.com/koto/internal/refine"
	"code.hybscloud.com/koto/internal/verify"
)

const iox = `package iox
import "errors"
type Outcome uint8
const ( OutcomeFailure Outcome = iota; OutcomeOK; OutcomeWouldBlock; OutcomeMore )
func IsWouldBlock(err error) bool { return errors.Is(err, ErrWouldBlock) }
func IsMore(err error) bool { return errors.Is(err, ErrMore) }
func Classify(err error) Outcome {
 if err == nil { return OutcomeOK }
 if IsWouldBlock(err) { return OutcomeWouldBlock }
 if IsMore(err) { return OutcomeMore }
 return OutcomeFailure
}`

//go:embed control-shape.go.txt
var controlBackend string

const quic = `package zqic
const MaxVarint = (1<<62)-1
func VarintLen(v uint64) int {
 switch { case v <= 63: return 1; case v <= 16383: return 2; case v <= 1073741823: return 4; case v <= MaxVarint: return 8; default: return -1 }
}`

const streamBackend = `package urex
func (b *StreamBackend) writeStreamCompletion(dst *takt.StreamCompletion[CQEResult], cqe *uring.ExtCQE) bool {
 tok := loadToken(cqe.Ext); route, ok := b.routes.Load(tok)
 if ok { *dst = streamCompletionFromCQE(takt.NewRouteID(tok, route.generation), cqe) }
 if !cqe.HasMore() { b.routes.Delete(tok); b.backend.retirePolledContext(cqe) }
 return ok
}
func (b *StreamBackend) releaseControlCQE(cqe *uring.ExtCQE) {
 if !cqe.HasMore() { b.backend.retirePolledContext(cqe) }
}
func (b *StreamBackend) observeCancel(target takt.Token, res int32, anonymous bool) {
 if res < 0 && !anonymous { return }
 route, live := b.routes.Load(target)
 if !live || route.cancelled { return }
 switch {
 case res >= 0 || res == -int32(zcall.ENOENT) || res == -int32(zcall.EALREADY):
  route.cancelled = true; b.routes.Store(target,route)
 case res != -int32(zcall.EAGAIN) && b.drainErr == 0: b.drainErr = zcall.Errno(-res)
 }
}
func streamCompletionFromCQE(id takt.RouteID, cqe *uring.ExtCQE) takt.StreamCompletion[CQEResult] {
 completion := takt.StreamCompletion[CQEResult]{ID: id, More: cqe.HasMore()}
 if cqe.Res >= 0 || cqe.HasBuffer() { completion.Value = cqeResult(cqe); completion.HasValue = true }
 if cqe.Res < 0 { _, completion.EventErr = decodeResult(cqe) }
 return completion
}`

const legacyStreamBackend = `package urex
func (b *StreamBackend) writeStreamCompletion(dst *takt.StreamCompletion[CQEResult], cqe *uring.ExtCQE) bool {
 tok := loadToken(cqe.Ext); id, ok := b.routes.Load(tok)
 if ok { *dst = streamCompletionFromCQE(id, cqe) }
 if !cqe.HasMore() { b.routes.Delete(tok); b.backend.retirePolledContext(cqe.Ext) }
 return ok
}
func (b *StreamBackend) releaseControlCQE(cqe *uring.ExtCQE) {
 if !cqe.HasMore() { b.backend.retirePolledContext(cqe.Ext) }
}`

const extendedCQE = `package uring
type ExtCQE struct { Flags uint32 }
func (c *ExtCQE) HasMore() bool { return cqeHasMore(c.Flags) }`

const cqeFlags = `package uring
func cqeHasMore(flags uint32) bool { return flags&IORING_CQE_F_MORE != 0 }`

const linuxFlags = `package uring
const IORING_CQE_F_MORE = 1 << 1`

func protocolExample(t *testing.T, name string) string {
	t.Helper()
	data, err := os.ReadFile(filepath.Join("..", "..", "examples", "protocol", name))
	if err != nil {
		t.Fatal(err)
	}
	return string(data)
}

func TestProtocolPackageName(t *testing.T) {
	for _, tc := range []struct{ family, file string }{
		{"http2", "window.go"}, {"websocket", "mask.go"}, {"websocket-text", "text.go"},
	} {
		t.Run(tc.family, func(t *testing.T) {
			original := protocolExample(t, tc.file)
			renamed := strings.Replace(original, "\npackage protocol\n", "\npackage transport\n", 1)
			if original == renamed {
				t.Fatal("example package clause did not change")
			}
			declarations := func(source string) string {
				t.Helper()
				data := []byte(source)
				certificate, err := refine.Certificate(tc.family, refine.Source{Path: tc.file, Data: data})
				if err != nil {
					t.Fatal(err)
				}
				digest := fmt.Sprintf("-- Go source SHA-256: %x\n", sha256.Sum256(data))
				before, after, found := strings.Cut(certificate, digest)
				if !found {
					t.Fatal("certificate omitted the input file's digest")
				}
				return before + after
			}
			if declarations(original) != declarations(renamed) {
				t.Fatal("package name changed the extracted proof")
			}
		})
	}
}

func TestContinuationOpcodeFiles(t *testing.T) {
	textReceiver := protocolExample(t, "text.go")
	receiver := refine.Source{Path: "receiver.go", Data: []byte(strings.Replace(textReceiver, "const OpContinuation = 0", "", 1))}
	opcodes := refine.Source{Path: "opcodes.go", Data: []byte("package protocol\nconst OpContinuation uint8 = iota")}
	proof, err := refine.Certificate("websocket-text", receiver, opcodes)
	if err != nil {
		t.Fatal(err)
	}
	for _, src := range []refine.Source{receiver, opcodes} {
		if !strings.Contains(proof, fmt.Sprintf("-- Go source SHA-256: %x\n", sha256.Sum256(src.Data))) {
			t.Fatalf("certificate omitted digest for %s", src.Path)
		}
	}
	if _, err := refine.Certificate("websocket-text", receiver); err == nil {
		t.Fatal("accepted an unresolved continuation opcode")
	}
	opcodes.Data = []byte("package other\nconst OpContinuation = 0")
	if _, err := refine.Certificate("websocket-text", receiver, opcodes); err == nil {
		t.Fatal("accepted an opcode declaration from another package")
	}
}

func TestFrameHelperDefer(t *testing.T) {
	source := protocolExample(t, "text.go")
	source = strings.Replace(source, "x := &c.input", "func() { defer func() {}() }(); x := &c.input", 1)
	if _, err := refine.Certificate("websocket-text", refine.Source{Path: "receiver.go", Data: []byte(source)}); err != nil {
		t.Fatal(err)
	}
}

func TestSourceRecognition(t *testing.T) {
	window := protocolExample(t, "window.go")
	mask := protocolExample(t, "mask.go")
	textReceiver := protocolExample(t, "text.go")
	for _, tc := range []struct{ family, source, from, to string }{
		{"iox", iox, "errors.Is(err, ErrMore)", "errors.Is(err, ErrWouldBlock)"},
		{"iox", iox, "OutcomeOK;", "OutcomeOK = OutcomeFailure;"},
		{"http2", window, "w.size -= n", "w.size += n"},
		{"http2", window, "int64(w.size) + int64(increment)", "int64(w.size + increment)"},
		{"websocket", mask, "^=", "="},
		{"websocket-text", textReceiver, "s.left--", "s.left++"},
		{"websocket-text", textReceiver, "c.messageBytes += x.length", "c.messageBytes = x.length"},
		{"websocket-text", textReceiver, "x := &c.input", "OpContinuation := uint8(1); x := &c.input"},
		{"websocket-text", textReceiver, "x := &c.input", "defer func() { c.messageBytes = 0 }(); x := &c.input"},
		{"websocket-text", textReceiver, "x.opcode == OpContinuation", "x.opcode != OpContinuation"},
		{"quic", quic, "<= 63", "< 63"},
	} {
		if _, err := refine.Certificate(tc.family, refine.Source{Path: "input.go", Data: []byte(tc.source)}); err != nil {
			t.Fatal(err)
		}
		change := strings.Replace(tc.source, tc.from, tc.to, 1)
		if _, err := refine.Certificate(tc.family, refine.Source{Path: "input.go", Data: []byte(change)}); err == nil {
			t.Fatalf("%s accepted %s", tc.family, tc.to)
		}
	}
}

func TestStreamRouteGeneration(t *testing.T) {
	for _, changed := range []string{"0", "route.generation + 1"} {
		source := strings.Replace(streamBackend, "tok, route.generation", "tok, "+changed, 1)
		var files []refine.Source
		for _, text := range []string{source, extendedCQE, cqeFlags, linuxFlags} {
			files = append(files, refine.Source{Path: "input.go", Data: []byte(text)})
		}
		if _, err := refine.Certificate("urex", files...); err == nil {
			t.Fatalf("accepted publication with generation %s", changed)
		}
	}
}

func TestControlContextIdentity(t *testing.T) {
	for _, tc := range []struct {
		file     int
		from, to string
	}{
		{4, "hold.terminal = ext", "hold.terminal = b.controlSQE"},
		{4, "b.returnPolledContext(hold.terminal)", "b.returnPolledContext(b.controlSQE)"},
		{4, "b.releaseControlTarget(target)", "b.releaseControlTarget(loadToken(ext))"},
		{0, "b.drainErr = zcall.Errno(-res)", "b.backend.releaseControlTarget(target)"},
		{0, "ID: id", "ID: takt.NewRouteID(id.Token(), 0)"},
	} {
		inputs := []string{streamBackend, extendedCQE, cqeFlags, linuxFlags, controlBackend}
		changed := strings.Replace(inputs[tc.file], tc.from, tc.to, 1)
		if changed == inputs[tc.file] {
			t.Fatalf("missing control path %s", tc.from)
		}
		inputs[tc.file] = changed
		var files []refine.Source
		for _, text := range inputs {
			files = append(files, refine.Source{Path: "input.go", Data: []byte(text)})
		}
		if _, err := refine.Certificate("urex", files...); err == nil {
			t.Fatalf("accepted %s", tc.to)
		}
	}
}

func TestSourceProofs(t *testing.T) {
	if _, err := verify.InspectToolchain(t.Context()); err != nil {
		if os.Getenv("KOTO_REQUIRE_LEAN") == "1" {
			t.Fatal(err)
		}
		t.Skip(err)
	}
	root := t.TempDir()
	if err := os.CopyFS(root, koto.ProofFiles()); err != nil {
		t.Fatal(err)
	}
	build := exec.CommandContext(t.Context(), "lake", "build", "Proof.Audit")
	build.Dir = root
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("build proofs: %v\n%s", err, out)
	}
	window := protocolExample(t, "window.go")
	mask := protocolExample(t, "mask.go")
	textReceiver := protocolExample(t, "text.go")
	host := []string{streamBackend, extendedCQE, cqeFlags, linuxFlags}
	custody := []string{streamBackend, extendedCQE, cqeFlags, linuxFlags, controlBackend}
	t.Run("certificate axiom audit", func(t *testing.T) {
		var files []refine.Source
		for _, src := range host {
			files = append(files, refine.Source{Path: "input.go", Data: []byte(src)})
		}
		proof, err := refine.Certificate("urex", files...)
		if err != nil {
			t.Fatal(err)
		}
		proof = strings.Replace(proof, "theorem flag_exact", "axiom assumedFlag (f : BitVec 32) : sourceMore f = more f\ntheorem flag_exact", 1)
		proof = strings.Replace(proof, ":= masked_more f", ":= assumedFlag f", 1)
		check := exec.CommandContext(t.Context(), "lake", "env", "lean", "-DwarningAsError=true", "--stdin")
		check.Dir, check.Stdin = root, strings.NewReader(proof)
		out, err := check.CombinedOutput()
		if err == nil || !strings.Contains(string(out), "Unapproved transitive axiom assumedFlag") {
			t.Fatalf("expected rejection of unchecked flag equality, got %v\n%s", err, out)
		}
	})
	for _, tc := range []struct {
		family   string
		inputs   []string
		changed  int
		from, to string
	}{
		{"iox", []string{iox}, 0, "if IsWouldBlock(err) { return OutcomeWouldBlock }", "if IsMore(err) { return OutcomeMore }; if IsWouldBlock(err) { return OutcomeWouldBlock }"},
		{"http2", []string{window}, 0, "0x7fffffff", "0x7ffffffe"},
		{"http2", []string{window}, 0, "w.size < n && n != 0", "w.size < n"},
		{"websocket", []string{mask}, 0, "i&3", "i&1"},
		{"websocket-text", []string{textReceiver}, 0, "s.low = 0xa0", "s.low = 0xa1"},
		{"websocket-text", []string{textReceiver}, 0, "c.messageBytes > uint64(cap", "c.messageBytes >= uint64(cap"},
		{"websocket-text", []string{strings.Replace(textReceiver, "const OpContinuation = 0", "", 1),
			"package protocol\nconst OpContinuation uint8 = 0"}, 1, "uint8 = 0", "uint8 = 1"},
		{"websocket-text", []string{textReceiver}, 0, "x := &c.input", "const OpContinuation = 1; x := &c.input"},
		{"quic", []string{quic}, 0, "v <= 63", "v <= 64"},
		{"urex", host, 0, "b.routes.Delete(tok); b.backend.retirePolledContext(cqe)", "b.backend.retirePolledContext(cqe); b.routes.Delete(tok)"},
		{"urex", []string{legacyStreamBackend, extendedCQE, cqeFlags, linuxFlags}, 0, "if ok", "if !ok"},
		{"urex", host, 2, "!= 0", "== 0"},
		{"urex", host, 3, "1 << 1", "1 << 4"},
		{"urex", custody, 4, "hold.pending++", "hold.pending--"},
		{"urex", custody, 4, "hold.pending != 0", "hold.pending == 0"},
		{"urex", custody, 4, "hold.terminal != nil", "hold.terminal == nil"},
		{"urex", custody, 4, "ext.UserData[trackedControlOffset] != 0", "ext.UserData[trackedControlOffset] == 0"},
	} {
		t.Run(tc.family, func(t *testing.T) {
			for _, original := range []bool{true, false} {
				var files []refine.Source
				for i, text := range tc.inputs {
					if !original && i == tc.changed {
						if !strings.Contains(text, tc.from) {
							t.Fatal("mutation did not match the source")
						}
						text = strings.Replace(text, tc.from, tc.to, 1)
					}
					files = append(files, refine.Source{Path: "input.go", Data: []byte(text)})
				}
				proof, err := refine.Certificate(tc.family, files...)
				if err != nil {
					t.Fatal(err)
				}
				check := exec.CommandContext(t.Context(), "lake", "env", "lean", "-DwarningAsError=true", "--stdin")
				check.Dir, check.Stdin = root, strings.NewReader(proof)
				output, err := check.CombinedOutput()
				if original && err != nil || !original && (err == nil || !strings.Contains(string(output), "error:")) {
					t.Fatalf("original=%t, Lean returned %v\n%s", original, err, output)
				}
			}
		})
	}
}
