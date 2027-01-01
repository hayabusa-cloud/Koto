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

const wordMask = `package protocol
import ("math/bits"; "encoding/binary")
func MaskPayload(data []byte, key [4]byte) { maskBytes(data, data, key, 0) }
func maskBytes(dst, src []byte, key [4]byte, offset uint64) {
 dst = dst[:len(src)]
 i := 0
 if len(src) >= 8 {
  k := bits.RotateLeft32(binary.LittleEndian.Uint32(key[:]), -8*int(offset&3))
  mask := uint64(k)<<32 | uint64(k)
  for ; i <= len(src)-8; i += 8 {
   binary.LittleEndian.PutUint64(dst[i:], binary.LittleEndian.Uint64(src[i:])^mask)
  }
 }
 for ; i < len(src); i++ { dst[i] = src[i] ^ key[(offset+uint64(i))&3] }
}`

const quic = `package zqic
import "encoding/binary"
const MaxVarint = (1<<62)-1
func VarintLen(v uint64) int {
 switch { case v <= 63: return 1; case v <= 16383: return 2; case v <= 1073741823: return 4; case v <= MaxVarint: return 8; default: return -1 }
}
func ConsumeVarint(b []byte) (uint64, int) {
 if len(b) == 0 { return 0, 0 }
 prefix := b[0] >> 6
 length := 1 << prefix
 if len(b) < length { return 0, 0 }
 switch length {
 case 1: return uint64(b[0] & 0x3f), 1
 case 2: return uint64(binary.BigEndian.Uint16(b[:2]) & 0x3fff), 2
 case 4: return uint64(binary.BigEndian.Uint32(b[:4]) & 0x3fffffff), 4
 case 8: return binary.BigEndian.Uint64(b[:8]) & 0x3fffffffffffffff, 8
 }
 return 0, 0
}
func consumeVarintBytes(b []byte) ([]byte, int) {
 length, n := ConsumeVarint(b)
 if n == 0 || length > uint64(len(b)-n) { return nil, 0 }
 end := n + int(length)
 return b[n:end:end], end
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
				certificate, err := refine.Certificate(t.Context(), tc.family, refine.Source{Path: tc.file, Data: data})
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

func TestVoteBindings(t *testing.T) {
	receipt := protocolExample(t, "vote_end.go")
	reader := protocolExample(t, "vote.go")
	for _, tc := range []struct{ family, declaration, conflict string }{
		{"quic-vote", "type byte = uint8", ""},
		{"quic-vote", "type uint8 = byte", ""},
		{"quic-vote-end", "type uint8 = byte", ""},
		{"quic-vote", "type byte uint8", "byte"},
		{"quic-vote", "type byte = uint16", "byte"},
		{"quic-vote", "func len([]byte) int { return 1 }", "len"},
		{"quic-vote", "var nil = []byte{1}", "nil"},
		{"quic-vote-end", "const true = false", "true"},
	} {
		_, err := refine.Certificate(t.Context(), tc.family,
			refine.Source{Path: "vote_end.go", Data: []byte(receipt)},
			refine.Source{Path: "vote.go", Data: []byte(reader + "\n" + tc.declaration)})
		if tc.conflict == "" {
			if err != nil {
				t.Errorf("%s with %s: %v", tc.family, tc.declaration, err)
			}
		} else if err == nil || !strings.Contains(err.Error(), "expected predeclared "+tc.conflict+", found declaration at vote.go:") {
			t.Errorf("%s with %s: expected a binding conflict, got %v", tc.family, tc.declaration, err)
		}
	}
}

func TestVoteReceiptSource(t *testing.T) {
	receipt := protocolExample(t, "vote_end.go")
	step := refine.Source{Path: "vote.go", Data: []byte(protocolExample(t, "vote.go"))}
	for _, changed := range []string{
		receipt + "\nconst false = true\n",
		strings.Replace(receipt, "left != 0", "left == 0", 1),
		strings.Replace(receipt, "s.Used == 0", "s.Used < 0", 1),
		strings.Replace(receipt, "offset%9", "offset%offset", 1),
	} {
		if _, err := refine.Certificate(t.Context(), "quic-vote-end",
			refine.Source{Path: "vote_end.go", Data: []byte(changed)}, step); err == nil {
			t.Fatal("accepted an unsupported receipt operation")
		}
	}
}

func TestVoteReaderSource(t *testing.T) {
	receipt := refine.Source{Path: "vote_end.go", Data: []byte(protocolExample(t, "vote_end.go"))}
	reader := protocolExample(t, "vote.go")
	for _, changed := range []string{
		strings.Replace(reader, "if need <= len(first)", "if need < len(first)", 1),
		strings.Replace(reader, "Yes: head&1 != 0", "Yes: first[0]&1 != 0", 1),
		strings.Replace(reader, "first, second = second, nil", "first, second = nil, second", 1),
	} {
		if _, err := refine.Certificate(t.Context(), "quic-vote", receipt,
			refine.Source{Path: "vote.go", Data: []byte(changed)}); err == nil {
			t.Fatal("accepted a changed span or load")
		}
	}
}

func TestContinuationOpcodeFiles(t *testing.T) {
	textReceiver := protocolExample(t, "text.go")
	receiver := refine.Source{Path: "receiver.go", Data: []byte(strings.Replace(textReceiver, "const OpContinuation = 0", "", 1))}
	opcodes := refine.Source{Path: "opcodes.go", Data: []byte("package protocol\nconst OpContinuation uint8 = iota")}
	proof, err := refine.Certificate(t.Context(), "websocket-text", receiver, opcodes)
	if err != nil {
		t.Fatal(err)
	}
	for _, src := range []refine.Source{receiver, opcodes} {
		if !strings.Contains(proof, fmt.Sprintf("-- Go source SHA-256: %x\n", sha256.Sum256(src.Data))) {
			t.Fatalf("certificate omitted digest for %s", src.Path)
		}
	}
	if _, err := refine.Certificate(t.Context(), "websocket-text", receiver); err == nil {
		t.Fatal("accepted an unresolved continuation opcode")
	}
	opcodes.Data = []byte("package other\nconst OpContinuation = 0")
	if _, err := refine.Certificate(t.Context(), "websocket-text", receiver, opcodes); err == nil {
		t.Fatal("accepted an opcode declaration from another package")
	}
	opcodes.Data = []byte("package protocol\nconst OpContinuation = len([...]byte{last: 1}) - 1")
	if _, err := refine.Certificate(t.Context(), "websocket-text", receiver, opcodes); err == nil ||
		!strings.Contains(err.Error(), "opcodes.go:2:") || !strings.Contains(err.Error(), "last") {
		t.Fatalf("missing array index: %v", err)
	}
	index := refine.Source{Path: "index.go", Data: []byte("package protocol\nconst last = 1")}
	proof, err = refine.Certificate(t.Context(), "websocket-text", receiver, opcodes, index)
	if err != nil || !strings.Contains(proof, "opcode == 1") {
		t.Fatalf("expected the supplied index to determine the continuation opcode: %v", err)
	}
}

func TestTargetConstants(t *testing.T) {
	widths := strings.Replace(quic, "v <= 63", "v <= uint64(^uint(0) >> 58)", 1)
	receiver := protocolExample(t, "text.go")
	receiver = strings.Replace(receiver, "const OpContinuation = 0", "const OpContinuation = uint8(^uint(0) >> 63)", 1)
	for _, target := range []struct {
		arch          string
		limit, opcode int
	}{
		{"386", 0, 0}, {"amd64", 63, 1},
	} {
		t.Run(target.arch, func(t *testing.T) {
			t.Setenv("GOARCH", target.arch)
			for _, tc := range []struct{ family, source, want string }{
				{"quic", widths, fmt.Sprintf("if n ≤ %d then 1 else", target.limit)},
				{"websocket-text", receiver, fmt.Sprintf("def isContinuation (opcode : UInt8) : Bool := opcode == %d\n", target.opcode)},
			} {
				proof, err := refine.Certificate(t.Context(), tc.family, refine.Source{Path: "input.go", Data: []byte(tc.source)})
				if err != nil {
					t.Fatal(err)
				}
				if !strings.Contains(proof, "-- Go target: gc/"+target.arch+"\n") || !strings.Contains(proof, tc.want) {
					t.Fatalf("%s certificate for %s omitted the target or %q", tc.family, target.arch, tc.want)
				}
			}
		})
	}
}

func TestConstantDependencies(t *testing.T) {
	// Without the index binding go/types infers four elements. The selected
	// build has five and uses mask 4. An element value leaves the length at 4.
	const (
		imports = "import \"unicode/utf8\"\n"
		indexed = imports + "var lanes = [...]byte{0, 1, 2, utf8.UTFMax: 3}\n"
		literal = "[...]byte{0, 1, 2, utf8.UTFMax}"
	)
	mask := protocolExample(t, "mask.go")
	for _, tc := range []struct{ name, declarations, operand, missing string }{
		{"named index", indexed + "const mask = len(lanes)-1", "mask", "UTFMax"},
		{"repeated initializer", indexed + "const (first = len(lanes)-1; mask)", "mask", "UTFMax"},
		{"inline index", imports, "(len([...]byte{0, 1, 2, utf8.UTFMax: 3})-1)", "UTFMax"},
		{"direct dependency", imports + "const mask = utf8.UTFMax-1", "mask", "UTFMax"},
		{"unrelated array", indexed, "(len(key)-1)", ""},
		{"sibling constant", imports + "var lanes = " + literal + "\nconst mask, other = len(lanes)-1, utf8.UTFMax", "mask", ""},
		{"inline length", imports + "const mask = len(" + literal + ")-1", "mask", ""},
		{"inline capacity", imports, "(cap(" + literal + ")-1)", ""},
		{"named type", imports + "type Lanes [4]byte", "(len(Lanes{utf8.UTFMax})-1)", ""},
		{"type alias", imports + "type Lanes = [4]byte", "(cap(Lanes{utf8.UTFMax})-1)", ""},
		{"generic type", imports + "type Lanes[T any] [4]T\nvar lanes = Lanes[byte]{utf8.UTFMax}", "(len(lanes)-1)", ""},
		{"named bound", indexed + "type Lanes [len(lanes)]byte", "(len(Lanes{})-1)", "UTFMax"},
		{"named call", "type Lanes [4]byte", "(len(Lanes{next()})-1)", "next"},
		{"conversion", imports, "(len([4]byte{byte(utf8.UTFMax)})-1)", ""},
		{"initialized array", "var lanes = [4]byte{next()}", "(len(lanes)-1)", ""},
		{"inline call", "", "(len([4]byte{next()})-1)", "next"},
		{"inline receive", "", "(len([4]byte{<-ch})-1)", "ch"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := strings.Replace(mask, "package protocol", "package protocol\n"+tc.declarations, 1)
			src = strings.Replace(src, "i&3", "i&"+tc.operand, 1)
			proof, err := refine.Certificate(t.Context(), "websocket", refine.Source{Path: "mask.go", Data: []byte(src)})
			if tc.missing != "" {
				if err == nil || !strings.Contains(err.Error(), "mask.go:") || !strings.Contains(err.Error(), "unresolved "+tc.missing) {
					t.Fatalf("expected a location for %s, got %v", tc.missing, err)
				}
				return
			}
			if err != nil || !strings.Contains(proof, "i &&& 3") {
				t.Fatalf("expected the four-byte mask, got %v", err)
			}
		})
	}
}

func TestFrameHelperDefer(t *testing.T) {
	source := protocolExample(t, "text.go")
	source = strings.Replace(source, "x := &c.input", "func() { defer func() {}() }(); x := &c.input", 1)
	if _, err := refine.Certificate(t.Context(), "websocket-text", refine.Source{Path: "receiver.go", Data: []byte(source)}); err != nil {
		t.Fatal(err)
	}
}

func TestFrameReceiverBinding(t *testing.T) {
	receiver := protocolExample(t, "text.go")
	check := func(source, prefix string) error {
		const split = "if x.opcode >= 8"
		source = strings.Replace(source, split, prefix+"\n"+split, 1)
		_, err := refine.Certificate(t.Context(), "websocket-text", refine.Source{Path: "receiver.go", Data: []byte(source)})
		return err
	}

	// With a three-byte limit, charging a copy lets two two-byte frames pass.
	for _, write := range []string{
		"c = &snapshot",
		"c, n := &snapshot, 1; _ = n",
		"for _, c = range []*Conn{&snapshot} {}",
		"func() { c = &snapshot }()",
		"p := &(c); *p = &snapshot",
	} {
		err := check(receiver, "snapshot := *c; "+write)
		if err == nil || !strings.Contains(err.Error(), "receiver.go:") || !strings.Contains(err.Error(), "parseHeader receiver") {
			t.Errorf("%s: expected a receiver diagnostic, got %v", write, err)
		}
	}
	for _, local := range []string{
		"{ c := c; c = &Conn{}; _ = &c }",
		"func(c *Conn) { c = &Conn{}; _ = &c }(c)",
	} {
		if err := check(receiver, local); err != nil {
			t.Errorf("%s: %v", local, err)
		}
	}

	// Conn can be declared in another file. An unresolved range target
	// can still assign to the receiver in the full package.
	before, rest, _ := strings.Cut(receiver, "type Conn struct {")
	_, after, _ := strings.Cut(rest, "\n}")
	if err := check(before+after, "snapshot := *c; for c = range map[*Conn]int{&snapshot: 0} {}"); err == nil {
		t.Fatal("accepted a receiver assignment with Conn in an omitted file")
	}
}

func TestFrameErrorBindings(t *testing.T) {
	receiver := protocolExample(t, "text.go")
	check := func(source, prefix string) error {
		source = strings.Replace(source, "x := &c.input", prefix+"\nx := &c.input", 1)
		_, err := refine.Certificate(t.Context(), "websocket-text", refine.Source{Path: "receiver.go", Data: []byte(source)})
		return err
	}
	for _, name := range []string{"ErrPayloadLimit", "ErrProtocolViolation", "ErrMessageTooLong", "ErrBufferFull"} {
		if err := check(receiver, "var "+name+" error"); err == nil || !strings.Contains(err.Error(), name) {
			t.Errorf("local %s: got %v", name, err)
		}
	}

	// The package errors can live in a separate file outside the fragment.
	_, body, _ := strings.Cut(receiver, "const OpContinuation")
	open := "package protocol\nconst OpContinuation" + body
	if err := check(open, "{ var ErrBufferFull error; _ = ErrBufferFull }"); err != nil {
		t.Fatal(err)
	}
	if err := check(open, "var ErrBufferFull error"); err == nil {
		t.Fatal("accepted a local error when the package declaration was omitted")
	}
}

func TestPredeclaredBindings(t *testing.T) {
	receiver := protocolExample(t, "text.go")
	for _, tc := range []struct{ family, name, source string }{
		{"iox", "iota", iox + "\nconst iota = 0"},
		{"iox", "nil", iox + "\nvar nil = ErrMore"},
		{"http2", "nil", protocolExample(t, "window.go") + "\nvar nil = ErrFlowControlError"},
		{"quic-varint-decode", "len", quic + "\nfunc len([]byte) int { return 0 }"},
		{"quic-byte-field", "nil", quic + "\nvar nil = []byte{7}"},
		{"websocket", "len", wordMask + "\nfunc len([]byte) int { return 0 }"},
		{"websocket-text", "false", receiver + "\nconst false = true"},
		{"websocket-text", "uint8", receiver + "\ntype uint8 = uint16"},
		{"websocket-text", "cap", strings.Replace(receiver, "x := &c.input", "cap := func([]byte) int { return 8 }; x := &c.input", 1)},
	} {
		_, err := refine.Certificate(t.Context(), tc.family, refine.Source{Path: "input.go", Data: []byte(tc.source)})
		if err == nil || !strings.Contains(err.Error(), "predeclared "+tc.name) {
			t.Errorf("%s with shadowed %s: got %v", tc.family, tc.name, err)
		}
	}

	// A name in a nested block does not change the later capacity check.
	source := strings.Replace(receiver, "x := &c.input", "{ cap := 8; _ = cap }; x := &c.input", 1)
	if _, err := refine.Certificate(t.Context(), "websocket-text", refine.Source{Path: "receiver.go", Data: []byte(source)}); err != nil {
		t.Fatal(err)
	}
}

func TestSignatureBindings(t *testing.T) {
	const width = `package zqic
//line generated.go:100
func VarintLen(v uint64) int {
 switch { case v <= 63: return 1; case v <= 16383: return 2; case v <= 1073741823: return 4; case v <= (1<<62)-1: return 8; default: return -1 }
}
type uint64 = int64`
	_, err := refine.Certificate(t.Context(), "quic", refine.Source{Path: "width.go", Data: []byte(width)})
	if err == nil || !strings.Contains(err.Error(), "width.go:3:18: expected predeclared uint64") ||
		!strings.Contains(err.Error(), "width.go:6:6") {
		t.Errorf("expected the parameter and its declaration in the supplied file, got %v", err)
	}

	mask := protocolExample(t, "mask.go")
	for _, tc := range []struct{ family, source, name string }{
		{"websocket", mask + "\ntype byte = uint16", "byte"},
		{"http2", protocolExample(t, "window.go") + "\ntype error = any", "error"},
	} {
		_, err := refine.Certificate(t.Context(), tc.family, refine.Source{Path: "input.go", Data: []byte(tc.source)})
		if err == nil || !strings.Contains(err.Error(), "predeclared "+tc.name) {
			t.Errorf("%s accepted a different %s type: %v", tc.family, tc.name, err)
		}
	}
	if _, err := refine.Certificate(t.Context(), "websocket", refine.Source{Path: "mask.go", Data: []byte(mask + "\ntype byte = uint8")}); err != nil {
		t.Fatalf("identical byte alias: %v", err)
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
		{"websocket", wordMask, "key, 0)", "key, 1)"},
		{"websocket", wordMask, "-8*int", "8*int"},
		{"websocket", wordMask, "LittleEndian.Uint64", "BigEndian.Uint64"},
		{"websocket", wordMask, "i += 8", "i += 9"},
		{"websocket", wordMask, "(offset+uint64(i))", "uint64(i)"},
		{"websocket-text", textReceiver, "s.left--", "s.left++"},
		{"websocket-text", textReceiver, "c.messageBytes += x.length", "c.messageBytes = x.length"},
		{"websocket-text", textReceiver, "x := &c.input", "OpContinuation := uint8(1); x := &c.input"},
		{"websocket-text", textReceiver, "x := &c.input", "defer func() { c.messageBytes = 0 }(); x := &c.input"},
		{"websocket-text", textReceiver, "x.opcode == OpContinuation", "x.opcode != OpContinuation"},
		{"quic", quic, "<= 63", "< 63"},
		{"quic-varint-decode", quic, "len(b) < length", "len(b) <= length"},
		{"quic-varint-decode", quic, "BigEndian.Uint16", "LittleEndian.Uint16"},
		{"quic-byte-field", quic, "return nil, 0", "return b[:0:0], 0"},
		{"quic-byte-field", quic, "length > uint64(len(b)-n)", "int(length) > len(b)-n"},
	} {
		if _, err := refine.Certificate(t.Context(), tc.family, refine.Source{Path: "input.go", Data: []byte(tc.source)}); err != nil {
			t.Fatal(err)
		}
		change := strings.Replace(tc.source, tc.from, tc.to, 1)
		if _, err := refine.Certificate(t.Context(), tc.family, refine.Source{Path: "input.go", Data: []byte(change)}); err == nil {
			t.Fatalf("%s accepted %s", tc.family, tc.to)
		}
	}
}

func TestStreamRouteGeneration(t *testing.T) {
	for changed, source := range map[string]string{
		"zero": strings.Replace(streamBackend, "tok, route.generation", "tok, 0", 1),
		"next": strings.Replace(streamBackend, "tok, route.generation", "tok, route.generation + 1", 1),
		"no generation": strings.NewReplacer(
			"route, ok := b.routes.Load(tok)", "id, ok := b.routes.Load(tok)",
			"takt.NewRouteID(tok, route.generation)", "id",
			"retirePolledContext(cqe)", "retirePolledContext(cqe.Ext)",
		).Replace(streamBackend),
	} {
		var files []refine.Source
		for _, text := range []string{source, extendedCQE, cqeFlags, linuxFlags} {
			files = append(files, refine.Source{Path: "input.go", Data: []byte(text)})
		}
		if _, err := refine.Certificate(t.Context(), "urex", files...); err == nil {
			t.Fatalf("accepted invalid route (%s)", changed)
		}
	}
}

func TestStreamMaskUsesLinuxConstant(t *testing.T) {
	flags := strings.Replace(cqeFlags, "flags&IORING_CQE_F_MORE", "flags&flags", 1)
	constants := linuxFlags + "\nconst flags = IORING_CQE_F_MORE"
	_, err := refine.Certificate(t.Context(), "urex",
		refine.Source{Path: "stream.go", Data: []byte(streamBackend)},
		refine.Source{Path: "extended.go", Data: []byte(extendedCQE)},
		refine.Source{Path: "flags.go", Data: []byte(flags)},
		refine.Source{Path: "linux.go", Data: []byte(constants)})
	if err == nil || !strings.Contains(err.Error(), "must resolve to a constant in the Linux flag file") {
		t.Fatalf("shadowed mask: got %v", err)
	}
}

func TestControlContextIdentity(t *testing.T) {
	for _, tc := range []struct {
		file     int
		from, to string
	}{
		{0, "package urex", "package urex\nfunc len(any) int { return 0 }"},
		{0, "package urex", "package urex\ntype int = uint8"},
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
		if _, err := refine.Certificate(t.Context(), "urex", files...); err == nil {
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
	t.Run("ballot source and receipts", func(t *testing.T) {
		original := protocolExample(t, "vote_end.go")
		reader := protocolExample(t, "vote.go")
		for _, tc := range []struct {
			name, arch, family, receipt, step string
			valid                             bool
		}{
			{"64-bit offsets", "amd64", "quic-vote-end", original, reader, true},
			{"32-bit named modulus", "386", "quic-vote-end", strings.ReplaceAll(original, "9", "max") + "\nconst max = 1 + 8\n", reader, true},
			{"eight in both directions", "amd64", "quic-vote-end", strings.ReplaceAll(original, "9", "8"), reader, false},
			{"subtraction wraps", "amd64", "quic-vote-end", strings.Replace(original, " + 9 - ", " + 0 - ", 1), reader, false},
			{"64-bit two-span reader", "amd64", "quic-vote", original, reader, true},
			{"32-bit two-span reader", "386", "quic-vote", original, strings.Replace(reader, "head >> 6", "head >> 0x6", 1), true},
			{"changed width", "amd64", "quic-vote", original, strings.Replace(reader, "head >> 6", "head >> 7", 1), false},
			{"other vote only after wrap", "amd64", "quic-vote", original, strings.Replace(reader, "second[inSecond-1]&1", "second[inSecond-1]&2", 1), false},
			{"second span displaced", "386", "quic-vote", original, strings.Replace(reader, "second[inSecond-1]", "second[inSecond-2]", 1), false},
		} {
			t.Run(tc.name, func(t *testing.T) {
				t.Setenv("GOARCH", tc.arch)
				proof, err := refine.Certificate(t.Context(), tc.family,
					refine.Source{Path: "vote_end.go", Data: []byte(tc.receipt)},
					refine.Source{Path: "vote.go", Data: []byte(tc.step)})
				if err != nil {
					t.Fatal(err)
				}
				check := exec.CommandContext(t.Context(), "lake", "env", "lean", "-DwarningAsError=true", "--stdin")
				check.Dir, check.Stdin = root, strings.NewReader(proof)
				out, err := check.CombinedOutput()
				if tc.valid && err != nil || !tc.valid && (err == nil || !strings.Contains(string(out), "error:")) {
					t.Fatalf("valid=%t, Lean returned %v\n%s", tc.valid, err, out)
				}
			})
		}
	})
	t.Run("QUIC sender and receiver compose", func(t *testing.T) {
		src := refine.Source{Path: "varint.go", Data: []byte(strings.Replace(quic, "return 8;", "return 010;", 1))}
		for _, module := range []struct{ family, name string }{
			{"quic", "QUICWidth"}, {"quic-varint-decode", "QUICDecode"}, {"quic-byte-field", "QUICField"},
		} {
			certificate, err := refine.Certificate(t.Context(), module.family, src)
			if err != nil {
				t.Fatal(err)
			}
			source := module.name + ".lean"
			if err := os.WriteFile(filepath.Join(root, source), []byte(certificate), 0600); err != nil {
				t.Fatal(err)
			}
			object := filepath.Join(".lake", "build", "lib", "lean", module.name+".olean")
			check := exec.CommandContext(t.Context(), "lake", "env", "lean", "-DwarningAsError=true", "-o", object, source)
			check.Dir = root
			if output, err := check.CombinedOutput(); err != nil {
				t.Fatalf("build %s: %v\n%s", module.name, err, output)
			}
		}
		const client = `import QUICWidth
import QUICDecode
import QUICField
open Koto.Protocol.QUIC
example : extracted 1 = 1 ∧ ConsumeVarint.extracted [0x40, 0x01, 0xff] = (1, 2) := by decide
example (p q : List UInt8) : equivalentPrefixes ConsumeVarint.extracted p q = true ↔
    ∀ s, ConsumeVarint.extracted (p ++ s) = ConsumeVarint.extracted (q ++ s) :=
  equivalentPrefixes_exact ConsumeVarint.source_refines p q
example (p : List UInt8) (pending : (ConsumeVarint.extracted p).2 = 0) :
    ∃ word : Fin (2 ^ 55), restorePrefix word = some p := by
  rw [ConsumeVarint.source_refines] at pending
  exact ⟨⟨prefixCode p, prefixCode_fits pending⟩, (restorePrefix_exact _ _).2 ⟨pending, rfl⟩⟩
example : restorePrefix ⟨0, by decide⟩ = some [0xc0, 0, 0, 0, 0, 0, 0] ∧
    restorePrefix ⟨2 ^ 54, by decide⟩ = some [] ∧
    restorePrefix ⟨2 ^ 54 + 1, by decide⟩ = none := by decide
example : equivalentPrefixes ConsumeVarint.extracted [0x40, 1, 1] [0x40, 1, 2] = true ∧
    readWithRemainder [0x40, 1, 1] ≠ readWithRemainder [0x40, 1, 2] := by decide
example (ps : List (List UInt8)) (unique : ps.Nodup)
    (pending : ∀ p ∈ ps, (ConsumeVarint.extracted p).2 = 0) (n : Nat) :
    (∃ send : {p // p ∈ ps} → Fin n, ∀ p q, send p = send q →
      ∀ s, ConsumeVarint.extracted (p.val ++ s) = ConsumeVarint.extracted (q.val ++ s)) ↔
      ps.length ≤ n := by
  simp only [ConsumeVarint.source_refines] at pending ⊢
  exact pending_vocabulary_messages ps unique pending n
example (head : UInt8) (payload suffix : List UInt8) (next : List UInt8 → α)
    (span : (head :: payload).length = wireBytes head) :
    next (((head :: payload) ++ suffix).drop (ConsumeVarint.extracted ((head :: payload) ++ suffix)).2) =
      next suffix := by
  rw [ConsumeVarint.source_refines, consume_field head payload suffix span, ← span]
  simp
example : ConsumeVarintBytes.extracted [0x40, 0, 0xff] 12 = (some ⟨2, 0, 0⟩, 2) ∧
    ConsumeVarintBytes.extracted [2, 0x78] 12 = (none, 0) := by decide
example (b : List UInt8) (cap n m : Nat) (valid : b.length ≤ cap) (left right : ByteBorrow)
    (first : ConsumeVarintBytes.extracted b cap = (some left, n))
    (second : ConsumeVarintBytes.extracted (b.drop n) (cap - n) = (some right, m)) :
    left.offset + left.capacity ≤ n + right.offset ∧
      n + right.offset + right.capacity = n + m ∧ n + m ≤ b.length := by
  have tailCap : (b.drop n).length ≤ cap - n := by simp only [List.length_drop]; omega
  rw [ConsumeVarintBytes.source_refines _ _ valid] at first
  rw [ConsumeVarintBytes.source_refines _ _ tailCap] at second
  exact borrowBytes_consecutive first second
`
		check := exec.CommandContext(t.Context(), "lake", "env", "lean", "-DwarningAsError=true", "--stdin")
		check.Dir, check.Stdin = root, strings.NewReader(client)
		if output, err := check.CombinedOutput(); err != nil {
			t.Fatalf("compose QUIC certificates: %v\n%s", err, output)
		}
	})
	t.Run("certificate axiom audit", func(t *testing.T) {
		var files []refine.Source
		for _, src := range host {
			files = append(files, refine.Source{Path: "input.go", Data: []byte(src)})
		}
		proof, err := refine.Certificate(t.Context(), "urex", files...)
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
		{"websocket", []string{wordMask}, 0, "offset&3", "offset&1"},
		{"websocket-text", []string{textReceiver}, 0, "s.low = 0xa0", "s.low = 0xa1"},
		{"websocket-text", []string{textReceiver}, 0, "c.messageBytes > uint64(cap", "c.messageBytes >= uint64(cap"},
		{"websocket-text", []string{strings.Replace(textReceiver, "const OpContinuation = 0", "", 1),
			"package protocol\nconst OpContinuation uint8 = 0"}, 1, "uint8 = 0", "uint8 = 1"},
		{"websocket-text", []string{textReceiver}, 0, "x := &c.input", "const OpContinuation = 1; x := &c.input"},
		{"quic", []string{quic}, 0, "v <= 63", "v <= 64"},
		{"quic-varint-decode", []string{quic}, 0, "0x3fff), 2", "0x3ffe), 2"},
		{"quic-varint-decode", []string{quic}, 0, "0x3fff), 2", "0x3fff), 1"},
		{"quic-byte-field", []string{quic}, 0, "b[n:end:end]", "b[n:end]"},
		{"quic-byte-field", []string{quic}, 0, "length > uint64", "length >= uint64"},
		{"quic-byte-field", []string{quic}, 0, "b[n:end:end], end", "b[n:end:end], n"},
		{"quic-byte-field", []string{quic}, 0, "0x3fff), 2", "0x3ffe), 2"},
		{"urex", host, 0, "b.routes.Delete(tok); b.backend.retirePolledContext(cqe)", "b.backend.retirePolledContext(cqe); b.routes.Delete(tok)"},
		{"urex", host, 0, "if ok", "if !ok"},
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
				proof, err := refine.Certificate(t.Context(), tc.family, files...)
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
