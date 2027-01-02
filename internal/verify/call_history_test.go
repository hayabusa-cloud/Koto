// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package verify_test

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/link"
	"code.hybscloud.com/koto/internal/verify"
)

func TestObservedCallsWithRepeatedBallots(t *testing.T) {
	requireLean(t)
	const sender = "resource buffer held; session !Bool.!Bool.end; send true; send true; close; release held; return ();"
	const reader = "resource buffer spare; session ?Bool.?Bool.end; recv Bool; release spare; recv Bool; close; return ();"
	dir := t.TempDir()
	for file, body := range map[string]string{
		"tx.koto": sender,
		"rx.koto": reader,
		"room.json": `{"format":"koto/link/1","roles":[{"name":"tx","source":"tx.koto","peers":["rx","rx"]},
			{"name":"rx","source":"rx.koto","peers":["tx","tx"]}]}`,
	} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	cert, err := link.PrepareCalls(filepath.Join(dir, "room.json"))
	if err != nil {
		t.Fatal(err)
	}
	// The first receive commits entirely between the two polls of the first
	// send. A release makes the second ballot call 3 at rx and call 2 at tx.
	const release = `,{"enter":17,"leave":18,"request":["release","buffer",0],"reply":["ok",null]}`
	const header = `{"format":"koto/calls/1","rooms":[`
	room := fmt.Sprintf(`[
		{"role":"tx","source_sha256":%q,"result":null,"polls":[
			{"enter":1,"leave":2,"request":["send","rx",true],"reply":["wouldBlock"]},
			{"enter":9,"leave":10,"request":["send","rx",true],"reply":["ok",null]},
			{"enter":11,"leave":14,"request":["send","rx",true],"reply":["ok",null]},
			{"enter":15,"leave":16,"request":["close"],"reply":["ok",null]}%s]},
		{"role":"rx","source_sha256":%q,"result":null,"polls":[
			{"enter":3,"leave":4,"request":["recv","tx","Bool"],"reply":["ok",true]},
			{"enter":11,"leave":11,"request":["release","buffer",0],"reply":["ok",null]},
			{"enter":12,"leave":13,"request":["recv","tx","Bool"],"reply":["ok",true]},
			{"enter":19,"leave":20,"request":["close"],"reply":["ok",null]}]}
	]`, verify.Digest([]byte(sender)), release, verify.Digest([]byte(reader)))
	raw := header + room + "]}"
	var trials strings.Builder
	trials.WriteString(cert)
	replace := func(data, old, new string) string {
		t.Helper()
		changed := strings.Replace(data, old, new, 1)
		if changed == data {
			t.Fatalf("missing test input %q", old)
		}
		return changed
	}
	// An earlier bad retry takes priority over a malformed release.
	// In the other order, decoding must stop at the unknown peer.
	badRetry := replace(room, `"leave":10,"request":["send","rx",true]`, `"leave":10,"request":["send","tx",true]`)
	badPeer := replace(room, `"send","rx"`, `"send","other"`)
	lateReceive := replace(room, `"enter":3,"leave":4`, `"enter":11,"leave":11`)
	lateSend := replace(room, `"enter":11,"leave":14`, `"enter":14,"leave":14`)
	const firstGap = "occurrence 1: tx call 1 (send) returned at 10 before rx call 1 (receive) entered at 11"
	const secondGap = "occurrence 3: rx call 3 (receive) returned at 13 before tx call 2 (send) entered at 14"
	// Each assertion exercises the same JSON reader as the independent replay.
	for _, tc := range []struct{ old, new, want string }{
		{"", "", ""},
		{`"rooms":`, `"rooms":[],"rooms":`, "duplicate field"},
		{`"enter":3`, `"enter":3,"enter":3`, "duplicate field"},
		{`"result":null`, `"resul\u0074":null`, ""},
		{room, lateReceive, firstGap},
		{room, lateSend, secondGap},
		{room, replace(lateReceive, `"enter":11,"leave":14`, `"enter":14,"leave":14`), firstGap},
		// Closed call intervals may share just their boundary mark.
		{`"enter":3,"leave":4`, `"enter":10,"leave":10`, ""},
		{`"enter":11,"leave":14`, `"enter":13,"leave":14`, ""},
		// Two polls can meet at one mark. The first send spans both polls.
		{`"enter":9`, `"enter":2`, ""},
		{`"enter":9`, `"enter":null`, "tx: poll 2: enter:"},
		{`"leave":10`, `"leave":false`, "tx: poll 2: leave:"},
		{room, replace(badRetry, `"leave":18`, `"leave":null`), "tx: poll 2: expected retry of send true to rx, got send true to tx"},
		{room, replace(badPeer, `"enter":9`, `"enter":1`), "tx: poll 1: unknown peer other"},
		{`"enter":9`, `"enter":1`, "tx: poll 2: entry 1 precedes previous return 2"},
		{`"leave":10`, `"leave":8`, "tx: poll 2: return 8 precedes entry 9"},
		{`"leave":10,"request":["send","rx",true]`, `"leave":10,"request":["send","rx",false]`, "tx: poll 2: expected retry of send true to rx, got send false to rx"},
		{`"leave":14,"request":["send","rx",true],"reply":["ok",null]`, `"leave":14,"request":["send","rx",true],"reply":["errMore"]`, "tx: poll 4: expected retry of send true to rx, got close"},
		{`"reply":["ok",null]`, `"reply":["ok",true]`, "tx: poll 2: expected null reply to send true to rx, got true"},
		{`"reply":["ok",true]`, `"reply":["ok",null]`, "rx: poll 1: expected Bool reply to receive Bool from tx, got null"},
		{`"recv","tx"`, `"recv","other"`, "rx: poll 1: unknown peer other"},
		{release, strings.Replace(release, `"ok",null`, `"errMore"`, 1), "tx: after poll 5: release buffer 0 pending since mark 17"},
		{`"reply":["ok",true]`, `"reply":["ok",false]`, "rx: call 1: expected receive true from tx, got receive false from tx"},
		{`"leave":14,"request":["send","rx",true]`, `"leave":14,"request":["send","rx",false]`, "tx: call 2: expected send true to rx, got send false to rx"},
		{`["release","buffer",0]`, `["release","buffer",1]`, "tx: call 4: expected release buffer 0, got release buffer 1"},
		{`["close"]`, `["release","buffer",0]`, "tx: call 3: expected close, got release buffer 0"},
		{release, "", "tx: call 4: expected release buffer 0, got end of calls"},
		{release, release + `,{"enter":20,"leave":21,"request":["close"],"reply":["ok",null]}`, "tx: call 5: expected end of calls, got close"},
		{`"result":null`, `"result":true`, "tx: expected return null, got true"},
		{`"result":null,`, "", "tx: property not found: result"},
		{`"result":null`, `"result":4`, "tx: result: expected a Unit or Boolean value"},
		{verify.Digest([]byte(reader)), strings.Repeat("0", 64), "rx: installed source digest differs"},
		{`"rooms":[[`, `"rooms":[[],[`, "expected 2 roles"},
	} {
		data := raw
		if tc.old != "" {
			data = replace(raw, tc.old, tc.new)
		}
		trials.WriteString("#eval show IO Unit from do\n  let result := CallHistory.readText startNetwork endNetwork history participants (")
		lang.WriteLeanString(&trials, data)
		trials.WriteString(")\n")
		if tc.want == "" {
			trials.WriteString("  unless result.isOk do throw (IO.userError \"rejected original\")\n")
		} else {
			fmt.Fprintf(&trials, "  let .error why := result | throw (IO.userError %q)\n  unless why.contains %q do throw (IO.userError why)\n", "accepted: "+tc.want, tc.want)
		}
	}
	if _, err := verify.Check(t.Context(), trials.String()); err != nil {
		t.Fatal(err)
	}

	// Run the exported reader without the CLI. A valid first room must
	// not hide an ambiguous result or a wrong peer in the second room.
	for _, tc := range []struct{ old, new, want string }{
		{`"result":null`, `"result":true,"resul\u0074":null`, "duplicate field"},
		{`"recv","tx"`, `"recv","rx"`, "room 1: rx: call 1: expected receive true from tx, got receive true from rx"},
		{room, badRetry, "room 1: tx: poll 2: expected retry of send true to rx, got send true to tx"},
		{room, lateSend, "room 1: " + secondGap},
	} {
		second := replace(room, tc.old, tc.new)
		_, err = verify.CheckImage(t.Context(), cert, []byte(header+room+","+second+"]}"))
		if err == nil {
			t.Fatalf("accepted %s", tc.new)
		}
		if _, audit, found := strings.Cut(err.Error(), tc.want); !found || !strings.Contains(audit, "depends on axioms") {
			t.Fatalf("expected %q before the audit, got %v", tc.want, err)
		}
	}
}

func TestIdenticalRepliesFromDistinctPeers(t *testing.T) {
	requireLean(t)
	const sender = "session !Bool.end; send true; close; return ();"
	const reader = "session ?Bool.?Bool.end; recv Bool; recv Bool; close; return ();"
	dir := t.TempDir()
	for file, content := range map[string]string{
		"player.koto":  sender,
		"referee.koto": reader,
		"room.json": `{"format":"koto/link/1","roles":[
			{"name":"referee","source":"referee.koto","peers":["striker","keeper"]},
			{"name":"striker","source":"player.koto","peers":["referee"]},
			{"name":"keeper","source":"player.koto","peers":["referee"]}]}`,
	} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(content), 0600); err != nil {
			t.Fatal(err)
		}
	}
	cert, err := link.PrepareCalls(filepath.Join(dir, "room.json"))
	if err != nil {
		t.Fatal(err)
	}
	// Both sends overlap both receives. Only the receiver's two observed
	// peer names change. Keep the very same link certificate for both runs.
	observed := func(first, second string) []byte {
		return fmt.Appendf(nil, `{"format":"koto/calls/1","rooms":[[
			{"role":"referee","source_sha256":%[1]q,"result":null,"polls":[
				{"enter":3,"leave":4,"request":["recv",%[3]q,"Bool"],"reply":["ok",true]},
				{"enter":5,"leave":6,"request":["recv",%[4]q,"Bool"],"reply":["ok",true]},
				{"enter":9,"leave":10,"request":["close"],"reply":["ok",null]}]},
			{"role":"striker","source_sha256":%[2]q,"result":null,"polls":[
				{"enter":1,"leave":7,"request":["send","referee",true],"reply":["ok",null]},
				{"enter":11,"leave":12,"request":["close"],"reply":["ok",null]}]},
			{"role":"keeper","source_sha256":%[2]q,"result":null,"polls":[
				{"enter":2,"leave":8,"request":["send","referee",true],"reply":["ok",null]},
				{"enter":13,"leave":14,"request":["close"],"reply":["ok",null]}]}
		]]}`, verify.Digest([]byte(reader)), verify.Digest([]byte(sender)), first, second)
	}
	if _, err := verify.CheckImage(t.Context(), cert, observed("striker", "keeper")); err != nil {
		t.Fatal(err)
	}
	if _, err := verify.CheckImage(t.Context(), cert, observed("keeper", "striker")); err == nil ||
		!strings.Contains(err.Error(), "expected receive true from striker, got receive true from keeper") {
		t.Fatalf("same-payload swap: %v", err)
	}
}
