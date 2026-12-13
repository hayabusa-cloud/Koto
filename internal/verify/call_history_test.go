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
	const reader = "session ?Bool.?Bool.end; recv Bool; recv Bool; close; return ();"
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
	// send. The next identical ballot belongs to a distinct occurrence.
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
			{"enter":12,"leave":13,"request":["recv","tx","Bool"],"reply":["ok",true]},
			{"enter":19,"leave":20,"request":["close"],"reply":["ok",null]}]}
	]`, verify.Digest([]byte(sender)), release, verify.Digest([]byte(reader)))
	raw := header + room + "]}"
	var trials strings.Builder
	trials.WriteString(cert)
	// Each assertion exercises the same JSON reader as the independent replay.
	for _, tc := range []struct{ old, new, want string }{
		{"", "", ""},
		{`"enter":3,"leave":4`, `"enter":11,"leave":11`, "occurrence 1"},
		{`"leave":10,"request":["send","rx",true]`, `"leave":10,"request":["send","rx",false]`, "tx: polls"},
		{`"leave":14,"request":["send","rx",true],"reply":["ok",null]`, `"leave":14,"request":["send","rx",true],"reply":["errMore"]`, "tx: polls"},
		{`"reply":["ok",true]`, `"reply":["ok",false]`, "rx: call 1: expected receive true from tx, got receive false from tx"},
		{`"leave":14,"request":["send","rx",true]`, `"leave":14,"request":["send","rx",false]`, "tx: call 2: expected send true to rx, got send false to rx"},
		{`["release","buffer",0]`, `["release","buffer",1]`, "tx: call 4: expected release buffer 0, got release buffer 1"},
		{`["close"]`, `["release","buffer",0]`, "tx: call 3: expected close, got release buffer 0"},
		{release, "", "tx: call 4: expected release buffer 0, got end of calls"},
		{release, release + `,{"enter":20,"leave":21,"request":["close"],"reply":["ok",null]}`, "tx: call 5: expected end of calls, got close"},
		{`"result":null`, `"result":true`, "tx: expected return null, got true"},
		{verify.Digest([]byte(reader)), strings.Repeat("0", 64), "source digest differs for rx"},
		{`"rooms":[[`, `"rooms":[[],[`, "expected 2 roles"},
	} {
		data := raw
		if tc.old != "" {
			data = strings.Replace(raw, tc.old, tc.new, 1)
			if data == raw {
				t.Fatalf("%s: mutation missed its input", tc.want)
			}
		}
		trials.WriteString("#eval show IO Unit from do\n  let raw ← IO.ofExcept (Lean.Json.parse (")
		lang.WriteLeanString(&trials, data)
		trials.WriteString("))\n  let result := CallHistory.readRooms startNetwork endNetwork history participants raw\n")
		if tc.want == "" {
			trials.WriteString("  unless result.isOk do throw (IO.userError \"rejected original\")\n")
		} else {
			fmt.Fprintf(&trials, "  let .error why := result | throw (IO.userError %q)\n  unless why.contains %q do throw (IO.userError why)\n", "accepted: "+tc.want, tc.want)
		}
	}
	if _, err := verify.Check(t.Context(), trials.String()); err != nil {
		t.Fatal(err)
	}

	// The standalone reader rejects the second room even though the first
	// one completes. Show the local error before the certificate's audit.
	wrongPeer := strings.Replace(room, `"recv","tx"`, `"recv","rx"`, 1)
	_, err = verify.CheckImage(t.Context(), cert, []byte(header+room+","+wrongPeer+"]}"))
	const problem = "room 1: rx: call 1: expected receive true from tx, got receive true from rx"
	if err == nil {
		t.Fatal("accepted a receive from the wrong peer")
	}
	if _, audit, found := strings.Cut(err.Error(), problem); !found || !strings.Contains(audit, "depends on axioms") {
		t.Fatalf("expected %q before the audit, got %v", problem, err)
	}
}
