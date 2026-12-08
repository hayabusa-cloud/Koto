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
	raw := fmt.Sprintf(`{"format":"koto/calls/1","rooms":[[
		{"role":"tx","source_sha256":%q,"result":null,"polls":[
			{"enter":1,"leave":2,"request":["send","rx",true],"reply":["wouldBlock"]},
			{"enter":9,"leave":10,"request":["send","rx",true],"reply":["ok",null]},
			{"enter":11,"leave":14,"request":["send","rx",true],"reply":["ok",null]},
			{"enter":15,"leave":16,"request":["close"],"reply":["ok",null]},
			{"enter":17,"leave":18,"request":["release","buffer",0],"reply":["ok",null]}]},
		{"role":"rx","source_sha256":%q,"result":null,"polls":[
			{"enter":3,"leave":4,"request":["recv","tx","Bool"],"reply":["ok",true]},
			{"enter":12,"leave":13,"request":["recv","tx","Bool"],"reply":["ok",true]},
			{"enter":19,"leave":20,"request":["close"],"reply":["ok",null]}]}
	]]}`, verify.Digest([]byte(sender)), verify.Digest([]byte(reader)))
	var trials strings.Builder
	trials.WriteString(cert)
	// Each assertion exercises the same JSON reader as the independent replay.
	for _, tc := range []struct{ name, old, new string }{
		{"original", "", ""},
		{"later identical send", `"enter":3,"leave":4`, `"enter":11,"leave":11`},
		{"changed retry", `"leave":10,"request":["send","rx",true]`, `"leave":10,"request":["send","rx",false]`},
		{"uncommitted send", `"leave":14,"request":["send","rx",true],"reply":["ok",null]`, `"leave":14,"request":["send","rx",true],"reply":["errMore"]`},
		{"wrong vote", `"reply":["ok",true]`, `"reply":["ok",false]`},
		{"wrong resource", `["release","buffer",0]`, `["release","buffer",1]`},
		{"close reported as release", `["close"]`, `["release","buffer",0]`},
		{"different return", `"result":null`, `"result":true`},
		{"wrong source", verify.Digest([]byte(reader)), strings.Repeat("0", 64)},
		{"missing room", `"rooms":[[`, `"rooms":[[],[`},
	} {
		data := raw
		if tc.old != "" {
			data = strings.Replace(raw, tc.old, tc.new, 1)
			if data == raw {
				t.Fatalf("%s: mutation missed its input", tc.name)
			}
		}
		trials.WriteString("#eval show IO Unit from do\n  let raw ← IO.ofExcept (Lean.Json.parse (")
		lang.WriteLeanString(&trials, data)
		fmt.Fprintf(&trials, "))\n  unless (CallHistory.readRooms startNetwork endNetwork history participants raw).isOk == %t do throw (IO.userError %q)\n", tc.old == "", tc.name)
	}
	if _, err := verify.Check(t.Context(), trials.String()); err != nil {
		t.Fatal(err)
	}
}
