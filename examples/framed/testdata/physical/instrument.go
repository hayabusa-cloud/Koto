// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Build a Go overlay for a private copy of the selected provider. Each
// hook must match one site. The installed module is never modified.
package main

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
)

func main() {
	dir, err := filepath.Abs("vendor/code.hybscloud.com/urex")
	if err != nil {
		panic(err)
	}
	overlay := map[string]string{}
	for file, edits := range map[string][][2]string{
		"policy_budget.go": {
			{"p.slots[e.slot].claims--", "p.slots[e.slot].claims--\n\treturned(r, e)"},
		},
		"assembly.go": {
			{"charge, err := c.endpoint.owner.reserve(", `charge, err := c.endpoint.owner.kotoReserve("assembly", `},
		},
		"native.go": {
			{"input, err := e.owner.reserve(", `input, err := e.owner.kotoReserve("input", `},
			{"control, err := e.owner.reserve(", `control, err := e.owner.kotoReserve("control", `},
			{"charge, err := e.owner.reserve(", `charge, err := e.owner.kotoReserve("output", `},
			{"return Draft{f, e, i, r.generation}, nil", `observe(c, i, ".borrow")
	return Draft{f, e, i, r.generation}, nil`},
			{"return Receipt{accepted: d}, nil", `queued(c, d.slot)
	return Receipt{accepted: d}, nil`},
			{"d.owner.returnRecord(c, d.slot)\n\treturn nil\n}\n\nfunc (f *Framed) releaseBlocks", `debit := beforeReturn(c, d.slot)
	d.owner.returnRecord(c, d.slot)
	debit()
	return nil
}

func (f *Framed) releaseBlocks`},
		},
		"native_runtime.go": {
			{"f.runtime.rememberRoute(tok, runtimeRouteSend, int32(conn))", `f.runtime.rememberRoute(tok, runtimeRouteSend, int32(conn))
	observe(c, c.head, ".submit %d %d %d", tokenID(uint64(tok)), r.offset, len(data))`},
			{"if fn := f.options.OnReceipt; fn != nil {", `notice(c, i)
	if fn := f.options.OnReceipt; fn != nil {`},
		},
		"runtime.go": {
			{"r.routes.Store(tok, route)", `r.routes.Store(tok, route)
	r.kotoIssue(tok)`},
			{"r.routes.Store(cancelTok, runtimeCompletionRoute{kind: runtimeRouteCancel, fd: target.fd, cancelPeer: tok})", `r.routes.Store(cancelTok, runtimeCompletionRoute{kind: runtimeRouteCancel, fd: target.fd, cancelPeer: tok})
	r.kotoIssue(cancelTok)`},
			{"r.routes.Delete(tok)", `if view.HasMore() {
			panic("expected one terminal completion for a dialed connection")
		}
		r.kotoRoute(".finish", tok, route)
		r.routes.Delete(tok)`},
			{"r.onSend(ctx, view, route.fd)", `c := &r.opts.Framed.conns[r.sends[Conn(route.fd)].endpoint.slot]
		observe(c, c.head, ".target %d (%d)", tokenID(uint64(tok)), view.Res)
		r.onSend(ctx, view, route.fd)`},
		},
	} {
		from := filepath.Join(dir, file)
		data, err := os.ReadFile(from)
		if err != nil {
			panic(err)
		}
		src := string(data)
		for _, edit := range edits {
			if strings.Count(src, edit[0]) != 1 {
				panic(fmt.Sprintf("expected one site for %q in %s", edit[0], file))
			}
			src = strings.Replace(src, edit[0], edit[1], 1)
		}
		to, err := filepath.Abs(filepath.Join("observed", file))
		if err != nil {
			panic(err)
		}
		if err := os.WriteFile(to, []byte(src), 0600); err != nil {
			panic(err)
		}
		overlay[from] = to
	}
	recorder, err := filepath.Abs("observed/recorder.go")
	if err != nil {
		panic(err)
	}
	overlay[filepath.Join(dir, "koto_recorder.go")] = recorder
	if err := json.NewEncoder(os.Stdout).Encode(map[string]any{"Replace": overlay}); err != nil {
		panic(err)
	}
}
