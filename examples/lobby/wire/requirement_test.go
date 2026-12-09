// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package wire_test

import (
	"bytes"
	"testing"

	"code.hybscloud.com/cove"
	"code.hybscloud.com/koto/examples/lobby/wire"
)

type ballotCut struct {
	remaining int
	closed    bool
	owned     bool
}

var releaseAt cove.Req[ballotCut] = func(s ballotCut) bool { return s.closed && s.owned }

// Reach a cut through public port calls. The last two steps close and release.
func ballotAt(t *testing.T, slots, steps int) (*wire.Port, ballotCut) {
	t.Helper()
	route := make([]wire.StreamPeer, slots)
	for i := range route {
		route[i] = wire.StreamPeer{Name: "table", Conn: new(bytes.Buffer)}
	}
	p := wire.NewStreams(route)
	for i := range steps {
		var err error
		switch {
		case i < slots:
			_, err = p.SendBool(true)
		case i == slots:
			_, err = p.Close()
		default:
			_, err = p.ReleaseBallot()
		}
		if err != nil {
			t.Fatalf("reach cut %d on a %d-message route: %v", i+1, slots, err)
		}
	}
	commits := p.Committed()
	return p, ballotCut{remaining: max(0, slots-commits), closed: commits > slots, owned: !p.Finished()}
}

func TestQuotedBallotRequirements(t *testing.T) {
	type room struct{ ballot ballotCut }
	ballotState := func(r room) ballotCut { return r.ballot }
	for _, tc := range []struct {
		name string
		req  cove.Req[ballotCut]
		poll func(*wire.Port) (uint64, error)
	}{
		{"exchange", func(s ballotCut) bool { return s.owned && !s.closed && s.remaining > 0 },
			func(p *wire.Port) (uint64, error) { return p.SendBool(true) }},
		{"release", releaseAt, (*wire.Port).ReleaseBallot},
	} {
		t.Run(tc.name, func(t *testing.T) {
			quoted := cove.ReifyReq(tc.req)
			projected := cove.ExprPullback(quoted, ballotState)
			requote := cove.ReifyReq(cove.ReflectReq(projected))
			for slots := range 3 {
				for steps := range slots + 3 {
					p, s := ballotAt(t, slots, steps)
					_, err := tc.poll(p)
					admitted := err == nil
					if cove.Need(s, tc.req) != admitted || cove.NeedExpr(s, quoted) != admitted ||
						cove.NeedExpr(room{s}, requote) != admitted {
						t.Fatalf("%d-message route after %d commits: admission %t, poll error %v", slots, steps, admitted, err)
					}
				}
			}
		})
	}
}

func TestReadGuardedBallot(t *testing.T) {
	var ballots [4][2]byte
	expr := cove.ReifyReq(releaseAt)
	rule := cove.Require("release", releaseAt)
	ruleExpr := cove.RequireExpr("release", expr)
	checked := cove.Guard(releaseAt, &ballots[0])
	checkedExpr := cove.GuardExpr(expr, &ballots[1])
	guarded := cove.GuardRule(rule, &ballots[2])
	guardedExpr := cove.GuardRuleExpr(ruleExpr, &ballots[3])
	for steps := range 3 {
		p, s := ballotAt(t, 0, steps)
		_, err := p.ReleaseBallot()
		admitted := err == nil
		want := cove.Report{Checked: 1}
		if !admitted {
			want.Failed = "release"
		}
		if checked.Check(s) != admitted || checkedExpr.Check(s) != admitted ||
			cove.Need(s, releaseAt) != admitted || cove.NeedExpr(s, expr) != admitted {
			t.Fatalf("release requirement at %+v, poll error %v", s, err)
		}
		if guarded.Check(s) != want || guardedExpr.Check(s) != want ||
			cove.CheckRule(s, rule) != want || cove.CheckRuleExpr(s, ruleExpr) != want {
			t.Fatalf("release rule at %+v, want report %+v", s, want)
		}
	}
	if checked.Value != &ballots[0] || checkedExpr.Value != &ballots[1] ||
		guarded.Value != &ballots[2] || guardedExpr.Value != &ballots[3] {
		t.Fatal("inspecting a release guard changed the ballot returned to its owner")
	}
}
