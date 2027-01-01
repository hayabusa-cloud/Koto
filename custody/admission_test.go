// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package custody_test

import (
	"testing"

	"code.hybscloud.com/koto/custody"
)

func TestAdmissions(t *testing.T) {
	var a custody.Admissions
	q := custody.Request{Token: 7, Generation: 4}
	unexpected := func(custody.Request) (bool, error) {
		t.Fatal("refused request reached provider")
		return false, nil
	}
	for _, invalid := range []custody.Request{{}, {Token: 7}, {Generation: 4}} {
		if ok, err := a.Admit(invalid, unexpected); ok || err != custody.ErrRequest || a.Issued(invalid) {
			t.Fatalf("invalid %v: %t, %v", invalid, ok, err)
		}
	}
	for _, accept := range []bool{false, true} {
		ok, err := a.Admit(q, func(id custody.Request) (bool, error) {
			if q != id || a.Issued(id) {
				t.Fatalf("unexpected admission %v", id)
			}
			if ok, err := a.Admit(id, unexpected); ok || err != custody.ErrSubmitting {
				t.Fatalf("nested admission: %t, %v", ok, err)
			}
			return accept, wait
		})
		if ok != accept || err != wait || a.Issued(q) != accept {
			t.Fatalf("accept %t: %t, %v", accept, ok, err)
		}
	}
	// A smaller unused generation and the same generation on another
	// token are both fresh. Grow the history well beyond one live slot.
	for i := uint64(1); i <= 512; i++ {
		for _, id := range []custody.Request{{Token: 7, Generation: i}, {Token: 8, Generation: i}} {
			if id == q {
				continue
			}
			if ok, err := a.Admit(id, func(custody.Request) (bool, error) { return true, nil }); !ok || err != nil {
				t.Fatalf("fresh %v: %t, %v", id, ok, err)
			}
		}
	}
	if ok, err := a.Admit(q, unexpected); ok || err != custody.ErrIssued || !a.Issued(q) {
		t.Fatalf("reused identity: %t, %v", ok, err)
	}
}

type issuer struct {
	admissions custody.Admissions
	request    custody.Request
	claim      custody.Claim[int]
	loan       custody.Loan[int]
	calls      int
}

type issuingMachine struct{}

func (*issuingMachine) Step(h *issuer) (uint64, uint32, bool, error) {
	_, err := h.admissions.Admit(h.request, func(custody.Request) (bool, error) {
		h.calls++
		_, loan, ok := h.claim.Borrow()
		if !ok {
			return false, wait
		}
		h.loan = loan
		return true, nil
	})
	return 0, 0, false, err
}

func TestAdmissionAfterWorkerMove(t *testing.T) {
	var slot custody.Slot[int]
	h := issuer{request: custody.Request{Token: 17, Generation: 3}}
	h.claim, _ = slot.Acquire(1, 42)
	first := custody.Start[issuingMachine](&h)
	if _, _, _, err := first.Step(); err != nil {
		t.Fatal(err)
	}
	next, ok := first.Move(&h)
	if !ok || !h.loan.Settle() {
		t.Fatal("lost the live loan on replacement")
	}
	if _, _, _, err := first.Step(); err != custody.ErrWorker {
		t.Fatalf("old worker: %v", err)
	}
	if _, _, _, err := next.Step(); err != custody.ErrIssued || h.calls != 1 {
		t.Fatalf("settled request: %v, %d calls", err, h.calls)
	}
	h.request.Generation++
	if _, _, _, err := next.Step(); err != nil || h.calls != 2 || !h.loan.Settle() {
		t.Fatalf("new generation: %v, %d calls", err, h.calls)
	}
	if v, ok := h.claim.Release(); !ok || v != 42 {
		t.Fatal("failed to release after settlement")
	}
}
