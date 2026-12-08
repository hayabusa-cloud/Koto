// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package branching_test

import (
	"testing"

	"code.hybscloud.com/koto/examples/branching"
)

func TestReceivedValuesAndNoncommittingPolls(t *testing.T) {
	for _, value := range []bool{false, true} {
		for _, pending := range []bool{false, true} {
			var generated branching.Echo
			var direct branching.Direct
			host := branching.Host{Reply: value, Pending: pending}
			baseline := host
			for range 7 {
				n, v, done, err := generated.Step(&host)
				dn, dv, ddone, derr := direct.Step(&baseline)
				if n != dn || v != dv || done != ddone || err != derr || host != baseline {
					t.Fatalf("reply=%t pending=%t: generated (%d,%t,%t,%v,%+v), direct (%d,%t,%t,%v,%+v)", value, pending, n, v, done, err, host, dn, dv, ddone, derr, baseline)
				}
			}
			if host.Sent != value || !host.Closed || !host.Released || host.Calls != 4+btoi(pending) {
				t.Fatalf("lost reply or duplicated action: %+v", host)
			}
		}
	}
}

func btoi(b bool) int {
	if b {
		return 1
	}
	return 0
}

func TestExecutionAllocations(t *testing.T) {
	if n := testing.AllocsPerRun(1000, func() {
		var machine branching.Echo
		host := branching.Host{Reply: true, Pending: true}
		for range 5 {
			machine.Step(&host)
		}
	}); n != 0 {
		t.Fatalf("generated execution allocations: %v", n)
	}
	if n := testing.AllocsPerRun(1000, func() {
		var machine branching.Direct
		host := branching.Host{Reply: true, Pending: true}
		for range 5 {
			machine.Step(&host)
		}
	}); n != 0 {
		t.Fatalf("direct execution allocations: %v", n)
	}
}
