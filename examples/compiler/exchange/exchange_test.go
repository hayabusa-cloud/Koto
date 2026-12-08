// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package exchange_test

import (
	"errors"
	"fmt"
	"os"
	"slices"
	"testing"
	"time"
	"unsafe"

	"code.hybscloud.com/koto/examples/compiler/exchange"
)

func TestObservationsAndRetirement(t *testing.T) {
	var machine exchange.Exchange
	var baseline exchange.Direct
	var host, direct exchange.Host
	for action := range 4 {
		for _, progress := range []uint64{0, 7, ^uint64(0)} {
			for _, control := range []error{errors.New("would block"), errors.New("more"), errors.New("recoverable failure")} {
				host.Progress, direct.Progress = progress, progress
				host.Pending, direct.Pending = control, control
				n, value, done, err := machine.Step(&host)
				bn, bv, bd, be := baseline.Step(&direct)
				if n != progress || err != control || done || value || host.Count != action {
					t.Fatalf("noncommitting action %d: %d %t %t %v %+v", action, n, value, done, err, host)
				}
				if n != bn || value != bv || done != bd || err != be || host != direct {
					t.Fatal("baseline divergence")
				}
			}
		}
		host.Pending, direct.Pending = nil, nil
		n, value, done, err := machine.Step(&host)
		bn, bv, bd, be := baseline.Step(&direct)
		if err != nil || done != (action == 3) || value != done || host.Count != action+1 {
			t.Fatalf("completion %d: %t %t %v", action, value, done, err)
		}
		if n != bn || value != bv || done != bd || err != be || host != direct {
			t.Fatal("baseline divergence")
		}
	}
	if host.Trace != [4]byte{1, 2, 3, 4} || !host.Sent {
		t.Fatalf("wrong action trace: %+v", host)
	}
	for range 3 {
		before := host
		n, value, done, err := machine.Step(&host)
		if n != 0 || !value || !done || err != nil || host != before {
			t.Fatal("terminal poll changed the host")
		}
	}
}

func TestNoAllocation(t *testing.T) {
	if unsafe.Sizeof(exchange.Exchange{}) != unsafe.Sizeof(exchange.Direct{}) {
		t.Fatal("additional execution state")
	}
	allocations := testing.AllocsPerRun(1000, func() {
		var machine exchange.Exchange
		var host exchange.Host
		for range 4 {
			machine.Step(&host)
		}
	})
	if allocations != 0 {
		t.Fatalf("%g allocations per execution", allocations)
	}
}

func BenchmarkGenerated(b *testing.B) {
	b.ReportAllocs()
	for b.Loop() {
		var machine exchange.Exchange
		var host exchange.Host
		for range 4 {
			machine.Step(&host)
		}
	}
}

func BenchmarkDirect(b *testing.B) {
	b.ReportAllocs()
	for b.Loop() {
		var machine exchange.Direct
		var host exchange.Host
		for range 4 {
			machine.Step(&host)
		}
	}
}

// This optional local probe measures a closed-loop four-action execution plus
// timestamp overhead. It is not a network, queueing, or deadline measurement.
func TestCostSample(t *testing.T) {
	if os.Getenv("KOTO_COST") != "1" {
		t.Skip("set KOTO_COST=1 for the local timing probe")
	}
	const count = 100000
	var generated, direct [count]int64
	for range 10000 {
		var machine exchange.Exchange
		var baseline exchange.Direct
		var h, d exchange.Host
		for range 4 {
			machine.Step(&h)
			baseline.Step(&d)
		}
	}
	start := time.Now()
	for i := range count {
		measureGenerated := func() {
			var machine exchange.Exchange
			var host exchange.Host
			before := time.Now()
			for range 4 {
				machine.Step(&host)
			}
			generated[i] = time.Since(before).Nanoseconds()
			if host.Count != 4 {
				t.Fatal("incomplete generated execution")
			}
		}
		measureDirect := func() {
			var machine exchange.Direct
			var host exchange.Host
			before := time.Now()
			for range 4 {
				machine.Step(&host)
			}
			direct[i] = time.Since(before).Nanoseconds()
			if host.Count != 4 {
				t.Fatal("incomplete direct execution")
			}
		}
		if i%2 == 0 {
			measureGenerated()
			measureDirect()
		} else {
			measureDirect()
			measureGenerated()
		}
	}
	duration := time.Since(start)
	slices.Sort(generated[:])
	slices.Sort(direct[:])
	t.Logf("samples=%d warmup=10000 duration=%s generated_p99.9=%dns direct_p99.9=%dns timestamp_overhead=included", count, duration, generated[(999*count+999)/1000-1], direct[(999*count+999)/1000-1])
}

func ExampleExchange() {
	var machine exchange.Exchange
	var host exchange.Host
	for {
		_, value, done, err := machine.Step(&host)
		if err != nil {
			panic(err)
		}
		if done {
			fmt.Println(value, host.Trace)
			break
		}
	}
	// Output: true [1 2 3 4]
}
