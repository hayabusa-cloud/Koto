// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package receipt_test

import (
	"fmt"
	"strconv"
	"testing"

	"code.hybscloud.com/koto/receipt"
)

func ExampleCompose() {
	// Independent rooms use the same withdrawal policy.
	t := receipt.Table{Labels: []int{0, 1, 1, 2}, Followup: [][2]int{{0, 0}, {1, 2}, {3, 3}}}
	p, err := receipt.Compose(t, t)
	if err != nil {
		panic(err)
	}
	l, r := p.Split()
	fmt.Println(p.Size(), l.Size()*r.Size())
	m, bit := p.Encode(1, 2)
	fmt.Println(m, bit)
	fmt.Println(p.Project(m))
	fmt.Println(p.Decode(m, bit))
	// Output:
	// 10 12
	// 9 false
	// 1 1
	// 1 2
}

func TestPlacements(t *testing.T) {
	// Include a permuted table, reversed orientations, and a table
	// with no double labels. Ranks need not match label numbers.
	tables := []receipt.Table{
		{Labels: []int{0}, Followup: [][2]int{{0, 0}}},
		{Labels: []int{1, 0}, Followup: [][2]int{{1, 1}, {0, 0}}},
		{Labels: []int{0, 1, 1, 2}, Followup: [][2]int{{0, 0}, {1, 2}, {3, 3}}},
		{Labels: []int{2, 3, 0, 1, 0, 1, 3, 4}, Followup: [][2]int{{4, 2}, {3, 5}, {0, 0}, {6, 1}, {7, 7}}},
	}
	for _, a := range tables {
		for _, b := range tables {
			p, err := receipt.Compose(a, b)
			if err != nil {
				t.Fatal(err)
			}
			l, r := p.Split()
			want := min(len(a.Followup)*len(b.Labels), len(a.Labels)*len(b.Followup))
			if l.Size()*r.Size() != want || l.Retains() == r.Retains() {
				t.Fatal("separate placement", l.Size(), r.Size(), want)
			}
			// Count forced keys directly, without using ranks.
			single := func(t receipt.Table) int {
				var n int
				for _, pair := range t.Followup {
					if pair[0] == pair[1] {
						n++
					}
				}
				return n
			}
			if 2*p.Size() != len(a.Labels)*len(b.Labels)+single(a)*single(b) {
				t.Fatal("joint placement", p.Size())
			}
			seen := make([]int, p.Size())
			for x, i := range a.Labels {
				for y, j := range b.Labels {
					m, bit := p.Encode(x, y)
					seen[m]++
					if u, v := p.Project(m); u != i || v != j {
						t.Fatalf("project %d: got (%d,%d), want (%d,%d)", m, u, v, i, j)
					}
					if u, v := p.Decode(m, bit); u != x || v != y {
						t.Fatalf("decode (%d,%t): got (%d,%d), want (%d,%d)", m, bit, u, v, x, y)
					}
					left, first := l.Encode(x)
					right, second := r.Encode(y)
					if l.Project(left) != i || r.Project(right) != j ||
						l.Decode(left, first || second) != x || r.Decode(right, first || second) != y {
						t.Fatalf("independent encoders lost (%d,%d)", x, y)
					}
				}
			}
			for m, count := range seen {
				if count == 0 || count > 2 {
					t.Fatalf("label %d has %d keys", m, count)
				}
			}
		}
	}
}

func TestComposeRejectsWrongInverse(t *testing.T) {
	good := receipt.Table{Labels: []int{0}, Followup: [][2]int{{0, 0}}}
	for _, bad := range []receipt.Table{
		{},
		{Labels: []int{0, 0}, Followup: [][2]int{{0, 0}}},
		{Labels: []int{0, 0}, Followup: [][2]int{{0, 1}}},
		{Labels: []int{0, 1}, Followup: [][2]int{{0, 0}, {1, 0}}},
		{Labels: []int{0, 1}, Followup: [][2]int{{0, 0}, {2, 1}}},
	} {
		if _, err := receipt.Compose(good, bad); err == nil {
			t.Fatalf("accepted inconsistent table %+v", bad)
		}
	}
}

func table(keys, pairs int) receipt.Table {
	t := receipt.Table{Labels: make([]int, keys)}
	for k := 0; k < keys; {
		last := k
		if k >= keys-2*pairs {
			last++
		}
		t.Labels[k], t.Labels[last] = len(t.Followup), len(t.Followup)
		t.Followup = append(t.Followup, [2]int{k, last})
		k = last + 1
	}
	return t
}

func TestSeparate(t *testing.T) {
	// Saving three labels out of eight beats saving four out of sixteen.
	sites := []receipt.Table{table(16, 4), table(8, 3), table(4, 1)}
	senders, err := receipt.Separate(sites...)
	if err != nil {
		t.Fatal(err)
	}
	space := 1
	for i, s := range senders {
		space *= s.Size()
		if s.Retains() != (i == 1) {
			t.Fatalf("wrong answering site %d", i)
		}
		for k, label := range sites[i].Labels {
			m, answer := s.Encode(k)
			if s.Project(m) != label || s.Decode(m, answer) != k ||
				!s.Retains() && (answer || s.Decode(m, true) != k) {
				t.Fatal("lost report", i, k)
			}
		}
	}
	for keep := range sites {
		alternative := 1
		for i, site := range sites {
			if i == keep {
				alternative *= len(site.Followup)
			} else {
				alternative *= len(site.Labels)
			}
		}
		if space > alternative {
			t.Fatal("better choice", keep, space, alternative)
		}
	}
	var many [65]receipt.Table
	for i := range many {
		many[i] = sites[1]
	}
	tied, err := receipt.Separate(many[:]...)
	if err != nil || !tied[len(many)-1].Retains() {
		t.Fatal("large product or tie", err)
	}
	if _, err := receipt.Separate(); err == nil {
		t.Fatal("accepted empty family")
	}
	if _, err := receipt.Separate(sites[0], receipt.Table{}); err == nil {
		t.Fatal("accepted missing site table")
	}
}

func TestPlacementWordLimit(t *testing.T) {
	if strconv.IntSize != 32 {
		t.Skip("these table sizes overflow only a 32-bit int")
	}
	a, b := table(1<<15, 0), table(1<<16, (1<<15)-1)
	for _, tables := range [][2]receipt.Table{{a, b}, {b, a}} {
		p, err := receipt.Compose(tables[0], tables[1])
		if err != nil {
			t.Fatal(err)
		}
		l, r := p.Split()
		if l.Size()*r.Size() != p.Size() || p.Size() != 32768*32769 {
			t.Fatal("wrong placement at word limit")
		}
	}
	c := table(1<<16, 0)
	if _, err := receipt.Compose(a, c); err == nil {
		t.Fatal("accepted two unrepresentable placements")
	}
	// Both cross products exceed the unsigned word size.
	large := table(1<<17, 1<<15)
	s, err := receipt.Separate(large, c)
	if err != nil || !s[0].Retains() {
		t.Fatal("wrong ranking at word limit", err)
	}
}
