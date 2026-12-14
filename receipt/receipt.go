// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package receipt combines independent Koto follow-up tables.
// Each attempt has its own report key. The original publishers can read
// their labels immediately. One later Boolean recovers all report keys.
//
// Use the tables from checked 'koto link -followup' results. The host
// binds the reports to their attempts and keeps those bindings across a
// change of plans. Recovering a report does not grant permission to publish.
package receipt

import (
	"errors"
	"fmt"
	"math"
	"math/bits"
	"slices"
)

// Table is the part of applied.rollout.receipts used by Compose and Separate.
// Labels maps a report key to the first message. Followup lists its
// possible keys in false, true order, repeating a key if it is unique.
type Table struct {
	Labels   []int    `json:"labels"`
	Followup [][2]int `json:"followup"`
}

// A rank exists only for labels with two distinct keys.
type index struct {
	Table
	rank   []int
	paired []int
}

func checked(t Table) (*Table, error) {
	if len(t.Labels) == 0 || len(t.Followup) == 0 {
		return nil, errors.New("missing follow-up table")
	}
	for m, keys := range t.Followup {
		for _, k := range keys {
			if k < 0 || k >= len(t.Labels) || t.Labels[k] != m {
				return nil, fmt.Errorf("label %d does not own key %d", m, k)
			}
		}
	}
	for k, m := range t.Labels {
		if m < 0 || m >= len(t.Followup) || t.Followup[m][0] != k && t.Followup[m][1] != k {
			return nil, fmt.Errorf("key %d has no inverse at label %d", k, m)
		}
	}
	if empty := t.Followup[t.Labels[0]]; empty[0] != empty[1] {
		return nil, errors.New("the empty report must have its own label")
	}
	return &Table{slices.Clone(t.Labels), slices.Clone(t.Followup)}, nil
}

func ranks(t *Table) *index {
	p := &index{Table: *t, rank: make([]int, len(t.Followup))}
	for m, keys := range t.Followup {
		p.rank[m] = -1
		if keys[0] != keys[1] {
			p.rank[m] = len(p.paired)
			p.paired = append(p.paired, m)
		}
	}
	return p
}

// Product is the code for a site that sees both reports. Keep the
// product with the installed tables. Methods require in-range keys
// and labels from those tables.
type Product struct {
	left, right *index
	base        int
	leftFull    bool
}

// Compose indexes the two tables in linear time and space. It checks
// their inverses and requires the selected sizes to fit in an int.
// The original certificates establish compatibility and minimality.
// Every combination of reports must be possible for the bounds to apply.
func Compose(left, right Table) (Product, error) {
	a, err := checked(left)
	if err != nil {
		return Product{}, fmt.Errorf("left: %w", err)
	}
	b, err := checked(right)
	if err != nil {
		return Product{}, fmt.Errorf("right: %w", err)
	}
	// Either separate placement bounds the joint alphabet. The larger
	// alternative may overflow even when the selected one fits.
	n, m := len(a.Labels), len(b.Labels)
	l, r := len(a.Followup), len(b.Followup)
	leftFits, rightFits := n <= math.MaxInt/r, m <= math.MaxInt/l
	if !leftFits && !rightFits {
		return Product{}, errors.New("receipt alphabet exceeds int")
	}
	return Product{ranks(a), ranks(b), l * r, preferRight(a, b)}, nil
}

// Size counts possible first messages, excluding the retained bit.
func (p Product) Size() int {
	return p.base + len(p.left.paired)*len(p.right.paired)
}

// Encode returns the first message and the single answer to retain.
func (p Product) Encode(x, y int) (message int, answer bool) {
	a, b := p.left, p.right
	i, j := a.Labels[x], b.Labels[y]
	u, v := a.rank[i], b.rank[j]
	l, r := a.Followup[i][0] != x, b.Followup[j][0] != y
	if u >= 0 && v >= 0 && l != r {
		return p.base + u*len(b.paired) + v, l
	}
	if u < 0 {
		l = r
	}
	return i*len(b.Followup) + j, l
}

// Project gives each original publisher its label before the answer arrives.
func (p Product) Project(message int) (left, right int) {
	if message < p.base {
		n := len(p.right.Followup)
		return message / n, message % n
	}
	k, n := message-p.base, len(p.right.paired)
	return p.left.paired[k/n], p.right.paired[k%n]
}

func (t Table) read(m int, bit bool) int {
	if bit {
		return t.Followup[m][1]
	}
	return t.Followup[m][0]
}

// Decode recovers both original keys after the answer arrives.
func (p Product) Decode(message int, answer bool) (x, y int) {
	i, j := p.Project(message)
	return p.left.read(i, answer), p.right.read(j, answer != (message >= p.base))
}

// Sender is one independent observer's code when the sites are separate.
// Use only keys and messages in range for the installed table.
type Sender struct {
	table *Table
	full  bool
}

// Compare labels per key exactly, without forming the product of all sites.
func preferRight(left, right *Table) bool {
	a, b := bits.Mul(uint(len(left.Labels)), uint(len(right.Followup)))
	c, d := bits.Mul(uint(len(right.Labels)), uint(len(left.Followup)))
	return a < c || a == c && b <= d
}

// Separate assigns one sender to each independent site, in input order.
// It minimizes the number of possible tuples of first messages. The last
// site with the least ratio of labels to keys retains the one shared answer.
// No combined index or bound on the product of the table sizes is needed.
func Separate(tables ...Table) ([]Sender, error) {
	if len(tables) == 0 {
		return nil, errors.New("no reporting sites")
	}
	senders := make([]Sender, len(tables))
	keep := 0
	for i, t := range tables {
		table, err := checked(t)
		if err != nil {
			return nil, fmt.Errorf("site %d: %w", i, err)
		}
		senders[i] = Sender{table, true}
		if i != 0 && preferRight(senders[keep].table, table) {
			keep = i
		}
	}
	senders[keep].full = false
	return senders, nil
}

// Split chooses the smaller first alphabet for separate encoders.
// One site sends its entire key. Only the other site keeps an answer.
// The decision depends on the two tables alone, before either report.
func (p Product) Split() (left, right Sender) {
	return Sender{&p.left.Table, p.leftFull}, Sender{&p.right.Table, !p.leftFull}
}

// Size counts the messages this sender can emit.
func (s Sender) Size() int {
	if s.full {
		return len(s.table.Labels)
	}
	return len(s.table.Followup)
}

// Retains reports which sender supplies the later Boolean if requested.
// For a label with only one key, either answer recovers that key.
func (s Sender) Retains() bool { return !s.full }

// Encode returns this site's message and its answer, if any.
func (s Sender) Encode(key int) (message int, answer bool) {
	if s.full {
		return key, false
	}
	m := s.table.Labels[key]
	return m, key != s.table.Followup[m][0]
}

// Project reads the original label without the answer.
func (s Sender) Project(message int) int {
	if s.full {
		return s.table.Labels[message]
	}
	return message
}

// Decode returns the original key. All sites accept the same answer.
func (s Sender) Decode(message int, answer bool) int {
	if s.full {
		return message
	}
	return s.table.read(message, answer)
}
