// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"strings"
)

// RankMismatch explains two distinct, in-range ranks of the same checked
// type. The optional peer is the sender in a linked recording.
func (p *Protocol) RankMismatch(typ string, want, got uint32, peer string) error {
	from := ""
	if peer != "" {
		from = " from " + peer
	}
	types := protocolTypes()
	for _, d := range p.Types {
		types[d.Name] = d
	}
	d := types[typ]
	if tags := d.tags(); tags != nil {
		return fmt.Errorf("expected rank %d (%s)%s, got rank %d (%s)", want, tags[want].Name, from, got, tags[got].Name)
	}

	// Follow one path through the declarations. Equal fields can share
	// arbitrarily large subtrees without any need to expand their values.
	var msg strings.Builder
	fmt.Fprintf(&msg, "expected rank %d%s, got rank %d\n  %s", want, from, got, typ)
descend:
	for {
		if d.Product {
			stride := d.Size
			for _, field := range d.Members {
				child := types[field.Type]
				stride /= child.Size
				x, y := want/stride%child.Size, got/stride%child.Size
				if x != y {
					fmt.Fprintf(&msg, ".%s", field.Name)
					d, want, got = child, x, y
					continue descend
				}
			}
			panic("distinct product ranks agree on every field")
		}
		a, x := d.payload(types, want)
		b, y := d.payload(types, got)
		if a != b {
			return fmt.Errorf("%s: expected %s, got %s", msg.String(), a.Name, b.Name)
		}
		fmt.Fprintf(&msg, ".%s", a.Name)
		d, want, got = types[a.Type], x, y
	}
}

// Constructors occupy consecutive intervals of their payload widths.
func (d Data) payload(types map[string]Data, rank uint32) (Member, uint32) {
	for _, m := range d.Members {
		width := types[m.Type].Size
		if rank < width {
			return m, rank
		}
		rank -= width
	}
	panic("rank outside sum")
}
