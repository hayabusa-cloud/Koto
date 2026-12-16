// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

package lang

// PortLayout assigns a cell to each receive in source order. Width is also
// the sentinel for a receive whose reply is checked but never stored.
type PortLayout struct {
	Width int
	Cells []int
}

// Storage walks backwards. The last use of an input claims a cell. Crossing
// the receive that defines it frees that cell for an earlier input. Both
// arms of a choice are operands, including on targets with eager evaluation.
func (p *Protocol) Storage() PortLayout {
	var layout PortLayout
	for _, a := range p.Code {
		if a.Op == "recv" {
			layout.Cells = append(layout.Cells, -1)
		}
	}
	var free []int
	var use func(*Word)
	use = func(w *Word) {
		if w.Op == "input" && layout.Cells[w.N] < 0 {
			if n := len(free); n != 0 {
				layout.Cells[w.N] = free[n-1]
				free = free[:n-1]
			} else {
				layout.Cells[w.N] = layout.Width
				layout.Width++
			}
		}
		for _, arg := range w.Args {
			use(arg)
		}
	}
	n := len(layout.Cells)
	for i := len(p.Code) - 1; i >= 0; i-- {
		a := &p.Code[i]
		if a.Value != nil {
			use(a.Value)
		}
		if a.Op == "recv" {
			n--
			if cell := layout.Cells[n]; cell >= 0 {
				free = append(free, cell)
			}
		}
	}
	for i, cell := range layout.Cells {
		if cell < 0 {
			layout.Cells[i] = layout.Width
		}
	}
	return layout
}
