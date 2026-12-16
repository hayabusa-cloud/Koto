// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package koto pairs the generated Score endpoint with the cut at its
// first release. The host can inspect the bank inside this package.
package koto

// Report contains the two labels to distribute to different workers.
type Report struct {
	Stored, Known byte
}

type Port struct {
	Cells []int
	Save  []struct {
		Values [1]uint32
		Report
	}
}

// Capture runs only the local participant. Its bank stays with the owner.
func (p *Port) Capture(turn uint32) (Report, bool) {
	var s Endpoint
	for _, input := range [...]uint32{turn, 0, 0, 0, 0} {
		if s.KotoCommit(input) != 1 {
			return Report{}, false
		}
	}
	if s.KotoOffer() != 4 || len(p.Cells) != 1 || p.Cells[0] != 0 {
		return Report{}, false
	}
	for _, row := range p.Save {
		if row.Values[0] == s.data[p.Cells[0]] {
			return row.Report, true
		}
	}
	return Report{}, false
}
