// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"fmt"

	"code.hybscloud.com/iox"
)

// Each entry is the capacity of one desk's outgoing queue.
type allocation [desks]int

func fourSlots(extra int) allocation {
	var widths allocation
	for i := range widths {
		widths[i] = 4
		if i == extra {
			widths[i]++
		}
	}
	return widths
}

// Match the reports to the installed sources before using the route indices.
func placements(path string, plan *[desks]prediction) (*[desks]allocation, error) {
	var report struct {
		Format       string
		Participants []struct {
			Name string
			SHA  string `json:"source_sha256"`
		}
		Routes      []struct{ Sender, Recipient string }
		Allocations [][]int `json:"minimal_allocations"`
	}
	if err := readJSON(path, &report); err != nil {
		return nil, err
	}
	if report.Format != "koto/fifo-placements/1" || len(report.Participants) != desks ||
		len(report.Routes) != desks || len(report.Allocations) != desks {
		return nil, fmt.Errorf("expected placements for the eight-desk ballot ring")
	}
	ids := make(map[string]int, desks)
	for i, role := range report.Participants {
		if role.Name != plan[i].name || role.SHA != plan[i].source {
			return nil, fmt.Errorf("placement participant %d differs from the installed room", i)
		}
		ids[role.Name] = i
	}
	var outgoing [desks]int
	var used [desks]bool
	for j, edge := range report.Routes {
		i, ok := ids[edge.Sender]
		if !ok || used[i] || edge.Recipient != plan[(i+1)%desks].name {
			return nil, fmt.Errorf("unexpected or repeated ring route %s to %s", edge.Sender, edge.Recipient)
		}
		used[i], outgoing[j] = true, i
	}
	var choices [desks]allocation
	for _, row := range report.Allocations {
		if len(row) != desks {
			return nil, fmt.Errorf("expected eight queue widths in %v", row)
		}
		var widths allocation
		extra := -1
		for j, width := range row {
			desk := outgoing[j]
			widths[desk] = width
			switch {
			case width == 1:
			case width == 5 && extra < 0:
				extra = desk
			default:
				return nil, fmt.Errorf("unexpected ballot placement %v", row)
			}
		}
		if extra < 0 || choices[extra][extra] == 5 {
			return nil, fmt.Errorf("missing or repeated five-slot desk in %v", row)
		}
		choices[extra] = widths
	}
	return &choices, nil
}

// The worker has exclusive custody. After each fourth receive, at most the
// deciding ballot can still be in that desk's incoming queue.
func (r *room) shrinkPublished(target allocation) (int, error) {
	for i, player := range r.players {
		if len(player.port.Frames) < 9 {
			return 0, fmt.Errorf("desk %d has not published its deciding ballot and read four votes", i)
		}
		if target[i] != r.queues[i].width() && target[i] != 1 {
			return 0, fmt.Errorf("desk %d cannot shrink from %d to %d", i, r.queues[i].width(), target[i])
		}
	}
	moved := 0
	for i, width := range target {
		if width == r.queues[i].width() {
			continue
		}
		copied, err := r.installSingle(i, nil)
		if err != nil {
			return moved, err
		}
		moved += copied
	}
	return moved, nil
}

// The worker owns this lane until publication. Disjoint work can run after
// extraction. The stable address lets endpoints retry on the new queue.
func (r *room) installSingle(sender int, whileHeld func() error) (int, error) {
	m := &r.queues[sender]
	from, to := r.players[sender].port.Frames, r.players[(sender+1)%desks].port.Frames
	sent, received := min(len(from), 5), max(len(to)-5, 0)
	queued := sent - received
	if queued < 0 || queued > 1 || m.held != nil || m.writing != nil {
		return 0, fmt.Errorf("desk %d cannot move %d committed ballots and an outstanding write into one slot", sender, queued)
	}
	single := newMailbox(1)
	var value [1]byte
	if queued == 1 {
		n, err := m.Read(value[:])
		if err != nil || n != 1 || value[0] > 1 || (value[0] == 1) != from[received].Value {
			return 0, fmt.Errorf("desk %d has an unexpected ballot at offset %d", sender, received)
		}
		single.single <- value[0]
	}
	if n, err := m.Read(value[:]); n != 0 || !iox.IsWouldBlock(err) {
		return 0, fmt.Errorf("desk %d has a further ballot after %d reads: %d, %v", sender, queued, n, err)
	}
	var err error
	if whileHeld != nil {
		err = whileHeld()
	}
	m.retire()
	*m = single
	return queued, err
}
