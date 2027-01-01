// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Run the checked ballot ring on bounded session endpoints.
package main

import (
	"flag"
	"fmt"
	"os"
	"slices"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/koto/examples/lobby/internal/input"
	"code.hybscloud.com/koto/examples/lobby/testdata/ballots/away"
	"code.hybscloud.com/koto/examples/lobby/testdata/ballots/home"
	"code.hybscloud.com/koto/examples/lobby/wire"
)

const desks = 8

type machine interface {
	Step(*wire.Port) (uint64, bool, bool, error)
}

type prediction struct {
	name    string
	source  string
	result  bool
	frames  []wire.Frame
	newRole func() machine
}

func readJSON(path string, result any) error {
	data, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	return input.Decode(path, data, result)
}

func predictions(path string) ([desks]prediction, error) {
	var plan [desks]prediction
	var report struct {
		Format       string
		Minimum      int `json:"minimum_uniform_capacity"`
		Participants []struct {
			Name  string
			SHA   string `json:"source_sha256"`
			Value input.Value
		}
		Turns []struct {
			Actor, Operation, Peer string
			Value                  input.Value
		}
	}
	if err := readJSON(path, &report); err != nil {
		return plan, err
	}
	if report.Format != "koto/fifo-link-result/1" || report.Minimum != 5 || len(report.Participants) != desks {
		return plan, fmt.Errorf("expected the checked eight-desk ballot ring at uniform capacity five")
	}
	installed := make(map[string]func() machine)
	for name, build := range map[string]func() machine{"home": func() machine { return &home.Role{} }, "away": func() machine { return &away.Role{} }} {
		var record struct {
			SHA string `json:"source_sha256"`
		}
		if err := readJSON(name+"/role_koto.go.json", &record); err != nil {
			return plan, err
		}
		installed[record.SHA] = build
	}
	ids := make(map[string]int)
	for i, p := range report.Participants {
		result, ok := p.Value.AsBool()
		if !ok || installed[p.SHA] == nil {
			return plan, fmt.Errorf("missing compiled Boolean role for %s", p.Name)
		}
		ids[p.Name] = i
		plan[i] = prediction{name: p.Name, source: p.SHA, result: result, newRole: installed[p.SHA]}
	}
	for _, t := range report.Turns {
		if t.Operation == "local" {
			continue
		}
		i, ok := ids[t.Actor]
		ballot, present := t.Value.AsBool()
		if !ok || (t.Operation != "send" && t.Operation != "receive") || !present {
			return plan, fmt.Errorf("unexpected ballot turn %s %s", t.Actor, t.Operation)
		}
		plan[i].frames = append(plan[i].frames, wire.Frame{Peer: t.Peer, Sent: t.Operation == "send", Value: ballot})
	}
	for i, p := range plan {
		if len(p.frames) != 10 {
			return plan, fmt.Errorf("%s has %d wire actions", p.name, len(p.frames))
		}
		for j, f := range p.frames {
			peer := (i + desks - 1) % desks
			if j < 5 {
				peer = (i + 1) % desks
			}
			if f.Sent != (j < 5) || f.Peer != plan[peer].name {
				return plan, fmt.Errorf("%s action %d is outside the five-ballot ring", p.name, j)
			}
		}
	}
	return plan, nil
}

type player struct {
	role machine
	port *wire.Port
	done bool
}

type room struct {
	queues          [desks]mailbox
	players         [desks]player
	plan            *[desks]prediction
	sends, receives int
}

func newRoom(plan *[desks]prediction, widths allocation) *room {
	r := &room{plan: plan}
	for i, width := range widths {
		r.queues[i] = newMailbox(width)
	}
	for i, p := range plan {
		var route []wire.StreamPeer
		for _, f := range p.frames {
			q := &r.queues[i]
			if !f.Sent {
				q = &r.queues[(i+desks-1)%desks]
			}
			route = append(route, wire.StreamPeer{Name: f.Peer, Conn: q})
		}
		r.players[i] = player{role: p.newRole(), port: wire.NewStreams(route)}
	}
	return r
}

func (r *room) step(i int) (bool, error) {
	p := &r.players[i]
	if p.done {
		return false, nil
	}
	before := len(p.port.Frames)
	_, result, done, err := p.role.Step(p.port)
	if iox.IsWouldBlock(err) {
		return false, nil
	}
	if err != nil {
		return false, err
	}
	if len(p.port.Frames) > before {
		frame := p.port.Frames[before]
		if before >= len(r.plan[i].frames) || frame != r.plan[i].frames[before] {
			return false, fmt.Errorf("%s ballot %d differs from its certificate", r.plan[i].name, before)
		}
		if frame.Sent {
			r.sends++
		} else {
			r.receives++
		}
	}
	if done {
		if result != r.plan[i].result || !p.port.Finished() || !slices.Equal(p.port.Frames, r.plan[i].frames) {
			return false, fmt.Errorf("%s finished with the wrong votes, return, or ballot custody", r.plan[i].name)
		}
		p.done = true
	}
	return true, nil
}

func (r *room) steps(i, n int) error {
	for range n {
		changed, err := r.step(i)
		if err != nil {
			return err
		}
		if !changed {
			return fmt.Errorf("desk %d could not take its certified turn", i)
		}
	}
	return nil
}

func (r *room) poll() (bool, error) {
	progress := false
	for i := range r.players {
		changed, err := r.step(i)
		if err != nil {
			return false, err
		}
		progress = progress || changed
	}
	return progress, nil
}

func (r *room) advanceUntil(reached func() bool) error {
	for !reached() {
		advanced, err := r.poll()
		if err != nil {
			return err
		}
		if !advanced {
			return fmt.Errorf("stalled after %d sends and %d receives", r.sends, r.receives)
		}
	}
	return nil
}

func (r *room) moveSlot(from, to int) bool {
	if r.queues[from].held != nil {
		return false
	}
	r.queues[from].extra, r.queues[to].extra = false, true
	return true
}

func (r *room) retire() {
	for i := range r.queues {
		r.queues[i].retire()
	}
}

func baseline(plan *[desks]prediction) error {
	r := newRoom(plan, fourSlots(-1))
	defer r.retire()
	for {
		changed, err := r.poll()
		if err != nil {
			return err
		}
		if !changed {
			if r.sends != 4*desks || r.receives != 0 {
				return fmt.Errorf("four-slot stall has %d sends and %d receives", r.sends, r.receives)
			}
			return nil
		}
	}
}

func play(plan *[desks]prediction, slot int, target *allocation) error {
	r := newRoom(plan, fourSlots(slot))
	defer r.retire()
	for i := range desks {
		if err := r.steps(i, 4); err != nil {
			return err
		}
	}
	if err := r.steps(slot, 1); err != nil {
		return err
	}
	next := (slot + 1) % desks
	if r.queues[slot].held == nil || r.moveSlot(slot, next) {
		return fmt.Errorf("the fifth ballot must prevent a slot move")
	}
	// The successor receives the machines, their ports and every pending
	// suspension. The sending worker stops polling before the handoff.
	finished := make(chan error, 1)
	go func() { finished <- r.finish(slot, next, target) }()
	return <-finished
}

func (r *room) finish(slot, next int, target *allocation) error {
	if err := r.steps(slot, 4); err != nil { // Read the predecessor's first four ballots.
		return err
	}
	for k := 1; k < desks; k++ {
		desk := (slot + desks - k) % desks
		if err := r.steps(desk, 5); err != nil { // Send the fifth, then read four.
			return err
		}
	}
	if r.sends != 5*desks || r.receives != 4*desks || !r.moveSlot(slot, next) {
		return fmt.Errorf("could not move the slot at the eight-ballot cut")
	}
	if target != nil {
		if _, err := r.shrinkPublished(*target); err != nil {
			return err
		}
		var last allocation
		for i := range last {
			last[i] = 1
		}
		if _, err := r.shrinkPublished(last); err != nil {
			return err
		}
	}
	return r.complete()
}

func (r *room) complete() error {
	return r.advanceUntil(func() bool {
		for _, p := range r.players {
			if !p.done {
				return false
			}
		}
		return true
	})
}

func run(path, layoutPath, blockedPath, publishedPath, guardPath string, rooms int) error {
	plan, err := predictions(path)
	if err != nil {
		return err
	}
	if rooms < desks {
		return fmt.Errorf("use at least %d rooms to exercise each placement", desks)
	}
	if err := baseline(&plan); err != nil {
		return err
	}
	var choices *[desks]allocation
	if layoutPath != "" {
		choices, err = placements(layoutPath, &plan)
		if err != nil {
			return err
		}
	}
	var blocked, published *liveCut
	if blockedPath != "" || publishedPath != "" {
		if blockedPath == "" || publishedPath == "" {
			return fmt.Errorf("supply both the blocked and published cut reports")
		}
		if blocked, err = readLiveCut(blockedPath, &plan); err != nil {
			return err
		}
		if published, err = readLiveCut(publishedPath, &plan); err != nil {
			return err
		}
	}
	var guard *liveCut
	if guardPath != "" {
		guard, err = readLiveCut(guardPath, &plan)
		if err != nil {
			return err
		}
		if guard.guard == nil && guard.monitor == nil {
			return fmt.Errorf("the report cut needs a proposed layout or a queue monitor")
		}
	}
	transfers := make([]int, rooms)
	rolling := make([]laneMoves, rooms)
	var fixed, allWidths, oneSlot reportAlphabet
	if guard != nil && guard.guard != nil {
		fixed = alphabet(guard.guard.Requirements)
	}
	if guard != nil && guard.monitor != nil {
		allWidths, oneSlot = guard.subscriptions()
		for i := range desks {
			if !slices.Equal(allWidths[i], []int{6, 7, 8, 9, 10}) || !slices.Equal(oneSlot[i], []int{9}) {
				return fmt.Errorf("unexpected report thresholds for desk %d: %v, %v", i, allWidths[i], oneSlot[i])
			}
		}
	}
	results := make(chan error, rooms)
	for i := range rooms {
		go func() {
			slot := i % desks
			if guard != nil && guard.guard != nil {
				moved, err := handoffReported(&plan, guard, &fixed, i)
				if err != nil {
					results <- err
					return
				}
				transfers[i] = moved
			}
			if guard != nil && guard.monitor != nil {
				book := &allWidths
				if i%2 == 0 {
					book = &oneSlot
				}
				moves, err := playMonitored(&plan, guard, book, i)
				if err != nil {
					results <- err
					return
				}
				rolling[i] = moves
			}
			if blocked != nil {
				if err := observeBlocked(&plan, blocked, slot); err != nil {
					results <- err
					return
				}
				if err := handoffPublished(&plan, published); err != nil {
					results <- err
					return
				}
			}
			if choices == nil {
				results <- play(&plan, slot, nil)
				return
			}
			r := newRoom(&plan, choices[slot])
			err := r.complete()
			r.retire()
			if err == nil {
				err = play(&plan, slot, &choices[(slot+1)%desks])
			}
			results <- err
		}()
	}
	var first error
	for range rooms {
		if err := <-results; err != nil && first == nil {
			first = err
		}
	}
	if first == nil {
		fmt.Printf("rooms=%d desks=%d placements=%d sends=%d receives=%d handoffs=%d refused_moves=%d live_moves=%d four_slot_stall=%d\n",
			rooms, rooms*desks, desks, rooms*desks*5, rooms*desks*5, rooms, rooms, rooms, desks*4)
		if choices != nil {
			fmt.Printf("rooms_started_at_minimum=%d initial_slots=12 sends=%d receives=%d rooms_resized_to_minimum=%d final_slots=8 ballots_in_flight_at_resize=%d\n",
				rooms, rooms*desks*5, rooms*desks*5, rooms, rooms*desks)
		}
		if blocked != nil {
			fmt.Printf("stopped_rooms=%d new_sends_after_extra_slot=%d published_rooms_handed_off=%d slots_per_room=40->8 ballots_transferred=%d\n", rooms, rooms, rooms, rooms*desks)
		}
		if guard != nil && guard.guard != nil {
			total := 0
			for _, n := range transfers {
				total += n
			}
			fmt.Printf("rooms_resized_from_reports=%d desks=%d slots_per_room=40->8 ballots_transferred=%d lanes_already_empty=%d\n",
				rooms, rooms*desks, total, rooms*desks-total)
		}
		if guard != nil && guard.monitor != nil {
			var total laneMoves
			var oneSlotNotices, allWidthNotices int
			for i, m := range rolling {
				total.unsent += m.unsent
				total.copied += m.copied
				total.consumed += m.consumed
				total.early += m.early
				total.concurrentSends += m.concurrentSends
				total.occupied += m.occupied
				total.reordered += m.reordered
				if i%2 == 0 {
					oneSlotNotices += m.notices
				} else {
					allWidthNotices += m.notices
				}
			}
			if total.early != rooms*(desks-1) || total.unsent+total.copied+total.consumed != rooms*desks ||
				total.unsent == 0 || total.copied == 0 || total.consumed == 0 ||
				total.concurrentSends != rooms || total.occupied != (rooms+1)/2 {
				return fmt.Errorf("incomplete coverage of live lane changes: %+v", total)
			}
			fmt.Printf("rooms_resized_by_lane=%d lanes=%d before_all_receivers_ready=%d future_votes=%d copied_votes=%d consumed_votes=%d\n",
				rooms, rooms*desks, total.early, total.unsent, total.copied, total.consumed)
			fmt.Printf("sends_during_transfer=%d transfers_holding_a_vote=%d\n", total.concurrentSends, total.occupied)
			if oneSlotNotices != (rooms+1)/2*desks || allWidthNotices != rooms/2*desks*4 || total.reordered != rooms/2*desks*3 {
				return fmt.Errorf("unexpected report counts: one width %d, all widths %d, reordered %d", oneSlotNotices, allWidthNotices, total.reordered)
			}
			fmt.Printf("one_slot_notices=%d all_width_notices=%d older_notices_delivered_after_fourth_read=%d\n", oneSlotNotices, allWidthNotices, total.reordered)
		}
	}
	return first
}

func main() {
	expect := flag.String("expect", "", "checked Koto FIFO link report")
	layout := flag.String("placements", "", "checked minimal FIFO allocations")
	blocked := flag.String("blocked-cut", "", "checked cut with four votes outstanding per desk")
	published := flag.String("published-cut", "", "checked cut with one deciding vote outstanding per desk")
	guard := flag.String("report-cut", "", "checked resize justified by desk progress reports")
	rooms := flag.Int("rooms", 32, "number of rooms to run concurrently")
	flag.Parse()
	if err := run(*expect, *layout, *blocked, *published, *guard, *rooms); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
