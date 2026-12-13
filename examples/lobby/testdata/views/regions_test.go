// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

//go:build koto_sess

package main

import (
	"context"
	"fmt"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"code.hybscloud.com/koto/examples/lobby/five"
	"code.hybscloud.com/koto/examples/lobby/four"
	"code.hybscloud.com/koto/examples/lobby/referee"
	"code.hybscloud.com/koto/examples/lobby/short"
	"code.hybscloud.com/koto/examples/lobby/six"
	"code.hybscloud.com/koto/examples/lobby/wire"
)

type reportTables struct {
	Left, Right [4]byte
	Answers     [2][3][3]bool
}

func regionalNetwork(t *testing.T) network {
	return linkedBallot(t, "installed.json", "regions-link.json", 4)
}

func linkedBallot(t *testing.T, manifest, link string, tables int) network {
	t.Helper()
	var pred prediction
	if err := readJSON(link, &pred); err != nil {
		t.Fatal(err)
	}
	want, err := pred.endpoints()
	if err != nil {
		t.Fatal(err)
	}
	n, err := readNetwork(manifest, want)
	if err != nil {
		t.Fatal(err)
	}
	// The all-ready room supplies the wiring. Each run chooses the players'
	// programs independently and checks their actual messages and returns.
	inferred := 0
	for _, p := range pred.Participants {
		inferred += len(p.InferredActions)
	}
	if len(n.Roles) != 3*tables+1 || inferred != 6*tables || len(pred.Messages) != 6*tables {
		t.Fatalf("%s: expected %d tables with two players and six inferred peers each", manifest, tables)
	}
	return n
}

func tableFull(mask, i int) bool { return mask>>(2*i)&3 == 3 }

// One row for each pair of player programs at a table. A bit in
// the policy index admits that pair at the fourth table.
type producerTables struct {
	Votes       [4][4]bool
	SkipReports [16]bool
}

func TestRegionalReports(t *testing.T) {
	n := regionalNetwork(t)
	var code reportTables
	if err := readJSON("reports.json", &code); err != nil {
		t.Fatal(err)
	}
	var producers producerTables
	if err := readJSON("producers.json", &producers); err != nil {
		t.Fatal(err)
	}
	var installed [2]int
	for mask := range 256 {
		// Compare the candidate's decision with the original unanimous vote.
		west := tableFull(mask, 0) || tableFull(mask, 1)
		east := tableFull(mask, 2) || tableFull(mask, 3)
		for mode := range 2 {
			opened := mode == 1 && west && east
			if regionalRoom(t, n, mask, mode, opened == (mask == 255), func(ctx context.Context, room map[string]participant) bool {
				for i, row := range producers.Votes {
					pair := mask >> (2 * i) & 3
					got := tableReady(t, room[fmt.Sprintf("table%d", i+1)])
					if got != row[pair] {
						t.Fatalf("table %d players %02b voted %t, proof predicted %t", i+1, pair, got, row[pair])
					}
				}
				left := publish(t, ctx, code.Left, room["table1"], room["table2"])
				right := publish(t, ctx, code.Right, room["table3"], room["table4"])
				return code.Answers[mode][left][right]
			}) {
				installed[mode]++
			}
		}
	}
	// Seven of the sixteen player patterns in each region fill a table.
	// Opening changes the result in 7*7 - 1 cases. Delaying changes one.
	if installed != [2]int{255, 208} {
		t.Fatalf("unexpected installation totals %v", installed)
	}
	t.Logf("512 rooms, %d delays, %d openings, 49 refusals, 1024 reports, 12288 game messages, 6656 returns",
		installed[0], installed[1])
}

func TestSilentInstall(t *testing.T) {
	n := regionalNetwork(t)
	var code producerTables
	if err := readJSON("producers.json", &code); err != nil {
		t.Fatal(err)
	}
	// Admission precedes play. For example 0110 admits either single
	// player at table four, but never the two together.
	rooms := 0
	for policy, skip := range code.SkipReports {
		var delay, start bool
		for mask := range 256 {
			pair := mask >> 6
			if policy&(1<<pair) == 0 {
				continue
			}
			delay = delay || mask != 255
			start = start || mask == 255
			if skip {
				// The installer consults only the public policy. The game
				// sessions still deliver every vote and the original result.
				regionalRoom(t, n, mask, 0, mask != 255, func(context.Context, map[string]participant) bool {
					return skip
				})
				rooms++
			}
		}
		if skip != (delay && !start) || policy != 0 && !delay {
			t.Fatalf("policy %04b: skip=%t, delay possible=%t, start possible=%t", policy, skip, delay, start)
		}
	}
	if rooms != 768 {
		t.Fatalf("played %d rooms with no reports", rooms)
	}
	t.Log("16 admission policies, 7 allow silent postponement, 768 rooms, 0 reports, 18432 game messages")
}

func tableReady(t *testing.T, p participant) bool {
	t.Helper()
	if p.port.Committed() != 3 || len(p.port.Frames) != 3 {
		t.Fatalf("%s has no committed vote", p.name)
	}
	vote := p.port.Frames[2]
	if !vote.Sent || vote.Peer != "referee" {
		t.Fatalf("%s published the wrong vote: %v", p.name, vote)
	}
	return vote.Value
}

// This is the only information sent to the installer by one region.
// Its two table hosts have committed their votes on separate referee FIFOs.
func publish(t *testing.T, ctx context.Context, labels [4]byte, a, b participant) byte {
	t.Helper()
	var index byte
	for _, p := range [2]participant{a, b} {
		index <<= 1
		if tableReady(t, p) {
			index++
		}
	}
	return reportByte(t, ctx, labels[index])
}

func reportByte(t *testing.T, ctx context.Context, value byte) byte {
	t.Helper()
	tx, rx, err := sessionPair(ctx)
	if err != nil {
		t.Fatal(err)
	}
	defer tx.Close()
	defer rx.Close()
	if n, err := tx.Write([]byte{value}); n != 1 || err != nil {
		t.Fatalf("sent %d report bytes: %v", n, err)
	}
	var report [1]byte
	if n, err := rx.Read(report[:]); n != 1 || err != nil {
		t.Fatalf("received %d report bytes: %v", n, err)
	}
	return report[0]
}

// Run the linked machines up to the referee's first receive. Every table
// has committed its vote on its own FIFO before the caller takes control.
func playBallot(t *testing.T, n network, mask int,
	atVotes func(context.Context, map[string]participant)) map[string]result {
	t.Helper()
	return playRoster(t, n, mask, mask == 255, atVotes)
}

func playRoster(t *testing.T, n network, mask int, want bool,
	atVotes func(context.Context, map[string]participant)) map[string]result {
	t.Helper()
	return playRouted(t, n, mask, want, func(ctx context.Context, room map[string]participant, _ []wire.StreamPeer) {
		atVotes(ctx, room)
	})
}

// The owner may change the referee's future peers only between polls.
// The port and all streams remain in the same room.
func playRouted(t *testing.T, n network, mask int, want bool,
	atVotes func(context.Context, map[string]participant, []wire.StreamPeer)) map[string]result {
	t.Helper()
	var route []wire.StreamPeer
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	pipes := make(roomStreams)
	var owners sync.WaitGroup
	defer func() { cancel(); pipes.close(); owners.Wait() }()
	room := make(map[string]participant, len(n.Roles))
	firstPlayer := 1 + (len(n.Roles)-1)/3
	for i, r := range n.Roles {
		source := r.Source
		if i >= firstPlayer {
			// A missing table leaves a gap in the original player numbers.
			seat, err := strconv.Atoi(strings.TrimPrefix(r.Name, "player"))
			if err != nil || seat < 1 {
				t.Fatalf("unexpected player %q", r.Name)
			}
			if mask&(1<<(seat-1)) == 0 {
				source = "away/role.koto"
			}
		}
		var m program
		switch source {
		case "short/role.koto":
			m = new(short.Role)
		case "four/role.koto":
			m = new(four.Role)
		case "five/role.koto":
			m = new(five.Role)
		case "six/role.koto":
			m = new(six.Role)
		default:
			var err error
			m, err = machine(source)
			if err != nil {
				t.Fatal(err)
			}
		}
		peers, err := pipes.route(ctx, r, "sess", false)
		if err != nil {
			t.Fatal(err)
		}
		if r.Name == "referee" {
			route = peers
		}
		room[r.Name] = participant{r.Name, m, wire.NewStreams(peers)}
	}
	advance := func(p participant, count int) {
		for range count {
			if _, done, err := settledStep(p); err != nil || done {
				t.Fatalf("%s finished early: %v", p.name, err)
			}
		}
	}
	for _, r := range n.Roles[firstPlayer:] {
		advance(room[r.Name], 1)
	}
	for _, r := range n.Roles[1:firstPlayer] {
		advance(room[r.Name], 3)
	}
	atVotes(ctx, room, route)
	done := make(chan result, len(room))
	for _, p := range room {
		owners.Go(func() { play(p, false, false, done) })
	}
	results := make(map[string]result, len(room))
	for range room {
		r := <-done
		if r.err != nil || r.value != want {
			t.Fatalf("%08b: %s returned %t (%v)", mask, r.name, r.value, r.err)
		}
		results[r.name] = r
	}
	return results
}

// Each caller computes wantInstall from the information its policy may use.
// The installer receives only the held room. All peers must still observe
// the original referee's decision for the actual player mask.
func regionalRoom(t *testing.T, n network, mask, mode int, wantInstall bool,
	decide func(context.Context, map[string]participant) bool) bool {
	t.Helper()
	var install bool
	results := playBallot(t, n, mask, func(ctx context.Context, room map[string]participant) {
		install = decide(ctx, room)
		if install {
			p := room["referee"]
			if mode == 0 {
				p.machine = new(four.Role)
			} else {
				p.machine = new(referee.Open)
			}
			room[p.name] = p
		}
	})
	if install != wantInstall {
		t.Fatalf("%08b request %d: got install=%t, want %t", mask, mode, install, wantInstall)
	}
	start := mask == 255
	frames := make(map[string][]wire.Frame)
	message := func(from, to string, v bool) {
		frames[from] = append(frames[from], wire.Frame{Peer: to, Sent: true, Value: v})
		frames[to] = append(frames[to], wire.Frame{Peer: from, Value: v})
	}
	for i := range 4 {
		table := fmt.Sprintf("table%d", i+1)
		for j := 2 * i; j < 2*i+2; j++ {
			message(fmt.Sprintf("player%d", j+1), table, mask&(1<<j) != 0)
		}
		message(table, "referee", tableFull(mask, i))
	}
	for i := range 4 {
		table := fmt.Sprintf("table%d", i+1)
		message("referee", table, start)
		for j := 2 * i; j < 2*i+2; j++ {
			message(table, fmt.Sprintf("player%d", j+1), start)
		}
	}
	for _, r := range results {
		if !slices.Equal(r.frames, frames[r.name]) {
			t.Fatalf("%08b request %d: %s got %v, want %v", mask, mode, r.name, r.frames, frames[r.name])
		}
	}
	return install
}

// A set bit denotes a table missing at least one player. The fourth
// table stays with the original roster in every plan.
type reservations struct {
	Records [16]byte
	Plans   [3][15][3]bool
}

func (c *reservations) save(players int) byte {
	var absent int
	for i := range 4 {
		if players>>(2*i)&3 != 3 {
			absent |= 8 >> i
		}
	}
	return c.Records[absent]
}

func (c *reservations) delay(pin int, x, y, z byte) bool {
	p := &c.Plans[pin]
	return p[x][0] || p[y][1] || p[z][2]
}

func TestRosterExchange(t *testing.T) {
	n := regionalNetwork(t)
	var c reservations
	if err := readJSON("plans.json", &c); err != nil {
		t.Fatal(err)
	}

	// Compare the exported planner with raw table selection on every triple.
	for x, a := range c.Records {
		if int(a) != min(x, 14) {
			t.Fatalf("absent %04b: unexpected record %d", x, a)
		}
		for y, b := range c.Records {
			for z, d := range c.Records {
				for pin := range 3 {
					want := x&(1|8>>pin) | y&(8>>((pin+1)%3)) | z&(8>>((pin+2)%3))
					if c.delay(pin, a, b, d) != (want != 0) {
						t.Fatalf("pin %d, rosters %04b %04b %04b: expected absence mask %04b", pin, x, y, z, want)
					}
				}
			}
		}
	}

	// Save all three rosters before choosing which table to pin. Changing
	// one player per donor table permutes all 256 masks for each choice.
	var delayed [3]int
	for x := range 256 {
		y, z := x^0x55, x^0xaa
		ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
		a := reportByte(t, ctx, c.save(x))
		b := reportByte(t, ctx, c.save(y))
		d := reportByte(t, ctx, c.save(z))
		cancel()
		for pin := range 3 {
			left := 3 << (2 * ((pin + 1) % 3))
			right := 3 << (2 * ((pin + 2) % 3))
			mask := x&^(left|right) | y&left | z&right
			// Form a fresh room. Only the referee changes at the live hold.
			if regionalRoom(t, n, mask, 0, mask != 255, func(context.Context, map[string]participant) bool {
				return c.delay(pin, a, b, d)
			}) {
				delayed[pin]++
			}
		}
	}
	if delayed != [3]int{255, 255, 255} {
		t.Fatalf("unexpected delays by pin %v", delayed)
	}
	t.Log("12288 plans, 768 rooms, 765 delays, 3 refusals, 768 records, 18432 game messages, 9984 returns")
}
