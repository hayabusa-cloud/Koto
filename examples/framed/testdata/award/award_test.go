// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package framed_test

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"os/exec"
	"reflect"
	"slices"
	"testing"
	"unsafe"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/koto/examples/framed"
)

type event map[string]any

type history struct {
	Name     string  `json:"name"`
	Source   string  `json:"source_sha256"`
	Requests []event `json:"requests,omitempty"`
	Events   []event `json:"events"`
}

type transcript struct {
	Format    string    `json:"format"`
	Manifest  string    `json:"manifest_sha256"`
	Roles     []history `json:"roles"`
	Transport [][]any   `json:"transport"`
}

func hashFile(t *testing.T, path string) string {
	t.Helper()
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	return fmt.Sprintf("%x", sha256.Sum256(b))
}

func (h *transcript) record(fields ...any) {
	h.Transport = append(h.Transport, fields)
}

func (h *transcript) poll(id, worker int, op, peer string, progress uint64, value *uint32, slot bool) {
	e := event{"kind": "poll", "op": op, "worker": worker, "control": "ok", "progress": progress}
	if peer != "" {
		e["peer"] = peer
	}
	if value != nil {
		e["value"] = *value
	}
	if slot {
		e["ticket"] = 1
	}
	h.Roles[id].Events = append(h.Roles[id].Events, e)
	h.record("call", id)
}

type tableMachine interface {
	Step(*framed.Round) (uint64, uint32, bool, error)
}

// Use the identical calls and two input registers as the generated table.
type directAward struct {
	pc   uint32
	bids [2]uint32
}

func (m *directAward) Step(h *framed.Round) (n uint64, rank uint32, done bool, err error) {
	winner := m.bids[0]
	if winner == 0 {
		winner = m.bids[1]
	}
	switch m.pc {
	case 0, 1:
		m.bids[m.pc], n, err = h.Read()
	case 2:
		n, err = h.Acquire()
	case 3:
		n, err = h.First(winner)
	case 4:
		n, err = h.Second(winner)
	case 5:
		n, err = h.End()
	case 6:
		n, err = h.Release()
	default:
		panic("retired table")
	}
	if err == nil {
		m.pc++
		if m.pc == 7 {
			return n, winner, true, nil
		}
	}
	return n, 0, false, err
}

func browsers(t *testing.T, arrangement string) (*bufio.Reader, io.WriteCloser) {
	t.Helper()
	cmd := exec.Command("node", "clients.mjs", arrangement)
	cmd.Stderr = os.Stderr
	from, err := cmd.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	to, err := cmd.StdinPipe()
	if err != nil {
		t.Fatal(err)
	}
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		_ = to.Close()
		if err := cmd.Wait(); err != nil {
			t.Error(err)
		}
	})
	return bufio.NewReader(from), to
}

// The original owner retains the runtime and receipt. Only the new
// worker may request a poll from this point on. Serialize every grant.
func successor(t *testing.T, m tableMachine) func(*framed.Round) (uint64, uint32, bool, error) {
	type reply struct {
		n    uint64
		v    uint32
		done bool
		err  error
	}
	offers := make(chan *framed.Round)
	results := make(chan reply)
	go func() {
		for host := range offers {
			n, v, done, err := m.Step(host)
			results <- reply{n, v, done, err}
		}
		close(results)
	}()
	t.Cleanup(func() { close(offers); <-results })
	return func(host *framed.Round) (uint64, uint32, bool, error) {
		offers <- host
		r := <-results
		return r.n, r.v, r.done, r.err
	}
}

// Derive the transfer from the live prefix while the original receipt
// is still held. Leave every arrival and settlement to the actual hosts.
func (h *transcript) continuation(t *testing.T, arrangement string) [][]json.RawMessage {
	t.Helper()
	path := t.TempDir() + "/cut.json"
	buf, err := json.Marshal(h)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, buf, 0600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.CommandContext(t.Context(), "koto", "link", "-protocol", "-timeout", "15m",
		"-max-noncommitting", "1", "-calls", path, arrangement+".json")
	cmd.Stderr = os.Stderr
	data, err := cmd.Output()
	if err != nil {
		t.Fatal(err)
	}
	var result struct {
		Execution struct {
			Transport struct {
				Continuation struct {
					Events    [][]json.RawMessage
					Peak      int `json:"minimum_peak_loans"`
					Positions []int
				}
			}
		}
	}
	if err := json.Unmarshal(data, &result); err != nil {
		t.Fatal(err)
	}
	plan := result.Execution.Transport.Continuation
	// The table can close but cannot yet release its original frame.
	if plan.Peak != 2 || !slices.Equal(plan.Positions, []int{6, 3, 3}) {
		t.Fatalf("unexpected continuation %+v", plan)
	}
	t.Logf("loan still held, minimum peak %d, next positions %v", plan.Peak, plan.Positions)
	return plan.Events
}

type providers struct {
	bid     func(*testing.T, byte) byte
	replies func(*testing.T) (func([]byte) error, func(*testing.T, byte) byte)
}

func (p providers) contest(t *testing.T, m tableMachine, arrangement string) transcript {
	t.Helper()
	north, south := hashFile(t, "player.koto"), hashFile(t, "guest.koto")
	want := uint32(1)
	if arrangement == "reverse" {
		north, south = south, north
		want = 2
	}
	log := transcript{Format: "koto/port-calls/1", Manifest: hashFile(t, arrangement+".json"), Roles: []history{
		{Name: "table", Source: hashFile(t, "table.koto"), Requests: []event{{"token": 1, "generation": 1, "loans": []string{"first"}}}},
		{Name: "north", Source: north}, {Name: "south", Source: south},
	}}
	rt, policy, host, peer := connectSender(t)
	from, to := browsers(t, arrangement)
	table := &framed.Round{FirstFrame: framed.Payload{Host: host}}
	events := &log.Roles[0].Events
	worker := 0
	dispatch := m.Step
	step := func(done bool, wantErr error) uint64 {
		t.Helper()
		n, v, returned, err := dispatch(table)
		if err != wantErr || done != returned || done && v != want {
			t.Fatal("table poll", n, v, returned, err)
		}
		return n
	}
	for i := range 2 {
		var bid uint32
		if _, err := fmt.Fscanln(from, &bid); err != nil || bid != []uint32{want, 3 - want}[i] {
			t.Fatal("player bid", bid, err)
		}
		log.poll(i+1, 0, "send", "table", 1, &bid, false)
		table.Bids[i] = uint32(p.bid(t, byte(bid)))
		log.record("settle", i)
		log.record("arrive", i, i, table.Bids[i])
		log.poll(0, worker, "recv", log.Roles[i+1].Name, step(false, nil), &table.Bids[i], false)
	}
	log.record("switch")
	log.poll(0, worker, "acquire", "", step(false, nil), nil, true)
	before := policy.Stats().TargetsSettled
	n := step(false, nil)
	*events = append(*events, event{"kind": "admit", "token": 1, "generation": 1})
	log.poll(0, worker, "send", "north", n, &table.Winner, true)
	receipt := host.Receipt()
	wait(t, rt, "first block", func() bool { return policy.Stats().TargetsSettled >= before+2 })
	if n, err := rt.Ring().WaitExtended(nil); n != 0 || err != nil {
		t.Fatal("publish final target", n, err)
	}
	readFrame(t, peer, byte(table.Winner))
	// The relay reads the whole frame and drops it before the client sees it.
	log.record("drop", 2)
	if res, ok := receipt.Observe(); !ok || res.Released {
		t.Fatal("lost outstanding copy", res)
	}
	*events = append(*events, event{"kind": "move", "worker": worker, "owner": 0})
	schedule := log.continuation(t, arrangement)
	dispatch = successor(t, m)
	worker++
	var read func(*testing.T, byte) byte
	var replies [3]uint32
	var received [3]bool
	var sent bool
	// Each successful datagram admission copies its source. Retain a
	// single slot until its delivery and the return of that source.
	copyID := 2
	var edge int
	for _, action := range schedule {
		var op string
		if err := json.Unmarshal(action[0], &op); err != nil {
			t.Fatal(err)
		}
		switch op {
		case "switch":
			table.Post, read = p.replies(t)
			log.record("switch", 1)
		case "retry":
			if err := table.Post([]byte{2, byte(table.Winner)}); err != nil {
				t.Fatal(err)
			}
			edge = 2
			copyID++
			log.record("retry", 2)
		case "arrive":
			rank := uint32(read(t, byte(edge)))
			replies[edge-1] = rank
			log.record("arrive", copyID, edge, rank)
		case "settle":
			// This is the copied datagram source, never the TCP receipt.
			log.record("settle", copyID)
		case "call":
			var id int
			if err := json.Unmarshal(action[1], &id); err != nil {
				t.Fatal(err)
			}
			switch {
			case id == 0 && !sent:
				n = step(false, nil)
				sent = true
				edge = 3
				copyID++
				log.poll(0, worker, "send", "south", n, &table.Other, false)
			case id == 0:
				log.poll(0, worker, "close", "", step(false, nil), nil, false)
			default:
				if _, err := fmt.Fprintln(to, id, replies[id]); err != nil {
					t.Fatal(err)
				}
				var reply uint32
				if _, err := fmt.Fscanln(from, &reply); err != nil {
					t.Fatal(err)
				}
				if !received[id] {
					if reply != 3 {
						t.Fatal("expected client close", reply)
					}
					received[id] = true
					log.poll(id, 0, "recv", "table", 1, &replies[id], false)
				} else {
					if reply != want {
						t.Fatal("player result", reply)
					}
					log.poll(id, 0, "close", "", 0, nil, false)
				}
			}
		default:
			t.Fatalf("unexpected action %s", action)
		}
		proposed, err := json.Marshal(action)
		if err != nil {
			t.Fatal(err)
		}
		actual, err := json.Marshal(log.Transport[len(log.Transport)-1])
		if err != nil || !bytes.Equal(actual, proposed) {
			t.Fatalf("observed %s, proposed %s: %v", actual, proposed, err)
		}
	}
	n = step(false, iox.ErrWouldBlock)
	*events = append(*events, event{"kind": "poll", "op": "release", "worker": worker, "control": "wouldBlock", "progress": n})
	waitForSettlement(t, rt, receipt, payloadSize, nil)
	*events = append(*events, event{"kind": "cqe", "token": 1, "generation": 1, "more": false})
	log.record("settle", 2)
	log.poll(0, worker, "release", "", step(true, nil), nil, true)
	checkClosed(t, receipt)
	return log
}

func TestAward(t *testing.T) {
	p := providers{transferBid, func(t *testing.T) (func([]byte) error, func(*testing.T, byte) byte) {
		q := openReplies(t)
		return q.sender.QueueDatagram, q.receive
	}}
	p.compare(t, "calls")
}

func (p providers) compare(t *testing.T, label string) {
	for _, arrangement := range []string{"round", "reverse"} {
		t.Run(arrangement, func(t *testing.T) {
			var generated framed.Award
			var direct directAward
			if unsafe.Sizeof(generated) != unsafe.Sizeof(direct) {
				t.Fatal("different state sizes")
			}
			h := p.contest(t, &generated, arrangement)
			if want := p.contest(t, &direct, arrangement); !reflect.DeepEqual(h, want) {
				t.Fatal("different calls or delivery histories")
			}
			raw, err := json.Marshal(h)
			if err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(label+"-"+arrangement+".json", raw, 0600); err != nil {
				t.Fatal(err)
			}
			t.Logf("both players saw the assigned winner, %d bytes per table, identical calls and delivery histories", unsafe.Sizeof(generated))
		})
	}
}
