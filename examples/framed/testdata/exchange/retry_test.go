// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package server

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net"
	"os"
	"os/exec"
	"testing"
	"time"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/koto/custody"
	"code.hybscloud.com/urex"
)

// Run the same binary in three address spaces. The worker owns its call
// number. Only the owner can bind a connection to a grant or see a receipt.
func TestRetryParticipant(t *testing.T) {
	switch os.Getenv("KOTO_RETRY_ROLE") {
	case "first", "successor":
		fmt.Println(1)
		var answer Report
		err := json.NewDecoder(os.Stdin).Decode(&answer)
		if os.Getenv("KOTO_RETRY_ROLE") == "first" {
			if err != io.EOF {
				t.Fatalf("expected a lost reply, got %+v: %v", answer, err)
			}
			fmt.Fprintln(os.Stderr, "worker call=1 lost")
			return
		}
		if err != nil || answer.Number != 1 || answer.Blocked || answer.Failed {
			t.Fatalf("reply=%+v err=%v", answer, err)
		}
		fmt.Fprintln(os.Stderr, "worker recovered", answer)
	case "peer":
		conn, err := net.DialTimeout("tcp4", os.Getenv("KOTO_RETRY_PEER"), 3*time.Second)
		if err != nil {
			t.Fatal(err)
		}
		defer conn.Close()
		if err := conn.SetReadDeadline(time.Now().Add(15 * time.Second)); err != nil {
			t.Fatal(err)
		}
		want := bytes.Repeat([]byte{1}, width)
		if os.Getenv("KOTO_TRANSPORT") == "framed" {
			want = append([]byte{254, 32, 1}, want...)
		}
		got, err := io.ReadAll(io.LimitReader(conn, int64(len(want)+1)))
		if err != nil || !bytes.Equal(got, want) {
			t.Fatalf("peer got %d bytes, want one record: %v", len(got), err)
		}
		fmt.Fprintf(os.Stderr, "peer records=1 payload=%d wire=%d\n", width, len(got))
	}
}

type trial struct {
	reply    Report
	written  uint64
	released uint64
}

func recoverReply(t *testing.T, change func(*testing.T, Session, Worker) Worker) trial {
	t.Helper()
	ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
	defer cancel()
	child := func(role, peer string) *exec.Cmd {
		cmd := exec.CommandContext(ctx, os.Args[0], "-test.run=^TestRetryParticipant$")
		cmd.Env = append(os.Environ(), "KOTO_RETRY_ROLE="+role, "KOTO_RETRY_PEER="+peer)
		return cmd
	}
	var peer *exec.Cmd
	var peerLog bytes.Buffer
	s, w, err := OpenObserved(ctx, map[string]string{"player": "listen://127.0.0.1:0"}, func(addr string) error {
		peer = child("peer", addr)
		peer.Stdout, peer.Stderr = &peerLog, &peerLog
		return peer.Start()
	}, 64)
	if err != nil {
		t.Fatal(err)
	}
	defer func() {
		if err := s.Shutdown(); err != nil {
			t.Error(err)
		}
		used := s.h.policy.Stats().Used
		if used != (urex.Resources{}) {
			t.Errorf("owner did not drain: %+v", used)
		}
		t.Logf("owner drained=%+v", used)
		if err := peer.Wait(); err != nil {
			t.Error(err)
		}
		t.Log(peerLog.String())
	}()
	h := s.h
	base := h.policy.Stats()
	call := func(drop bool) Report {
		t.Helper()
		role := "successor"
		if drop {
			role = "first"
		}
		cmd := child(role, "")
		var log bytes.Buffer
		cmd.Stderr = &log
		in, err := cmd.StdinPipe()
		if err != nil {
			t.Fatal(err)
		}
		out, err := cmd.StdoutPipe()
		if err != nil {
			t.Fatal(err)
		}
		if err := cmd.Start(); err != nil {
			t.Fatal(err)
		}
		defer func() {
			in.Close()
			if err := cmd.Wait(); err != nil {
				t.Error(err)
			}
			t.Log(log.String())
		}()
		var n uint64
		if _, err := fmt.Fscan(out, &n); err != nil || n != 1 {
			t.Fatalf("worker call %d: %v", n, err)
		}
		report, ok := w.Drive(n)
		if !ok || report.Blocked || report.Failed {
			t.Fatalf("owner refused %+v", report)
		}
		if !drop {
			if err := json.NewEncoder(in).Encode(report); err != nil {
				t.Fatal(err)
			}
		}
		t.Logf("owner call=%d report=%+v drop=%t", n, report, drop)
		return report
	}
	first := call(true)
	q := custody.Request{Token: 1, Generation: 1}
	receipt := h.out.receipt
	if state, ok := receipt.Observe(); !ok || state.Released || !h.requests.Issued(q) || h.settle() != iox.ErrWouldBlock {
		t.Fatalf("expected live loan for %+v: %+v", q, state)
	}
	if change != nil {
		w = change(t, s, w)
	}
	if got := call(false); got != first || h.out.receipt != receipt || h.accepted != 1 || len(h.issued) != 1 {
		t.Fatalf("duplicate call changed the admission: %+v", got)
	}
	for ctx.Err() == nil {
		state, ok := receipt.Observe()
		if !ok {
			t.Fatal("receipt vanished")
		}
		if !state.Done || !state.Released {
			poll(t, s)
			continue
		}
		if err := h.settle(); err != nil {
			t.Fatal(err)
		}
		stats := h.policy.Stats()
		used := stats.Used
		if _, live := receipt.Observe(); live || state.Written != width || stats.ReleasedBlocks-base.ReleasedBlocks != blocks ||
			used.Receipts != 0 || stats.Outbound != 0 || used.Records != base.Used.Records || stats.Overflow || stats.Dropped != 0 {
			t.Fatalf("settlement: %+v %+v", state, stats)
		}
		t.Logf("owner request=%+v written=%d released=%d receipts=%d records=%d", q, state.Written, blocks, used.Receipts, used.Records)
		return trial{first, uint64(state.Written), stats.ReleasedBlocks - base.ReleasedBlocks}
	}
	t.Fatal(ctx.Err())
	return trial{}
}

func replaceWorker(t *testing.T, s Session, old Worker) Worker {
	t.Helper()
	if _, err := (Session{}).Replace(old); err == nil {
		t.Fatal("replacement without owner was accepted")
	}
	w, err := s.Replace(old)
	if err != nil {
		t.Fatal(err)
	}
	for _, n := range []uint64{1, 2} {
		if _, ok := old.Drive(n); ok {
			t.Fatalf("stale worker accepted at %d", n)
		}
	}
	t.Log("owner call=1 unreachable=refused replaced=true stale=refused")
	return w
}

func TestOwnerRetry(t *testing.T) {
	// Neither run dispatches a completion until the worker recovers the reply.
	base := recoverReply(t, nil)
	if moved := recoverReply(t, replaceWorker); moved != base {
		t.Fatalf("move changed %+v to %+v", base, moved)
	}
}
