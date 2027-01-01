// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package player

import (
	"bufio"
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"net"
	"os"
	"os/exec"
	"testing"
	"time"

	"code.hybscloud.com/iox"
	"code.hybscloud.com/urex"
)

func TestHandoff(t *testing.T) {
	for _, name := range []string{"transfer", "stop", "lateStop"} {
		t.Run(name, func(t *testing.T) {
			stop := name != "transfer"
			ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
			defer cancel()
			var address string
			var listener *net.TCPListener
			var court *exec.Cmd
			var reader *bufio.Reader
			if stop {
				l, err := net.ListenTCP("tcp4", &net.TCPAddr{IP: net.IPv4(127, 0, 0, 1)})
				if err != nil {
					t.Fatal(err)
				}
				defer l.Close()
				listener = l
				address = l.Addr().String()
			} else {
				court = exec.CommandContext(ctx, "../court", "player", "listen://127.0.0.1:0")
				court.Stderr = os.Stderr
				out, err := court.StdoutPipe()
				if err != nil {
					t.Fatal(err)
				}
				if err := court.Start(); err != nil {
					t.Fatal(err)
				}
				defer func() {
					if court.ProcessState == nil {
						cancel()
						court.Wait()
					}
				}()
				reader = bufio.NewReader(out)
				if _, err := fmt.Fscanln(reader, &address); err != nil {
					t.Fatal(err)
				}
			}
			s, w, err := Open(ctx, map[string]string{"court": address}, nil)
			if err != nil {
				t.Fatal(err)
			}
			defer func() {
				if s.h.current != nil {
					s.Shutdown()
				}
			}()
			pump := func() {
				t.Helper()
				if err := ctx.Err(); err != nil {
					t.Fatal(err)
				}
				if err := s.Poll(); err != nil && err != iox.ErrWouldBlock {
					t.Fatal(err)
				}
			}
			var first urex.Receipt
			for n := uint64(1); ; n++ {
				pc := s.h.cursor.position
				word := s.h.frames[0].word
				report, ok := w.Drive(n)
				if !ok || report.Failed {
					t.Fatal(report, s.h.fault)
				}
				var verify func(*urex.Runtime)
				if n == 3 {
					verify = s.h.runtime.KotoHandoff()
				}
				old := w
				w, err = s.Replace(old)
				if err != nil {
					t.Fatal(err)
				}
				if _, ok := old.Drive(n); ok {
					t.Fatal("retired grant accepted")
				}
				if r, ok := w.Drive(n); !ok || r != report {
					t.Fatal("replacement repeated or lost a poll", r, report)
				}
				if pc == 1 && !report.Blocked {
					first = s.h.original[0].receipt
					urex.KotoStored(first, false, 0, s.h.frames[0].word)
				}
				if n == 3 {
					verify(s.h.runtime)
					// No pump since TrySend. The old role must still own the word.
					if !report.Blocked || pc != 2 || s.h.cursor.position != pc ||
						s.h.frames[0].word != 6 || s.h.frames[0].loan == nil {
						t.Fatal("delegated an outstanding loan", report)
					}
					if stop {
						if name == "lateStop" {
							readOutstanding(t, listener, s, first, pump)
						}
						break
					}
				}
				if pc == 2 && !report.Blocked {
					if _, ok := first.Observe(); ok || s.h.frames[0] != (buffer{}) {
						t.Fatal("sender kept custody")
					}
					urex.KotoStored(s.h.original[1].receipt, false, 1, word)
					if err := w.Retry(2, 1); err != urex.ErrInvalidParam {
						t.Fatal("a transfer cannot be retransmitted", err)
					}
				}
				if report.Done {
					if report.Value != 2 {
						t.Fatal(report)
					}
					break
				}
				if report.Blocked {
					pump()
				}
			}
			if !stop {
				for err = s.Settle(); err == iox.ErrWouldBlock; err = s.Settle() {
					pump()
				}
				if err != nil {
					t.Fatal(err)
				}
				var result int
				if _, err := fmt.Fscanln(reader, &result); err != nil || result != 2 {
					t.Fatal(result, err)
				}
				if err := court.Wait(); err != nil {
					t.Fatal(err)
				}
			}
			if err := s.Shutdown(); stop && !errors.Is(err, urex.ErrClosed) || !stop && err != nil {
				t.Fatal(err)
			}
			if _, ok := first.Observe(); ok || s.h.policy.Stats().Used.Receipts != 0 {
				t.Fatal("receipt survived drain")
			}
			t.Log(len(urex.KotoEvents), "provider events")
			proof := urex.KotoTrace(name)
			if err := os.WriteFile(name+".events", []byte(proof), 0600); err != nil {
				t.Fatal(err)
			}
		})
	}
}

// The peer observes the complete message before the owner dispatches
// the payload CQE. Shutdown must preserve both the stop and the byte count.
func readOutstanding(t *testing.T, l *net.TCPListener, s Session, receipt urex.Receipt, pump func()) {
	t.Helper()
	deadline := time.Now().Add(10 * time.Second)
	if err := l.SetDeadline(deadline); err != nil {
		t.Fatal(err)
	}
	conn, err := l.AcceptTCP()
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	if err := conn.SetReadDeadline(deadline); err != nil {
		t.Fatal(err)
	}
	want := []byte{0, 0, 0, 6}
	if _, framed := any(s.h.wire).(*urex.Framed); framed {
		want = append([]byte{4}, want...)
	}
	for !urex.KotoPayloadLoan(receipt) {
		pump()
	}
	if n, err := s.h.runtime.Ring().WaitExtended(nil); n != 0 || err != nil {
		t.Fatal("flush pending target", n, err)
	}
	got := make([]byte, len(want))
	if _, err := io.ReadFull(conn, got); err != nil || !bytes.Equal(got, want) {
		t.Fatal("peer read", got, err)
	}
	if r, ok := receipt.Observe(); !ok || r.Done || r.Released || r.Written != 0 {
		t.Fatal("owner advanced without a poll", r)
	}
	if err := receipt.Return(); err != iox.ErrWouldBlock {
		t.Fatal("early release", err)
	}
}
