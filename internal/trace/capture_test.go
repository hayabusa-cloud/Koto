// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace_test

import (
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/trace"
)

func TestCapturedCompletion(t *testing.T) {
	requests := `[{"token":7,"generation":1,"loans":[]},{"token":7,"generation":2,"loans":["payload"]}]`
	batches := `[{"after":1,"notices":[{"token":7,"more":true},{"token":7,"more":false}]}]`
	fresh := `{"kind":"admit","token":7,"generation":2}`
	more := `{"kind":"cqe","capture":0}`
	end := `{"kind":"cqe","capture":1}`
	input := func(raw string, events ...string) []byte {
		return []byte(`{"requests":` + requests + `,"captures":` + raw + `,"events":[` + strings.Join(events, ",") + "]}")
	}
	for _, source := range []string{releaseSource, "resource buffer payload; session ?Bool.end; release payload; recv Bool as v; close; return v;"} {
		p := endpoint(t, source)
		prefix, err := trace.Check(p, input(batches, admit, fresh, more), trace.Options{})
		if err != nil {
			t.Fatal(err)
		}
		if prefix.Captures.Fetched != 2 || len(prefix.Captures.Pending) != 1 ||
			prefix.Captures.Pending[0] != (trace.Receipt{Index: 1, Token: 7, Generation: 1}) ||
			!strings.Contains(prefix.Certificate, "CompletionBatch.Capture.evidence physical") ||
			prefix.Captures.NextRelease.Resource != "payload" || prefix.Captures.NextRelease.Terminals != nil {
			t.Fatalf("unexpected cut: %+v", prefix.Captures)
		}
		if _, err := trace.Check(p, input(batches, admit, fresh, more, end, ok), trace.Options{}); err == nil || !strings.Contains(err.Error(), "generation=2") {
			t.Fatalf("successor loan at release: %v", err)
		}
	}
	p := endpoint(t, releaseSource)
	readyBatches := strings.TrimSuffix(batches, "]") + `,{"after":2,"notices":[{"token":7,"more":false}]}]`
	prefix, err := trace.Check(p, input(readyBatches, admit, fresh), trace.Options{})
	if err != nil || len(prefix.Captures.NextRelease.Terminals) != 1 || prefix.Captures.NextRelease.Terminals[0] != 2 {
		t.Fatalf("captured terminal for payload: %+v, %v", prefix.Captures, err)
	}
	clear, err := trace.Check(p, input(readyBatches, admit, fresh, `{"kind":"cqe","capture":2}`), trace.Options{})
	if err != nil || clear.Captures.NextRelease.Terminals == nil || len(clear.Captures.NextRelease.Terminals) != 0 {
		t.Fatalf("discharged successor loan: %+v, %v", clear.Captures, err)
	}
	for _, test := range []struct {
		batches string
		events  []string
		want    string
	}{
		{batches, []string{admit, more, more}, "unavailable"},
		{batches, []string{admit, fresh, end}, "unread intermediate"},
		{batches, []string{end}, "unavailable"},
		{batches, []string{admit, terminal}, "sole request field"},
		{batches, []string{admit, `{"kind":"cqe","capture":0,"generation":2}`}, "sole request field"},
		{`[{"after":1,"notices":[{"token":7,"more":true}]}]`, []string{admit, fresh}, "still belongs"},
		{`[{"after":1,"notices":[{"token":7,"more":false},{"token":7,"more":true}]}]`, []string{admit}, "no active request"},
		{`[{"after":2,"notices":[]},{"after":1,"notices":[]}]`, []string{admit, more}, "unavailable"},
		{`[{"after":1,"notices":[]},{"after":0,"notices":[]}]`, []string{admit}, "ordered event count"},
		{`[{"after":5,"notices":[]}]`, []string{admit}, "ordered event count"},
	} {
		if _, err := trace.Check(p, input(test.batches, test.events...), trace.Options{}); err == nil || !strings.Contains(err.Error(), test.want) {
			t.Fatalf("%s %v: %v", test.batches, test.events, err)
		}
	}
}
