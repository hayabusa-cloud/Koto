// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package penalty_test

import (
	"encoding/json"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/link"
)

func agreed(report link.Report, goal lang.Value) bool {
	if len(report.Participants) != 3 {
		return false
	}
	for _, role := range report.Participants {
		if role.Value != goal {
			return false
		}
	}
	return true
}

func TestPenaltyKick(t *testing.T) {
	for _, round := range []struct {
		shot, dive string
		goal       bool
	}{
		{"left", "left", false},
		{"left", "right", true},
		{"right", "left", true},
		{"right", "right", false},
	} {
		t.Run(round.shot+"-"+round.dive, func(t *testing.T) {
			m, err := link.Read("round.json")
			if err != nil {
				t.Fatal(err)
			}
			for i, role := range m.Roles {
				source := role.Source
				switch {
				case role.Name == "striker" && round.shot == "right":
					source = "right.koto"
				case role.Name == "keeper" && round.dive == "left":
					source = "left.koto"
				}
				m.Roles[i].Source, err = filepath.Abs(source)
				if err != nil {
					t.Fatal(err)
				}
			}
			data, err := json.Marshal(m)
			if err != nil {
				t.Fatal(err)
			}
			path := filepath.Join(t.TempDir(), "round.json")
			if err := os.WriteFile(path, data, 0600); err != nil {
				t.Fatal(err)
			}
			report, _, err := link.Prepare(path)
			if err != nil {
				t.Fatal(err)
			}
			goal := lang.Value{Type: lang.Bool, Bool: round.goal}
			want := []link.Message{
				{Sender: "striker", Recipient: "referee", Value: lang.Value{Type: lang.Bool, Bool: round.shot == "left"}},
				{Sender: "keeper", Recipient: "referee", Value: lang.Value{Type: lang.Bool, Bool: round.dive == "left"}},
				{Sender: "referee", Recipient: "striker", Value: goal},
				{Sender: "referee", Recipient: "keeper", Value: goal},
			}
			if !slices.Equal(report.Messages, want) || !agreed(report, goal) {
				t.Fatalf("unexpected round: %+v", report)
			}
			for _, role := range report.Participants {
				wantInferred := []int{1, 2}
				if role.Name == "referee" {
					wantInferred = []int{2, 4}
				}
				if !slices.Equal(role.InferredActions, wantInferred) {
					t.Errorf("%s inferred actions %v, want %v", role.Name, role.InferredActions, wantInferred)
				}
			}
		})
	}
}

func TestDisagreeingReferee(t *testing.T) {
	dir := t.TempDir()
	for _, file := range []string{"round.json", "left.koto", "right.koto", "referee.koto"} {
		src, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		if file == "referee.koto" {
			src = []byte(strings.Replace(string(src), "send goal;\nsend goal;", "send goal;\nsend !goal;", 1))
		}
		if err := os.WriteFile(filepath.Join(dir, file), src, 0600); err != nil {
			t.Fatal(err)
		}
	}
	report, _, err := link.Prepare(filepath.Join(dir, "round.json"))
	if err != nil {
		t.Fatalf("both replies should type-check and link: %v", err)
	}
	if len(report.Messages) != 4 || report.Messages[2].Value == report.Messages[3].Value {
		t.Fatalf("expected conflicting replies: %+v", report.Messages)
	}
	if agreed(report, lang.Value{Type: lang.Bool, Bool: true}) {
		t.Fatal("the striker scored but the keeper saw a save")
	}
}
