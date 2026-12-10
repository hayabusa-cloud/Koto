// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package penalty_test

import (
	"encoding/json"
	"os"
	"path/filepath"
	"slices"
	"testing"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/link"
)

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
			if !slices.Equal(report.Messages, want) || len(report.Participants) != 3 {
				t.Fatalf("unexpected round: %+v", report)
			}
			for _, role := range report.Participants {
				if role.Value != goal {
					t.Errorf("%s returned %+v, want %+v", role.Name, role.Value, goal)
				}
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
