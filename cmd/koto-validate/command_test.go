// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"slices"
	"testing"
	"time"
)

func TestValidationBudget(t *testing.T) {
	for _, test := range []struct{ args, want []string }{
		{[]string{"test", "-race", "./..."}, []string{"test", "-timeout", "12m0s", "-race", "./..."}},
		{[]string{"run", "./cmd/koto", "verify", "-host", "example"}, []string{"run", "./cmd/koto", "verify", "-timeout", "12m0s", "-host", "example"}},
		{[]string{"run", "-mod=vendor", ".", "-rooms", "32"}, []string{"run", "-mod=vendor", ".", "-rooms", "32"}},
		{[]string{"vet", "./..."}, []string{"vet", "./..."}},
	} {
		if got := budgetedArgs(test.args, 12*time.Minute); !slices.Equal(got, test.want) {
			t.Errorf("got %q; want %q", got, test.want)
		}
	}
}
