// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"strings"
	"testing"
)

func TestConstructorSchemes(t *testing.T) {
	for input, want := range map[string]string{"()": "Unit", "inl ()": "∀ a0. (Unit + a0)", "(inl true, inr ())": "∀ a0 a1. ((Bool + a0) × (a1 + Unit))", "(false)": "Bool"} {
		scheme, _, err := InferConstructor(strings.NewReader(input))
		if err != nil || scheme != want {
			t.Errorf("%q: got %q, %v", input, scheme, err)
		}
	}
	for _, input := range []string{"", "inl", "((),)", "() true", "(true,false"} {
		if _, _, err := InferConstructor(strings.NewReader(input)); err == nil {
			t.Errorf("accepted %q", input)
		}
	}
}
