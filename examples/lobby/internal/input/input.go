// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Package input reads the parts of Koto manifests and reports used by the lobby.
package input

import (
	jsonv1 "encoding/json"
	"encoding/json/v2"
	"fmt"
)

// Decode accepts reports with additional evidence, but each field in the
// projection must be unambiguous, even across alternate capitalizations.
func Decode(path string, data []byte, dst any) error {
	err := json.Unmarshal(data, dst, json.MatchCaseInsensitiveNames(true),
		jsonv1.MatchCaseSensitiveDelimiter(true))
	if err != nil {
		return fmt.Errorf("%s: %w", path, err)
	}
	return nil
}

// Value distinguishes an explicit negative vote from a missing payload.
type Value struct {
	Type string
	Bool *bool
}

func (v Value) AsBool() (bool, bool) {
	if v.Type != "Bool" || v.Bool == nil {
		return false, false
	}
	return *v.Bool, true
}
