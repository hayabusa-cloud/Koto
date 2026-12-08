// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"fmt"

	"code.hybscloud.com/koto/examples/lobby/wire"
)

type roleCalls struct {
	Role         string `json:"role"`
	SourceSHA256 string `json:"source_sha256"`
	Result       bool   `json:"result"`
	wire.CallLog
}

type callHistory struct {
	Format string        `json:"format"`
	Rooms  [][]roleCalls `json:"rooms"`
}

func newHistory(n network, rooms int) (*callHistory, error) {
	if rooms <= 0 {
		return nil, fmt.Errorf("rooms must be positive")
	}
	installed, err := installedSources()
	if err != nil {
		return nil, err
	}
	digests := make(map[string]string, len(installed))
	for digest, source := range installed {
		digests[source] = digest
	}
	h := &callHistory{Format: "koto/calls/1", Rooms: make([][]roleCalls, rooms)}
	for i := range h.Rooms {
		h.Rooms[i] = make([]roleCalls, len(n.Roles))
		for j, role := range n.Roles {
			digest, ok := digests[role.Source]
			if !ok {
				return nil, fmt.Errorf("no installed machine for %q", role.Source)
			}
			h.Rooms[i][j] = roleCalls{Role: role.Name, SourceSHA256: digest}
		}
	}
	return h, nil
}
