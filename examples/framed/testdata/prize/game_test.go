// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package framed

import "encoding/json"

// Only the test driver can install a different machine. The single owner
// calls Change between steps and drops the old machine on a successful move.
type Game struct {
	active interface {
		Step(*Room) (uint64, bool, error)
	}
	south, north []*uint32
}

func NewGame() (*Game, error) {
	g := &Game{active: new(North)}
	if err := json.Unmarshal(toSouth, &g.south); err != nil {
		return nil, err
	}
	if err := json.Unmarshal(toNorth, &g.north); err != nil {
		return nil, err
	}
	return g, nil
}

func (g *Game) Step(r *Room) (uint64, bool, error) {
	return g.active.Step(r)
}

func (g *Game) Position() uint32 {
	if m, ok := g.active.(*North); ok {
		return m.position
	}
	return g.active.(*South).position
}

func (g *Game) Change() bool {
	switch m := g.active.(type) {
	case *North:
		if dst := g.south[m.position]; dst != nil {
			g.active = &South{position: *dst}
			return true
		}
	case *South:
		if dst := g.north[m.position]; dst != nil {
			g.active = &North{position: *dst}
			return true
		}
	}
	return false
}
