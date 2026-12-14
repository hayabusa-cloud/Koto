// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package framed

import "code.hybscloud.com/urex"

// The original owner holds a draft, a sealed record, then a receipt.
// A refused publication leaves the same record ready for retry.
type Payload struct {
	*Host
	draft  urex.Draft
	record urex.Record
	sealed bool
}

func (p *Payload) CloseOutput() (uint64, error)    { return p.Host.CloseOutput() }
func (p *Payload) ReleasePayload() (uint64, error) { return p.Host.ReleasePayload() }

func (p *Payload) Acquire() (uint64, error) {
	draft, err := p.Frames.Borrow(p.Endpoint, payloadSize)
	if err == nil {
		p.draft = draft
	}
	return 0, err
}

func (p *Payload) Publish(rank uint32) (uint64, error) {
	if !p.sealed {
		for i := range 2 {
			b := p.draft.Bytes(i)
			for j := range b {
				b[j] = byte(rank)
			}
		}
		record, err := p.draft.Commit(payloadSize)
		if err != nil {
			return 0, err
		}
		p.record, p.sealed = record, true
		p.draft = urex.Draft{}
	}
	receipt, err := p.Frames.TrySend(p.Endpoint, p.record)
	if err == nil {
		p.receipt = receipt
		p.record = urex.Record{}
	}
	return 0, err
}
