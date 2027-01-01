// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package custody

import "errors"

// Endpoint is the pointer to a Go endpoint emitted by koto link -protocol -role.
type Endpoint[E any] interface {
	*E
	KotoPosition() uint32
	KotoOffer() uint32
	KotoPeer() uint32
	KotoSlot() uint32
	KotoSize() uint32
	KotoValue() uint32
	KotoCommit(peer, rank uint32) uint32
}

// Action uses the same codes on all linked targets.
type Action uint32

const (
	Return Action = iota
	Send
	Receive
	Close
	Release
	Acquire
	Delegate
	Accept
)

// Offer describes one instruction. Peer and Slot start at one. Zero means
// no peer or no resource. Size counts possible ranks, independent of bytes.
type Offer struct {
	Position uint32
	Action   Action
	Peer     uint32
	Slot     uint32
	Size     uint32
	Value    uint32
}

// Completion names the original request and the peer observed by the
// transport. Rank is used only on receive.
type Completion struct {
	Position uint32
	Peer     uint32
	Rank     uint32
}

// Transport binds one linked endpoint to its owner. Poll returns a
// completion, physical progress and an error. Only nil commits the offer.
// Keep partial I/O and resource claims at the owner across polls. Bind
// completions to the original session and read Peer from its actual route.
type Transport[H any] interface {
	*H
	Poll(Offer) (Completion, uint64, error)
}

// ErrCompletion leaves the offer pending. A completion for another
// position, exchange or peer still belongs to its original request and
// must be accounted for by the transport.
var ErrCompletion = errors.New("completion for another position, exchange or peer")

// ErrRank terminates the endpoint on a malformed receive.
var ErrRank = errors.New("invalid protocol rank")

type protocol[E, H any, P Endpoint[E], T Transport[H]] struct{ endpoint E }

// Bound keeps the endpoint inside the same serialized worker session as
// the transport. Moving the worker preserves both.
type Bound[E, H any, P Endpoint[E], T Transport[H]] = Worker[protocol[E, H, P, T], H, *protocol[E, H, P, T]]

// Bind starts a zero-state endpoint. For example, use Bind[client.Endpoint](&host).
func Bind[E, H any, P Endpoint[E], T Transport[H]](host *H) Bound[E, H, P, T] {
	return Start[protocol[E, H, P, T], H, *protocol[E, H, P, T]](host)
}

func (m *protocol[E, H, P, T]) Step(host *H) (uint64, uint32, bool, error) {
	p := P(&m.endpoint)
	o := currentOffer(p)
	if o.Action == Return || o.Action > Accept {
		return stopped(o)
	}
	reply, n, err := T(host).Poll(o)
	return commit(p, o, reply, n, err)
}

func currentOffer[E any, P Endpoint[E]](p P) Offer {
	action := Action(p.KotoOffer())
	if action > Accept {
		return Offer{Action: action}
	}
	if action == Return {
		return Offer{Action: action, Value: p.KotoValue()}
	}
	return Offer{p.KotoPosition(), action, p.KotoPeer(), p.KotoSlot(), p.KotoSize(), p.KotoValue()}
}

func stopped(o Offer) (uint64, uint32, bool, error) {
	if o.Action != Return {
		return 0, 0, false, ErrRank
	}
	return 0, o.Value, true, nil
}

func commit[E any, P Endpoint[E]](p P, offer Offer, reply Completion, n uint64, err error) (uint64, uint32, bool, error) {
	if err != nil {
		return n, 0, false, err
	}
	if reply.Position != offer.Position || reply.Peer != offer.Peer {
		return n, 0, false, ErrCompletion
	}
	if p.KotoCommit(reply.Peer, reply.Rank) != 1 {
		return n, 0, false, ErrRank
	}
	if Action(p.KotoOffer()) == Return {
		return n, p.KotoValue(), true, nil
	}
	return n, 0, false, nil
}
