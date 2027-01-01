// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package custody

// RoutedEndpoint adds the shared exchange number to a linked endpoint.
type RoutedEndpoint[E any] interface {
	Endpoint[E]
	KotoExchange() uint32
}

// Delivery identifies a completion within one session of a linked plan.
// Exchange counts messages and transfers from zero. Derive Peer from the
// actual route. Rank is the received value, independent of its encoding.
type Delivery struct {
	Exchange, Peer, Rank uint32
}

// Router lets a host choose a carrier for each exchange. Local handles
// acquisition, release and close using the local instruction position.
// Exchange handles sends, receives and ownership transfers. Both methods
// report physical progress separately from the decision to commit.
//
// Bind the session before polling. Keep partial work and physical loans
// at the owner. Validate the route and exchange before transferring a
// resource. A rejected completion cannot undo a host side effect.
type Router[H any] interface {
	*H
	Local(Offer) (Completion, uint64, error)
	Exchange(id uint32, offer Offer) (Delivery, uint64, error)
}

type routed[E, H any, P RoutedEndpoint[E], R Router[H]] struct{ endpoint E }

// Routed is a serialized worker for a caller-supplied router.
type Routed[E, H any, P RoutedEndpoint[E], R Router[H]] = Worker[routed[E, H, P, R], H, *routed[E, H, P, R]]

// BindRouted binds a linked endpoint to one router. Use Bind instead when
// the host already correlates each completion to a local request position.
func BindRouted[E, H any, P RoutedEndpoint[E], R Router[H]](host *H) Routed[E, H, P, R] {
	return Start[routed[E, H, P, R], H, *routed[E, H, P, R]](host)
}

func (m *routed[E, H, P, R]) Step(host *H) (uint64, uint32, bool, error) {
	p := P(&m.endpoint)
	o := currentOffer(p)
	if o.Action == Return || o.Action > Accept {
		return stopped(o)
	}
	if o.Peer == 0 {
		reply, n, err := R(host).Local(o)
		return commit(p, o, reply, n, err)
	}
	id := p.KotoExchange()
	d, n, err := R(host).Exchange(id, o)
	if err == nil && d.Exchange != id {
		return n, 0, false, ErrCompletion
	}
	return commit(p, o, Completion{o.Position, d.Peer, d.Rank}, n, err)
}
