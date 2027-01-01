// Package custody supplies optional serialized host operations for Koto
// protocols. The I/O owner serializes all calls, including completion delivery.
// Tickets may be copied. Only their current generation can commit a transition.
package custody

// Slot is a single resource cell. Its zero value is ready for acquisition.
// Keep the cell at a stable address. Never copy or reset it after first use.
type Slot[T any] struct {
	value            T
	generation, loan uint64
	owner            uint32
	state            phase
}

type phase uint8

const (
	free phase = iota
	active
	borrowed
	transit
)

// Claim names one uninterrupted interval of local ownership.
type Claim[T any] struct {
	cell  *Slot[T]
	epoch uint64
}

// Transfer is addressed. Neither participant has access until Accept.
type Transfer[T any] struct{ claim Claim[T] }

// Loan pins the same cell through its last physical completion.
type Loan[T any] struct {
	claim  Claim[T]
	serial uint64
}

// Acquire assumes the caller has exclusive custody of value at entry.
func (s *Slot[T]) Acquire(owner uint32, value T) (Claim[T], bool) {
	if s.state != free || s.generation == ^uint64(0) {
		return Claim[T]{}, false
	}
	s.generation++
	s.state, s.owner, s.value = active, owner, value
	return Claim[T]{s, s.generation}, true
}

func (c Claim[T]) is(state phase) bool {
	return c.cell != nil && c.cell.state == state && c.cell.generation == c.epoch
}

// Delegate consumes this generation, including all copies of c.
func (c Claim[T]) Delegate(to uint32) (Transfer[T], bool) {
	if !c.is(active) || c.cell.owner == to || c.epoch == ^uint64(0) {
		return Transfer[T]{}, false
	}
	s := c.cell
	s.generation++
	s.state, s.owner = transit, to
	return Transfer[T]{Claim[T]{s, s.generation}}, true
}

func (t Transfer[T]) Accept(at uint32) (Claim[T], bool) {
	c := t.claim
	if !t.ready(at) {
		return Claim[T]{}, false
	}
	c.cell.state = active
	return c, true
}

func (t Transfer[T]) ready(at uint32) bool {
	return t.claim.is(transit) && t.claim.cell.owner == at
}

// CanTakeAll reports whether the recipient can consume the whole batch.
// It reserves nothing. All cells must belong to the same serialized owner.
func CanTakeAll[T any](at uint32, batch []Transfer[T]) bool {
	for i, t := range batch {
		if !t.ready(at) {
			return false
		}
		for _, earlier := range batch[:i] {
			if earlier.claim.cell == t.claim.cell {
				return false
			}
		}
	}
	return true
}

// TakeAll moves the values into dst in order and frees the source cells.
// The serialized owner must supply separate destination storage of the same
// length. On failure every transfer and destination value is unchanged.
func TakeAll[T any](at uint32, batch []Transfer[T], dst []T) bool {
	if len(dst) != len(batch) || !CanTakeAll(at, batch) {
		return false
	}
	for i, t := range batch {
		dst[i] = t.claim.cell.take()
	}
	return true
}

// Borrow grants one physical user exclusive access. Stop using the returned
// pointer before Settle. Go cannot check the lifetime of a retained pointer.
func (c Claim[T]) Borrow() (*T, Loan[T], bool) {
	if !c.is(active) || c.cell.loan == ^uint64(0) {
		return nil, Loan[T]{}, false
	}
	s := c.cell
	s.loan++
	s.state = borrowed
	return &s.value, Loan[T]{c, s.loan}, true
}

// Settle requires evidence from the owner that the last user has finished.
func (l Loan[T]) Settle() bool {
	if !l.claim.is(borrowed) || l.serial != l.claim.cell.loan {
		return false
	}
	l.claim.cell.state = active
	return true
}

// Release returns the value to its provider and makes the slot reusable.
func (c Claim[T]) Release() (T, bool) {
	var zero T
	if !c.is(active) {
		return zero, false
	}
	return c.cell.take(), true
}

func (s *Slot[T]) take() T {
	var zero T
	value := s.value
	s.value, s.state = zero, free
	return value
}
