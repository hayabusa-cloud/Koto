# Overlapping permits during replacement

[Standalone Lean](../Proof/Tiller.lean) · [Audit](../Proof/Audit.lean) · [Withdrawal of stale evidence](vane.md)

A vote can precede the actual reservation. A delayed decision can leave the voter holding more possible claims than the owner does. Track both facts without forcing every owner to wait for all the other votes.

## Interface

A span w has lower endpoint L and upper endpoint U. Publication grows L. Abandonment shrinks U. Each i in U ∖ L has one owner that may make either decision. A fresh request for i proposes increasing U by i. A port has a visible set A and a test on spans. If a cached span c passes, the test must still pass on every w satisfying

```text
Covers(A,c,w) ≡ (c.lo ∩ A ⊆ w.lo) ∧ (w.hi ∩ A ⊆ c.hi).
```

The implication in both directions on equal projections ensures locality. The port can be conservative with a stale cache. It cannot depend on hidden coordinates. The logical span is ordered. The invariant on caches is just this one-sided coverage and a passing local test. `current` obtains approval of the actual span.

| Transition | Premise | Effect |
|---|---|---|
| vote | The enlarged local upper bound passes | Replace one cache. There is no new owner yet. |
| pin | Fresh occurrence and inclusion at every observing port | Create a claim. |
| commit | Live claim | Mark paid. |
| drop | Live claim | Remove from possible occurrences. |
| install | New port accepts the supplied covering cache | Change one port and cache while retaining the logical span. |

`step` and `invariant` prove preservation for arbitrary configurations and finite runs, including overlapping owners. `discharge` proves either retirement preserves the invariant without updating every cache first. A tentative vote can be cleared by installing a refreshed cache for the same port. The abstract pin checks **current** evidence. A delayed reply that has been superseded cannot justify pinning.

## Availability and change

`possible` characterizes admission from any sound state. At a fixed logical span the proposed request passes all ports iff private steps can collect a ready set. For the constructive direction refresh each observing port and vote there. Only the requested occurrence needs a finite covering roster. The converse permits arbitrary private interleavings. The owner separately checks freshness.

`migrate` can install from a saved valid target cache after arbitrary retirement shrinks the logical span. The target can learn about an old withdrawal late. An unrelated new reservation could invalidate coverage and needs another argument or a refresh. `replacement` characterizes complete replacement on a finite roster, with the logical span frozen, by the new plan's acceptance of that span.

These are protocol statements. An application has to prove that each allowed mixture of old and new tests still enforces its own contract. Exact final replacement alone cannot justify admitting new requests partway through. A live carrier must serialize changes to each port, protect the transfer until disposition, and fence stale answers and claim generations. The model assumes authorized owners and genuine reports, without crashes or redelivery.

## Direct word program

The target has two fixed-width words and a list of rules with head, positive and negative masks. For each pending head in a rule, some positive bit must already be paid or some negative bit must be absent even from the upper bound. `shrinking` proves closure under retirement. `clear` proves the bit test and `transitions` checks the span updates.

```text
offer i     upper′ = upper OR bit(i)
            pending = upper′ AND (NOT lower)
            for each (H,P,N) in source order
                continue if pending AND H = 0
                continue if lower AND P ≠ 0
                continue if upper′ AND N ≠ N
                refuse and retain the old bank
            accept the proposed bank
commit i    lower = lower OR bit(i)
drop i      upper = upper AND (NOT bit(i))
```

`specialize` equates the output and ordered probes of the emitted program with direct short-circuit evaluation. With predecoded one-hot operands, `offer` charges three setup operations and two per visited probe, including early exits. `retirement` charges one operation for commit and two for drop. The trace is a semantic measurement. The cost model omits decoding, control flow, loads, transport and physical storage management. The target does not implement stale-ticket fencing.

## Replay

Run `lake build Proof.Audit` at the repository root with the pinned toolchain. The project imports only its own modules and toolchain libraries. The client proof and the policy renderer are application-owned. No client proof is required to build this library.
