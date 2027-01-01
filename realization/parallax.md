# How much protocol state must survive a move?

[Correspondence](../correspondence.md) · [Proof](../Proof/Parallax.lean) · [Validation](../validation.md)

A read can leave work at two sites. A write may have completed even though the receiver has yet to install the payload. A client might observe only final readiness. Can it discard which events have happened?

## Positive prerequisites

An event name a has a finite list r(a) of prerequisites. A state p marks the accepted events. Initially it marks nothing. An attempt is a single input to the machine.

```text
step(p,a)(b) = p(b) OR (b = a AND all p (r(a)))
run(p,ε)     = p
run(p,a·w)   = run(step(p,a),w)
complete(p)  = ∀ a, p(a)
```

A duplicate changes nothing. A premature attempt is consumed and must be offered again. A legal state is a downward closed set of names, called an ideal. The event identities and prerequisites stay fixed for the lifetime of this machine. A deadline, failure outcome, reset or new generation needs a surrounding protocol.

## A shortest experiment distinguishes two states

Take a finite schedule containing every name, with all prerequisites earlier than each use. For any ideal p, retain only the marked events of the schedule. The resulting word reaches p from empty by `realize`. Conversely every prefix reaches an ideal by `sound`.

Let U(p) be the complementary word that retains exactly the unmarked events. The central equation in `residual` is

```text
complete(run(q,U(p)))  ⇔  p ⊆ q.
```

A name in p missing from q will never occur in U(p). If all names in p are present, the retained events can fire in schedule order. Consequently two states agreeing on final readiness under every suffix are equal. With a duplicate-free schedule, `shortest` shows that U(p) has minimum length among completions from p. Each absent name must be attempted at least once.

`minimal` quantifies over representations relating prefixes to stored values. Each prefix has at least one representation. Every related value must predict readiness after every suffix. Such a representation using carrier S exists **exactly when the ideals inject into S**. This remains a lower bound for a representation that can make several choices at a prefix. A chain of n events gives n+1 ideals. Independent events give all subsets. This is a bound on distinguishable states, separate from the cost of updating them.

## Direct word fragment

Use names in Fin w, a finite static rule table and an initial w-bit word. Compile each event to a mask of prerequisite bits and one bit for the event. With the event known, the direct test is

```text
if (state AND need) = need then state ← state OR set
```

`Word.correct` proves the bitmap agrees pointwise with `step`, including for a word supplied by a caller. `Word.specialize` proves agreement after arbitrary lists of attempts, one target operation record per attempt and exact equality with the direct operation cost. It charges one AND and one equality test, plus one OR on an enabled attempt, including an enabled duplicate. All rule traversal occurs at specialization.

This is the zero-overhead claim in the word model. It compares with the direct mask implementation. It does not assert the bitmap is a minimum-width encoding for every order. Dispatch, checking a ticket, borrowing a buffer, memory placement, register width limits, host branches and external I/O are outside this cost. A successful bit test confers only the authority represented by the chosen event graph.

## Check

From this project with its pinned toolchain, run

```sh
lake build Proof.Audit
lake env lean -DwarningAsError=true Proof/Parallax.lean
lake env leanexport Proof.Parallax -- Koto.Parallax.residual Koto.Parallax.minimal Koto.Parallax.shortest Koto.Parallax.Word.specialize > /tmp/koto-parallax.export
lake check --from-export /tmp/koto-parallax.export --paranoid
```

The proof depends only on this project. Clients provide their own event names, the correspondence between events and external evidence, and any delivery assumptions.
