# What can still happen while I am silent?

[Proof](../Proof/CyclicMail.lean) · [Ordered inboxes](decision-mail.md) · [Library](../correspondence.md)

A source has a private bit. A destination must copy it. The destination can hear two other participants, each of whom must eventually send the same constant answer. Each can hear the source and the destination.

Assign one participant to each value. The matching participant may send immediately upon learning the source's answer. The other must wait for the destination. Until the destination speaks, the identity of the responding participant settles the question. No clock or observation of silence is needed. Both eventually send. A decoder that takes either signal as evidence after it has already answered would be unsound.

This example motivates a question for any specified function F of all private inputs. How much of the causal structure of a protocol must the compiler retain to synthesize the local rules?

## Model

Use [DecisionMail](../Proof/DecisionMail.lean) with arbitrary directed wires d. Each owner i has one private bit bᵢ and may publish one final bit F(b)ᵢ. A local rule is a relation on identity, private bit, ordered inbox and proposed result. An inbox can be any finite list of previously published messages on incoming wires. Delivery may reorder, withhold or repeat those messages. The receiver can use the whole list. The semantics makes no negative observation about messages missing from the list.

A correct rule publishes only specified results in every finite run on every input. Completeness asks for some run answering each finite demand on each input. Both the input space and the number of actors can be infinite. Logs are newest first. Local rules never read the global log.

## One row per withheld owner

For a rule R, define its relation V by

```text
V(b,k,j)  iff  some finite run on b publishes j without publishing k.
```

The compiler may instead propose an upper bound V. For candidate action (i,x,m,y), consider every input b with bᵢ = x that explains the values in m under F. For each k, apply this test.

1. If any sender in m is outside V(b,k), the test for k imposes no condition.
2. Otherwise, when i = k, require y = F(b)ᵢ.
3. Otherwise require V(b,k,i).

Call the resulting rule `allow F V`. Check every routed action of R against it. The last step is essential. Without it, taking one locally justified action could invalidate the assumed evidence for the next.

**Safety is equivalent to existence of V passing these checks.** For sufficiency, induct over publication. Each row overapproximates the published senders whenever its withheld owner is absent. Apply the actor's own row for correctness, then update the other rows. No side condition on an arbitrary candidate V is needed.

Necessity uses the exact rows. Replay one run over another on the same input, skipping publications that already occurred. Correctness makes their bits agree. Replaying the original inbox remains possible because extra messages need not be delivered. This proves `merge`. Therefore finitely many senders individually possible without k can all occur together without k. The argument holds even when a full infinite row cannot occur in a finite run. In `assemble` the receiver can then observe the specified values in the desired order, with repetitions.

For i = k the candidate action can now be replayed. For i ≠ k, either i is already present or this action adds it while k remains absent. Thus the exact rows pass the tests (`principal`). They are contained in every passing V (`least`). Replacing R by the entire allowed rule preserves exactly these rows (`saturation`). The allowed rule is monotone under inbox inclusion. This characterization addresses safety and implementability. The rows need not record all feasible schedules or all joint absences.

## Synthesis and progress

For each b and each nonempty set P of pending owners require some i in P that can publish F(b)ᵢ on a finite routed inbox of true answers from outside P. Write this condition as Escape.

```text
∃ R. Correct F d R ∧ Complete d R
    iff
∃ V. Escape F d (allow F V)
```

The right side contains no unknown local program. In the forward direction take the first member of P in a run satisfying a demand for one of its members. In reverse, suppose some actors cannot finish from every prefix. Apply Escape to precisely those actors. Each of the finitely many senders of the resulting witness can finish from every prefix. Collect them in sequence and publish the witness if it is still needed. This contradicts the choice of P. The proof yields extension from any prefix and any finite demand. Testing only finite pending sets would miss an infinite descending chain.

For a finite explicit table of F, this gives a decision procedure. Enumerate Boolean tables V. On each input start with no answers. Repeatedly add an owner whose full available routed inbox passes the test for its prescribed answer. Monotonicity allows this maximal inbox to replace the existential one. If the process stops early, the remaining owners violate Escape. If it finishes, the first member of each nonempty P has a witness outside P. For a fixed V this test takes polynomial time in the explicit table size. A proposed V has one square Boolean matrix per input. This is a bound for an expanded table, which can itself be exponential in a source description. The proofs establish the criterion and monotonicity. This enumeration is a mathematical algorithm and is not used in the runtime.

The `eventual` theorem takes an increasing sequence of logs with the same input. It requires service for any persistent finite supporting inbox, including delivery and scheduling. Apply Escape to the set of owners that never publish. Their witness uses only finitely many eventual publications, hence becomes serviceable. This yields an eventual answer per owner with no common deadline.

## Composition and live changes

Let versions have distinct wire sets and local rules. A publication must obey the wires of its selected version. A message from an older publication can still be delivered if that wire is allowed. Roles, private inputs, answer meanings and identities persist.

- `switching` proves exact safety under arbitrary stepwise choice iff all versions pass one common V. It applies to any family, including individually incomplete components.
- `deployments` assumes these checks and a nonempty version set. Every assignment of versions to owners is complete iff each nonempty pending set on each input has one member able to act in **every** version from outside that set. Each version may use different evidence. If no such member exists, assign every pending owner one of its blocking versions.
- `live` gives eventual publication for any finite covering list of versions under this condition. Once every version can act persistently, the owner must receive service. A finite maximum suffices even when the versions need different inboxes. Fair service of a version that keeps disappearing is not assumed.

In the opening example, exchange the two assignments consistently to get a second correct protocol. Activating the new decoder while an old response is available can reverse the result. Individual completeness and correctness give insufficient evidence for mixing.

These proofs apply to one-shot decision mail. They preserve no observations of physical arrival time or secrecy of a bit encoded by an identity. Recurring identities, failures, transient message loss without service, executable search for arbitrary specifications and refinement of a concrete scheduler require additional arguments.
