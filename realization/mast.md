# Can an installed tree answer a new question?

[Realization laws](INDEX.md) · [Audit roots](../examples/mast-check.lean) · [Changing dependencies](tack.md)

An operator has already collected reports from private inputs. A new requirement arrives. Can we change the entire return program while keeping every report and every saved input? Can two independently correct upgrades wait on each other forever?

## Language and observations

A [task](../examples/MastCut.lean) supplies two total functions on a private input X and an environment E. The local answer is in Y. The outside answer is in O. The receiver knows E and the report. A leaf knows X and the reply. The model charges one symbol per enabled direction on each dedicated link. It admits no inference from a delayed message.

```text
t : Tree X Y U D
t ::= tip X Y U D | fork U D l r
front ::= send | (leftFront, rightFront, merge)
back  ::= read | (fan, leftBack, rightBack)
```

U and D are independent report and reply types at this boundary. At a fork, X and Y are products of the corresponding child types. The fork combines two reports and saves both. On the way down it uses exactly those reports and the incoming reply to dispatch two symbols. A leaf saves its input. [MastExec](../examples/MastExec.lean) gives the typed cache, `save`, `resume` and the correspondence with the inductive endpoint language. The environment knows the task it requests. A hidden task index must be learned through the available replies if the installed decoder needs to distinguish it.

## A rule with no decoder variables

For a proposed report u and a fiber Fₐ of inputs with u(x) = a, test both conditions.

1. **Outside**. Equal reports imply equal outside answers at every environment.
2. **Return**. The distinct functions x ↦ here(x,e) on Fₐ, as e varies, must inject into D. This must hold separately for each a.

Looking at each private input in isolation loses information. If the environment supplies a vector and the leaf requests coordinate x, the reply must encode the vector restricted to the whole fiber containing x. [MastLaw.lookup_exact](../examples/MastLaw.lean) proves both bounds for arbitrary index and value types with an inhabited value type.

At a fork with private inputs x,z and answers y,w, give the left child environment (z,e), internal answer y and external answer **(u(x,z),w)**. Use the symmetric task for the right child. Remembering the sibling answer is essential. Preserving only the merged report would let the left forget information required on the right.

[MastTree.sound](../examples/MastTree.lean) and [MastJoin.exact](../examples/MastJoin.lean) give necessity and sufficiency, with an input and an environment as default witnesses for synthesis. Choose only a report partition realizable in each upward alphabet. Test the two conditions recursively. The proof recovers the merger and the downward code. For a partial contract [one total completion](../examples/MastLaw.lean) must work across the entire tree.

The key assembly step is a change of representatives. At a fork select any triple x′,z′,e′ with the same child reports and parent reply. The parent’s return condition lets the real pair x,z use e′. For the left answer, change only z to z′. The right child’s outside condition preserves that answer. The left decoder can now use its real x and the reply computed from z′,e′. The symmetric construction uses z and x′,e′. Neither child receives the representative itself.

## A local certificate of impossibility

[MastPath.replace](../examples/MastPath.lean) fixes the actual reporting program. With finite reply alphabets, a replacement fails exactly when a path ends at one of the following witnesses.

| Failure | Data at that boundary |
|---|---|
| Lost outside distinction | Two private inputs, one common report, one environment with different outside answers |
| Insufficient replies of width d | At most d private inputs with the same report and d+1 environments giving pairwise different answer columns on those inputs |

Here width counts symbols. A bit budget of b permits 2ᵇ symbols. The witness exists even when the domains of inputs, contexts and answers are infinite. [MastCover.grow](../examples/MastCover.lean) adds a fresh environment. If its column matches a previous column on the selected inputs, a single new input breaks that match. No two previous columns can coincide. This is a separating-coordinate argument related to [Bondy’s induced-subsets theorem](https://ems.press/content/serial-article-files/45800). [MastLimit.tight](../examples/MastLimit.lean) proves sharpness for every d. Comparing an optional index with a private index gives d unit columns plus the all-false column. Fewer than d inputs cannot separate them. For d ≥ 3, testing only pairs misses a real obstruction.

## Feedback with incomplete knowledge

A station has private sensory data, a fixed reporting tree and a set of observable publications. Each possible world specifies a task and an optional publication. Observing a publication eliminates worlds that would have emitted another value or no value. Unobserved actions impose no constraint.

A station may proceed exactly when the publication is present and determined and one return program serves **every** remaining world. [MastSignal.localLaw](../examples/MastSignal.lean) treats that set as an environment menu. [MastChoice.exact](../examples/MastChoice.lean) constructs a selector from just the local observations and proves that its domain is precisely this rule on valid positive evidence. Its correctness theorem covers arbitrary observations on which it produces a result. The selection is classical.

These rules are monotone. Take their least closure. With finite support every maximal run reaches it. Completion fails exactly when there is a nonempty set of required stations in which every member, even given all observable publications outside that set, has either an indistinguishable alternative publication or a path certificate for its menu. Each station can have a different obstruction. [MastSpan.contextual](../examples/MastSpan.lean) characterizes substitutability for monotone feedback contexts limited to the visible ports, by equality of the complete seed-to-closure functions. Comparing only the result at empty input would miss feedback.

## An executable specialization

[MastFold](../examples/MastFold.lean) asks whether all leaves hold an approved common value. A live region reports that value and a dead region reports a veto. [MastLower](../examples/MastLower.lean) places forks on their leftmost leaves and emits postorder links. [MastRun](../examples/MastRun.lean) runs a reverse pass using the surviving registers. Replies to vetoing children disappear. [MastBound](../examples/MastBound.lean) characterizes the exact return list under the full outside-witness assumption. Even a finer correct report cannot remove a required return. For nonnegative link charges, a constant approved input reaches the worst case on every tree. [MastOrder](../examples/MastOrder.lean) separately proves deterministic recovery from a permutation of distinct keyed packets.

These are standalone Lean models. The general existence proofs allow classical representatives. They supply neither a decision algorithm over unrestricted functions nor a proof of the runtime cost of searching for a protocol. The executable cost counts successful sends in the stated fragment. It excludes allocation, serialization, scheduling and transport progress.
