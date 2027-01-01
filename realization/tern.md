# Choosing installation groups

A release may be safe on its own and unsafe when installed alongside others. Which requests need to consult the same release? Can the compiler make a weaker installation rule sufficient by choosing local answers once, before the request starts?

The [Lean model](../examples/TernRun.lean) treats an installation as a family of functions selected at the point of use. This is a semantic fragment. Programs written in [endpoint syntax](../compiler.md#source-language) have their own checker.

## Language and observations

Let `E` name installation decisions, `K` be the local request type, `V` the versions, and `X` the machine states. A machine gives initial states, bad states and transitions

```text
x  -- ask(e,k) / b -->  y
```

The environment may choose any enabled request. Only the local key reaches the selected program. The version installed at name `e` returns a Boolean for key `k`. This determines the permitted successors. A later request may have a different key, consult a different installation or never occur. The same name can occur many times. Marking a state as bad is how the specification exposes a finite violation, including any stuck states it wants to exclude.

A scope `r` is an equivalence on names. Tied names must agree on their version. Other names may still use the same version. Separate epochs can use distinct names. The safety judgment quantifies over every respecting selector and every finite execution. With inhabited versions it agrees exactly with [online installation](../examples/TernLive.lean), where only calls already made bind a choice. Complete a coherent log by choosing one observed value in each used class and an arbitrary version elsewhere. The reverse direction records the selector on each call.

For a proposed path ending in a bad state, collect the versions excluded by each required answer. [The path test](../examples/TernBlock.lean) says that **one class must exclude every version**. If every class has a survivor, choosing one per class produces a real bad run. Conversely, a class which excludes every version blocks the path. A finite version cover needs at most one occurrence per entry to establish this obstruction. Different paths may use different classes.

## Fixed code

For a policy `P` on scopes, [classification](../examples/TernPattern.lean) gives a necessary and sufficient condition for some machine with a fixed family of local answers indexed by `V` to realize `P`. Every rejected scope has a finite list of names colored by a respecting selector, such that every scope compatible with those colors on this list is rejected. One execution gives the list. In reverse, a machine tests proposed colors through local equality queries. It can fail only after successfully reproducing a forbidden observation.

Consider the policy “at least two distinct names must be tied.” On a finite set of names a fixed presentation exists exactly when the names inject into the versions. At the discrete scope a counterexample must distinguish every pair. Otherwise one could tie an indistinguishable pair without losing the counterexample. Consequently [properTests](../examples/TernArity.lean) gives, for every `n`, programs that pass every mixture of at most `n` versions and fail with `n+1`. This quantifies over programs, independently of any particular test suite.

## Private answers

A [local form](../examples/TernPrivate.lean) at a version and key is a Boolean literal or a reference to one private Boolean cell. The compiler may choose the table for the proposed scope. It must commit before any actual version choices. Every call and every path uses that same table.

```text
accept(r) = exists table. for every selector respecting r. every path is safe
```

[With a finite cell set](../examples/TernBudget.lean) and at least one installation name, the policies are exactly unions of fixed policies indexed by the possible tables. For the reverse inclusion a script can check a proposed table by local queries at one name, then test the corresponding forbidden pattern. The script cannot observe an unqueried answer.

For the policy requiring a tied pair, finitely many names and cells suffice precisely when there is an injection

```text
names ↪ (private tables → versions)
```

For each table choose a bad coloring at the discrete scope. If the resulting vectors agree at two names, tying these names still permits a bad coloring for every table. Conversely each column can require a tied pair with different colors. A separating column exists for every pair. With `m` cells and `k` versions, counting the functions gives capacity `k^(2^m)`. The [checked statement](../examples/TernBudget.lean) uses the injection directly. The bound counts free Boolean parameters. The machine and its fixed comparison code can grow.

[Without a bound on cells](../examples/TernTwo.lean), exactly two versions suffice for every policy whose rejection is witnessed by a finite list of pairs required to remain apart. Mark some pairs in the private table. Every rejecting list must contain a mark. A marked pair can be challenged by asking its two names for opposite version bits. The challenge succeeds precisely when the mark was unjustified. Marking the actual ties works for every admitted scope. A single version only expresses constant policies.

For necessity, each failing path reads finitely many private cells and distinguishes finitely many pairs. If every table fails, [compactness](../examples/TernHide.lean) gives a finite cover by these observations. Collecting their pairs witnesses rejection after hiding the table. This argument permits infinite index sets. It does not give a terminating search on an arbitrary infinite machine.

## Linking, changing and compiling

[Link](../examples/TernOpen.lean) components by intersecting their contracts on one shared installation and table, then hide private cells. Hiding independently before linking can give two incompatible answers to the same key. Replacement preserves all old solutions exactly when it preserves feasibility under every finite list of separation tests and pinned public answers, assuming finite failure for the replacement.

[Finite search](../examples/TernGraph.lean) needs covers of states, group assignments and tables. It follows successors for the actual answers and checks reachability, including cycles. [Emission](../examples/TernEmit.lean) specializes the chosen table into a flat vector indexed by version and key. In the target semantics every consultation costs exactly one vector read. The result includes refusal paths and unboundedly many finite revisits. The cost excludes search, key formation, storage for the image, transport, scheduling, and host operations. The cheapest feasible deployment is relative to the supplied candidates and fee.

[Audit roots](../examples/tern-check.lean) · [Realization index](INDEX.md)
