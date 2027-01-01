# When a destination carries information

[Realization laws](INDEX.md) · [History semantics](mosaic.md) · [Lean audit](../examples/pilot-check.lean)

An application specifies which private requests can succeed. At a handoff, the current worker can signal part of its history by choosing *where* execution resumes. A compiler can choose the partition into destinations along with the alphabet used at each destination.

## What a worker owes its successor

A program is a finite list of rules. A rule maps a private action to a finite branching test on events ordered by prerequisites. For each accepted test there must be a downward closed world satisfying it. Consecutive witnesses can grow. All earlier witnesses can be reconsidered when a new test arrives. If no such extended history exists, the answer is false and the old history stands.

The [source](../examples/PilotLanguage.lean) allows an arbitrary prior and a decidable prerequisite preorder on a possibly infinite event type. The input alphabet has size n. The result is the sequence of answers up to the earlier of end of input and end of program. In the machine interpretation a block consists of deterministic steps `S × Fin n → Bool × S`. The residual of q in block b is the function taking every future private word to its answers.

A [public node](../examples/PilotWorld.lean) records the remaining block, home and possible states P. A prescription at that node fixes a destination for each possible private state and a capacity for each destination. The sender chooses the destination **before** learning the next request. A move carries one private letter. A singleton alphabet needs no payload. The receiver must be able to answer every continuation without consulting the old worker. On a stay, the worker keeps its state at declared width zero.

`lawful_iff` says a decoder exists exactly when equal destination and letter on a move imply equal residuals, with every code in range. A public prefix contains destination, verdict and declared width. Everyone knows the policy. After observing d and v the next population contains precisely

    {q′ | q ∈ P, pick(q) = d, there is an i with step(q,i) = (v,q′)}.

The private action and letter are absent from this update. The destination can reveal private information. A contract that hides routes, limits disclosure or lets a returning worker consult a cache changes this problem.

## What can be substituted

`Can` tests a goal on every possible prefix, including the empty prefix. It allows a resolver to retain hidden history for later decisions even if a decoder could discard it. This relaxation makes lower bounds stronger. The generated policy needs just the decoded residual and the public node.

* [Transfer](../examples/PilotWorld.lean). If every residual in P is represented in R, any feasible goal on R is feasible on P for equal length blocks, even with different state types. Pick a representative independently at each public node. Equal residuals agree on each immediate answer and have equal derivatives after that action.
* [Converse](../examples/PilotContext.lean). For one nonempty block, a nonempty input alphabet and a second site, inclusion is equivalent to preserving all goals after adjoining any common population. Adjoin R itself and force migration at its minimum width. One additional unrepresented residual would require another letter. [Finite capacity](../examples/PilotCapacity.lean) follows by enumerating possible one-step answer and successor tables inductively, even when the hidden states are infinite.
* [Composition](../examples/PilotJoint.lean). Interleave two machines in any fixed order consuming both, passing each private action to just one of them. Equality of the joint residual is exactly equality of both component residuals. An arbitrary joint population needs one letter per **realized pair** of component classes. When every pair is possible the sizes multiply. With r positive alternative destinations and t letters at each, evacuation is possible exactly when that pair count is at most r times t. The formula prices one forced move. Later public updates can change the correlation.

These statements concern alternative starting states and independent interleavings. They do not authorize merging arbitrary simultaneous writes.

## Computing and attaining the least budget

[Compile](../examples/PilotResidual.lean) a known initial state into distinct reachable residual rows per phase. At a public node enumerate all maps from its possible rows to sites. Let D be one destination cell and Y its [postimage](../examples/PilotBranch.lean) for a verdict v. A move needs at least |D| letters and can use ranks within D. With a nonnegative stage price monotone in width, [backward induction](../examples/PilotSearch.lean) computes

    V(t,s,X) = min over maps, max over (d,v) with Y nonempty
                 price(t,s,d,v, if d=s then 0 else |D|) + V(t+1,d,Y).

A terminal node or empty maximum costs zero. [Optimality](../examples/PilotBudget.lean) uses substitution to compare even with history-dependent prescriptions. The [runner](../examples/PilotRun.lean) installs by rank or singleton inference. Its cost is bounded for every word. For n positive a [full word](../examples/PilotSharp.lean) attains the maximum. The proof recovers a predecessor and action for the very successor that realizes the worst suffix. Independently maximizing unrelated populations could overestimate the cost.

`synthesis` and `correct` connect this calculation to the original receipts. Only the finite planner requires executable equality on events. The existence arguments use classical choice. Search is exponential in public uncertainty and can repeat subproblems. The price is an application model of service and reserved capacity. It supplies no bound on elapsed time, bytes, retries or fault recovery.
