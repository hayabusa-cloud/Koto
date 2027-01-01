# What must survive an inquiry?

A local action needs a Boolean decision. Independent sites have an opportunity to publish a short report. The receiving worker can ask questions after the publication, while the world continues to change. What is the smallest report that still lets the worker finish correctly?

Sounding is an embedded language in the [Koto examples](../examples/SoundingGame.lean). Its inputs are local event relations, a contract and an observation interface. Its compiler chooses reports, a placement from a priced menu and executable question trees. The fragment has its own semantics. No change to the surface parser is required.

## Language

    component    ::= root state | edge state event state | synchronize component component
    cut          ::= context × local observations × active state
    continuation ::= give bit | ask question (reply → continuation)
    instruction  ::= give bit | ask question stride

The first two lines describe data supplied through Network, link and Entry. The latter two are inductive syntax. At a synchronized step both components consume the same event. A component uninvolved in a private event takes a self-loop. Theorem [localCut](../examples/SoundingSource.lean) keeps exactly the pairs reached along one common history. Projection to observations happens after synchronization.

A game gives each state x a debt b(x) and has a total relation x —q/r→ y. Every allowed response preserves the debt. The controller sees r and may choose its continuation using r. It cannot inspect y. The relation can change all information other than the debt. Missing replies, changed debts and unavailable questions require a separate model.

[derive](../examples/SoundingDerive.lean) obtains the debt from the [insertion contract](facet.md). It asks whether the new action, old replies and future behavior are consistent at every permitted insertion. The previous model, the growth of observations and the semantics of the response interface are premises. The debt is a hidden label during compilation. The generated receiving address contains only public context and transmitted information.

## Semantics

Let B be the hidden states consistent with the current observation. Define

    post(B,q,r) = { y | some x in B admits x —q/r→ y }
    W(0,B)      = b is constant on B
    W(n+1,B)    = b is constant on B  or  some q has W(n,post(B,q,r)) for every r

An empty set admits either bit. The second clause quantifies over all hidden successors of the chosen reply. [round](../examples/SoundingGame.lean) proves the recurrence against the syntax of safe programs. Totality supplies a run. [complete and compiled](../examples/SoundingSolve.lean) implement the test with finite covers and lists of successors.

### How many histories refute a budget?

[Conflict](../examples/SoundingConflict.lean) recursively describes losing beliefs. At depth zero exhibit two different debts. At positive depth choose, for each question, one common reply and a smaller conflict after that reply. Lift each member to a possible predecessor. Debt preservation keeps the predecessor family nonuniform. With k positive available questions this needs at most 2 k^n starting states. No enumeration of hidden states or replies enters that bound.

[Needle.sharp](../examples/SoundingSharp.lean) proves tightness for every depth. A state hides a word of length n and a bit. A matching question silently consumes the next letter. Any mismatch reveals the bit. All word and bit pairs form a losing family. Remove one pair and ask the missing word. After n silent replies the other bit is certain. This is why testing every pair can incorrectly certify a report.

For a cut, project each conflict sharing one receiver context to its sender views. [handoff](../examples/SoundingCut.lean) says exactly that every such family must receive at least two report values. A publicly selected successor combines its requirements with others by union. Hidden successor selection instead pools the states before solving.

### Which site must speak?

[budget](../examples/SoundingReports.lean) treats each site as publishing a fixed number of bits, each computed by union of singleton supports. Every forbidden family needs a separated pair. Assign the pair a direction, a site, a bit there and a positive singleton. Each assigned bit must exclude every singleton in all its assigned negative batches. These simultaneous constraints are necessary and sufficient. Zero questions recovers the pair test of the earlier report calculus.

[columns](../examples/SoundingColumns.lean) enumerates the supports and verifies every occupied address. The selection theorem minimizes the supplied fee over its menu. Completeness concerns these union codes. Search cost can be exponential.

## What does termination mean?

An inductive controller can branch on infinitely many replies. [forever](../examples/SoundingLimit.lean) characterizes failure of all such controllers by a family of nonuniform beliefs from which each question admits a reply staying inside the family. If only finitely many replies can arise at each reachable belief, structural induction and a maximum over reachable branches give a finite budget. The bound is per starting belief.

[Delay](../examples/SoundingDelay.lean) compares two systems over the natural numbers. If a clock first announces any chosen delay, a terminating controller can count down that delay but no fixed deadline works. If the delay is hidden, every finite sample has a maximum, yet after each silent reply the entire uncertainty can persist. No terminating controller solves the full set.

## Direct execution

[emit](../examples/SoundingTape.lean) lays out a tree in preorder in an array. For m reply symbols the reserved size is L(0) = 1 and L(n+1) = 1 + m L(n). An ask records the child stride. A reply r moves the counter from i to i + 1 + stride × r. A give returns the decision.

[exactCost](../examples/SoundingTape.lean) relates both directions of execution to the complete question and reply trace. A trace with d questions costs d + 1 fetches in the handwritten indexed machine. [execute](../examples/SoundingExecute.lean) adds one entry lookup. There is no runtime search or proof interpretation in this fragment. Padding, report construction, transport, scheduling and hardware costs are outside this equality.

## Reproduce

From the Koto root with the pinned toolchain installed, run the following in Bash. The existing validator also discovers these modules in dependency order.

```bash
set -eu
lake build Proof.Audit
work=$(mktemp -d)
export LEAN_PATH="$work:$PWD/.lake/build/lib/lean"
for name in Braid{World,Shuffle,Rights,Decoder,Graph,Menu,Check,Synthesis,Merge,Move,Epoch,Table,Place} \
    Facet{Path,Insert,Wait,Status,Change,Width,Family,Compile,Bits,Layout,Stage,Plan,Basis,Synthesis,Frontier,Color,Sites,Meaning,Select,Market,Context,Planner,Install,Service,Derive,Reach,Frame} \
    Sounding{Game,Conflict,Sharp,Cut,Reports,Source,Solve,Plan,Columns,Tape,Execute,Derive,Limit,Delay}
do
    lean -DwarningAsError=true -R examples -o "$work/$name.olean" "examples/$name.lean"
done
lean -DwarningAsError=true examples/sounding-check.lean
lean -DwarningAsError=true examples/sounding-limits.lean
```
