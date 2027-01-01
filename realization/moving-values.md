# What must arrive before a field moves?

[Realization](INDEX.md) · [Earlier comparisons](overlapping-helpers.md) · [Theorem audit](../examples/moving-check.lean)

An application assigns a meaning to each result. A host offers one or more orders of observation. A successful installation must use one order for every result that is produced together. The order itself may remain private.

## Local expressions

    e : W ::= const w | get a | both e₁ e₂
    u : A → V
    f : B → (A → V) → W

`get a` reads the input at logical name `a`. `both` preserves its components as an ordered pair. In [MovingTerm](../examples/MovingTerm.lean), `eval` gives the meaning and `inputs` collects names by concatenation. For distinct possible values the latter gives precisely the necessary names, ignoring multiplicity. Arbitrary postcomposition can erase information. For example a constant applied to a pair erases both reads.

The semantic language admits any `f b` supported by some finite list. Neither the world nor the family of outputs needs to be finite. Write `Reads h R` if agreeing on every name in R forces two valuations to give the same result for h. Name a is necessary when changing a alone can change the result. All valuations of the total function type are possible here.

[MovingNeeds.principal](../examples/MovingNeeds.lean) proves that a read permission works exactly when it contains every necessary name. Remove unnecessary entries of a finite support one at a time. In each step splice one coordinate of the second valuation into the first. Necessity for pairs is union. Finite support matters. On infinite Boolean streams the predicate “infinitely many true entries” is unaffected by changing any one coordinate and still distinguishes the constant streams.

## Before each deposit

Let R(b) contain the ordinary observations available at output b. P is a set of additional inputs, supplied in advance with a guarantee of agreement with their eventual samples. A speculative load alone cannot implement this guarantee.

    Early(f,R) = ⋃ b. (Need(f b) ∖ R(b))
    Feasible(f,R,P)  iff  Early(f,R) ⊆ P

[MovingDelay](../examples/MovingDelay.lean) proves this equivalence, the union law for paired outputs and a characterization by actual code. If two valuations produce the same partial input, every implementation on that input must agree. Conversely, fill all missing entries with any fixed value and evaluate. The cost here counts distinct named inputs. Correlations, messages coding several inputs, and observations about failed attempts need different contracts.

For a cycle starting with x, remember x and displace the next occupant y before deciding the output of x. On closure the displaced word is a hole. The last result therefore sees every sample. [MovingScan](../examples/MovingScan.lean) constructs these prefixes, keeps the sampled values and proves the streamed outputs equal the specified list. `MovingTerm.derive` compiles a finite request list for each candidate order. General local functions have the semantic criterion without a general decision procedure.

## Replacing a private implementation

A menu M is the set of observation families available to the compiler, including any validated previews. To link a component g, retain exactly those families permitting every result of g. `shared` proves that sequential filtering equals filtering for a pair. In particular two clients may each admit the same menu while their pair admits no member.

Suppose every family of M gives a finite set of names per output. Assume two distinct input values. `MovingTerm.contextual` proves the following.

* Every client with finitely supported list results admitted by M is admitted by N exactly when for each family in M one family in N grants at least as much at **every** output.
* To separate a missing family, ask for the list of all its observations at each output. A single differing input forces any successful alternative to grant that input. All the tests must pass on one alternative.
* `replacement` extends the sufficient condition to results of arbitrary type. `congruence` preserves it after linking any further component.

## Infinite menus and a single bit

What if even the grants are infinite? Define approximation by requiring each family r offered by M to pass the following test. Take any subfamily q of r granting finitely many names at each output. Some single member of N must contain q at all outputs together. The matching member can depend on q.

* `oneBit` proves this is equivalent to preserving all local Boolean clients. At output b test whether every name in q(b) has a fixed reference value. Flipping just one missed name changes the answer. This works even if infinitely many outputs must share the same choice.
* `localReplacement` lifts the test to arbitrary result types. Use the client's semantic support as the finite subfamily.
* `separate` and `finiteAlternatives` recover whole-family coverage when N is finite, even when M offers infinitely many inputs. If every alternative fails, collect one missing output and name per alternative. Those finitely many demands defeat all alternatives at once.
* `strict` shows why the quantifiers matter. On an unbounded world with at least one output, the menu of all finite-per-output grants passes every local test of the unrestricted menu, yet it cannot cover the all-input family.

A fixed deployment with finitely many possible orders therefore has the stronger test. This is a test of implementability. It permits the compiler to change its hidden order before execution. Moving a partially completed computation also requires a relation on live values, owed replies and already issued operations.

## Check

The pinned validator lists the four examples in dependency order followed by `moving-check`. With the proof library built, compile `MovingNeeds`, `MovingDelay`, `MovingScan`, and `MovingTerm` under `examples`, adding that output directory to `LEAN_PATH`. Run `lake env lean -DwarningAsError=true examples/moving-check.lean`. These examples use only Koto and Lean.
