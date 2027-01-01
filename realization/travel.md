# Moving a live store

[Realization](INDEX.md) · [Formal development](../Proof/Travel.lean) · [Allocation](chain-mail.md) · [Work and observation](slot-mail.md)

An assignment chooses where a future use belongs. Relocation has to preserve what is there already, even when a consumer races the move. Give every logical location a stable identity, including a vacant location. Only its physical address changes.

## A language of exchanges

    c ::= cycle(a, b, rest)              a,b followed by zero or more addresses
    C ::= [] | c :: C                   disjoint cycles
    u ::= exchange(i,h)                 shared address i, private register h
    code(c,h) = map (·,h) (cells(c) ++ [first(c)])
    compile(C,h) = concat (map (code · h) C)

The judgment for a legal deployment is `Separate C`. Flatten the cells and require no repetitions. A cell outside the list is fixed. Read each cycle in the direction of motion. A legal result puts each token at the next address, fixes the complement and leaves the registers empty. Compilation takes the requested permutation in cycle form. Selecting a desired deployment needs a separate policy.

A location holds a token or a hole. Registers start as holes. One instruction exchanges a shared location with a register, preserving both contents. The first exchange opens a hole. Each following exchange installs one token at its destination and carries the displaced token forward. The final exchange fills the hole. There is no scratch address in shared storage.

For `s` moved addresses in `c` cycles the exact cost is `s + c`. In each cycle consider the first instruction to touch any of its addresses. Until then none of its tokens can be in any register. Its first address cannot receive the required predecessor at that instruction, so that address must be touched again. Every other address must be touched at least once. The counts add because the cycles are disjoint. `lower` admits arbitrarily many registers, operations on other addresses and interleaved cycles. It only asks that the requested cycles finish correctly. `optimal` supplies a matching program using one register.

This is an instruction bound for distinct persistent identities. It excludes copying, address translation, direct shared-to-shared swaps, discarding vacant identities and synthesizing tokens. The one-register count also follows from the classical length for [star transpositions](https://arxiv.org/pdf/math/0610640), with one extra fixed symbol for the register. [Token swapping on complete bipartite graphs](https://www.sciencedirect.com/science/article/pii/S0304397515001656) covers the distance with multiple registers. The two sides are registers and shared locations. Labeling initially empty registers and tracking those labels reduces any finite implementation to one labeled completion.

## What clients must know

`Corridor allow p code` says that after every prefix, any token on the shared side is at an address its client is allowed to probe. `split` factors this condition at an instruction boundary with the actual intermediate placement. For the compiled code the least such relation consists exactly of original and destination addresses. Necessity follows from the empty and complete prefixes. Sufficiency requires the intermediate invariant, since the mover can pause after any exchange. The result concerns a fixed set of probe addresses covering every shared occurrence. A client that always waits until completion has a different requirement.

A client exposes a logical view of its storage. At a related state a transition preserves that view or changes one cell. Lift the transition system by adding physical contents, a proof-only map of identities and the remaining code. A client can make a local transition, conditionally replace the one addressed word, or wait for a move to restore access. An exchange is enabled whenever code remains. `accessible` gives an equivalence for a proposed transition that really changes a cell. It can happen immediately exactly when that token is on the shared side. No reader sees inside a register.

## Preservation and cost

`Ready` requires unique ownership, agreement of the physical contents with the logical view, coverage of all remaining prefixes and a known final placement with empty registers. `refine` lifts any qualifying work refinement. A hidden exchange spends one unit of outstanding work, a hidden client step spends one unit of client work, and a publication creates precisely its previous charge. Thus

    steps + final client work + remaining code
        = initial client work + initial code length + sum of publication costs.

A positive balance enables a hidden step. At zero, every public choice is available. This gives exact finite continuations even from intermediate states. Synchronized composition requires the compatibility conditions of the underlying work refinement. The model counts successful logical actions. Unsuccessful physical probes, elapsed time and a mover that stops forever are outside this bound.
