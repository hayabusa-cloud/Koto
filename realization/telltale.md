# When can two workers answer one bit?

[Telltale](../examples/TelltaleChannel.lean) is a research fragment over local observations. The carrier may be infinite. The executable fragment uses finite indices. The [audit](../examples/telltale-check.lean) imports both.

## Declaration and interpretation

A world is a legal history including future readings. A role can use only its initial view, retained memory, delivered packets and readings released so far. A stage has this shape.

    role i starts with view u_i
    at t receive from a permitted predecessor j
         retain or forget
         observe b_it
         answer d_it
    channel j → i permits observation g_jit

Histories, observations and answers are parameters. A constant answer removes a deadline. A constant observation supplies no new information. The stages and predecessor choices are public and independent of the history. Packets take their inputs simultaneously, before the current readings. The general semantics allows many incoming links. The executable instruction has one incoming link per role. Sender identity, availability and public time carry no private data.

Write K_i for equality of current memory. Write G_e for the pairs on which a packet must agree. For example G_e can be equality of the authorized observation. Define

    P_e(K) = equivalence closure of (K_src ∪ G_e)
    K'_i   = ker b_it ∩ (if retained then K_i else universal)
                      ∩ ⋂ { P_e(K) | dst(e) = i }
    due    = ∀ i, K'_i ⊆ ker d_it

A legal publication is constant along both kinds of edge, hence on each connected component. The component itself is a legal message. This yields a finest packet up to recoding. [factor](../examples/TelltaleChannel.lean) gives a local decoder with a default on unreachable addresses. The construction assumes unrestricted packet alphabets. A joint disclosure restriction on several packets needs a separate analysis.

[Schedule](../examples/TelltaleSchedule.lean) proves that these choices satisfy all deadlines and a final observation test exactly when some legal protocol on the same schedule does. The induction compares memories after each step, so this covers changing encoders, fresh readings and retirement. The theorem concerns exact observations over fixed legal histories. It does not synthesize strategies against adaptive adversaries.

## A limit that cannot run

Keep all memory and remove new readings. A relation R is stable when R_dst is contained in P_e(R) for every allowed edge. The greatest stable subrelation of K is the union of all such witnesses. [Fixed](../examples/TelltaleFixed.lean) shows that its equalities survive any finite sequence of permitted subnetworks. [Bound](../examples/TelltaleBound.lean) gives the sharper statement at every n. Exactly n full waves learn at least as much as every n-step protocol. [Finite](../examples/TelltaleFinite.lean) proves convergence in at most the length of any exhaustive list of site and world-pair tests. That bound may be loose.

[Graph](../examples/TelltaleGraph.lean) and [Pruning](../examples/TelltalePruning.lean) compile an arbitrary directed graph into two roles and two fixed channels. A world carries a side, a node with its ancestry, and a bit. A role initially misses the bit on its own side. On an incoming link the allowed view groups the opposite side's children with their parent, separately for each bit. A child whose bit is still unknown connects the two groups. In the absence of any such child, the bit restricted to this group separates them. Thus each wave removes exactly the leaves.

For the Boolean test at a root v, the two criteria are exact.

| Question | Graph condition | Lean theorem |
| --- | --- | --- |
| Does the stable relation suffice? | Accessibility of v under descent to children | [wellFounded](../examples/TelltaleAccess.lean) |
| Can any protocol answer in n rounds? | No walk of length n from v | [duration](../examples/TelltaleBound.lean) |
| Do these agree for some n? | Yes for a finitely branching graph, separately for each v | [localSuffices](../examples/TelltaleBranching.lean) |

The countable countdown root chooses any natural number, then descends to zero. The stable test succeeds but every finite deadline fails. This is a failure of a uniform communication bound for **one fixed query**. It does not require infinitely many requested answers.

[Horizon](../examples/TelltaleHorizon.lean) also admits successor and indexed intersection stages. Fix any nonempty branching type I. On the single graph of all such well-founded expressions, every expression t still survives at its own stage and disappears at the next. Hence the two channels strictly improve after every stage expressible with I. Limits describe semantic approximations only. No countability of the expression space, least ordinal of convergence, or executable limit step is assumed.

## Compiling finite declarations

[Label](../examples/TelltaleLabel.lean) uses graph search and first representatives. [Program](../examples/TelltaleProgram.lean) checks local answers and selects a least-price realizable offer from a covering list. [Tables](../examples/TelltaleTables.lean) resolves each wire label from the sender's old address. The destination reads one pair of next address and answer using a mixed-radix index.

For n world labels and m fresh symbols the address is ((old × n + wire) × m + fresh). Each installed instruction has n publish entries and n²m settle entries, including unreachable ones. [Machine](../examples/TelltaleMachine.lean) proves the complete trace and final addresses and charges exactly two direct vector reads per listed role per stage. Enumerate roles once to charge every role once. This is the cost of the same two primitive reads in a direct implementation. Search, interpretation of world predicates and proof objects are absent from those operations. There is no lower bound on alternative algorithms and no cost claim about generation, CPU cycles, memory traffic or transport.

## Replay

From the Koto root with the pinned toolchain, run `lake build Proof.Audit`, then run the following in Bash.

```sh
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$PWD/.lake/build/lib/lean"
tool=$(cat lean-toolchain)
for name in Braid{World,Shuffle,Rights,Decoder,Graph,Menu,Check,Synthesis,Merge,Move,Epoch,Table,Place} \
    Facet{Path,Insert,Wait,Status,Change,Width,Family,Compile,Bits,Layout,Stage,Plan} \
    Telltale{Channel,Schedule,Fixed,Finite,Horizon,Graph,Pruning,Access,Bound,Branching,Label,Program,Tables,Machine}
do
    elan run "$tool" lean -DwarningAsError=true -R examples -o "$work/$name.olean" "examples/$name.lean"
done
elan run "$tool" lean -DwarningAsError=true examples/telltale-check.lean
```

This module is independent of the Shutu checkout. The declarations are a Lean embedding. The Koto parser and production backend have no new surface syntax.
