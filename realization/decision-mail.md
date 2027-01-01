# When may an owner answer?

[Proof](../Proof/DecisionMail.lean) · [Independent permits](tiller.md) · [Correspondence](../correspondence.md)

Each owner knows one private bit and publishes one final bit. A specification F maps a vector b of private bits to the required answers F(b). The set of owners need not be finite. Wire d(i,j) lets i receive the answer of j. A rank ρ into natural numbers must decrease from the receiver to the sender.

## Protocol semantics

An output at i takes a local input b(i), an ordered inbox m and a proposed answer y. A rule is a relation on these four items, including i. It may inspect all of m. A run starts empty. The send rule requires a fresh sender, a local rule step and a routed inbox containing only entries already published. The log stores the newest output first. A message can be delayed, repeated or reordered. A rule cannot inspect the log, infer absence from time, piggyback another bit or observe another owner's input.

`Correct` tests every published answer in every finite run. `Complete` asks only that for each b and each finite demand, some run supplies it. A system that always waits satisfies the first condition alone.

For an inbox m, define the following set of compatible inputs.

```text
B(i,x,m) = { b | b(i) = x and for every (j,v) in m, F(b)(j) = v }
decideBy(F,i,x,m,y)  iff  for every b in B(i,x,m), F(b)(i) = y
```

This is a semantic rule. Deciding this quantification in general can require an oracle. On every honest run the real input belongs to B. An impossible inbox may vacuously justify both answers.

## Realizability theorem

On ranked wires there exists a correct complete rule **if and only if** each input and owner has some finite routed inbox of true replies determining that owner's answer. The determining inbox may depend on the input.

1. `restrictRank` erases all sends at or above a threshold without invalidating any surviving send. Its inbox necessarily came from still lower ranks.
2. `replay` fixes any alternative input consistent with the local evidence. Obtain a run covering the finite list of observed senders under that alternative. Restrict it below i and deliver exactly the original ordered inbox. Even a nondeterministic rule could now produce its original answer. Correctness forces that answer on the alternative input. This argument establishes `necessary` for every allowed routed local action, including a rule that keeps the entire arrival history.
3. `evidence` extracts the inbox of an actual send. In reverse, `safe` uses induction on the real log. `progress` recursively supplies the finitely many lower-ranked witnesses from any existing prefix, leaving previous sends intact. `together` handles finite demands. `synthesis` closes both implications.

The canonical rule permits every answer justified by the available evidence. This is a statement about information in a given inbox. It does not bound the latency of a channel or compare different message alphabets.

## Service and trust

`eventual` concerns increasing logs, each justified by a run. For every rule instance whose finite supporting messages have all been published and stay available, `Served` requires eventual service of that owner. It includes message delivery and scheduling. Take the maximum service time of a decision's finite predecessors and induct on rank. Every owner eventually answers, even if no instant has all the answers. Loss, hostile identities, resets, suppression after publication and timing guarantees need separate arguments.

The module uses the pinned Lean 4.35.0 project, imports `Proof.Vane` for set and edge types and introduces no dependency. `lake build Proof.Audit` checks the required declarations and their transitive axioms. The rule in this module is a semantic specification for a compiler. A particular instruction selection, parser or host is outside this proof.
