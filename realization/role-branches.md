# Compiling a change into branches

A referee may start a round when both tables in any pair vote yes. If the first table has yet to vote, asking its partner cannot establish that pair's approval. From the installed room and the two versions of the referee, Koto derives which table to ask next.

Run this [six-table example](../examples/lobby/README.md#which-tables-does-the-installer-need-to-ask) from the repository root.

```sh
cd examples/lobby
koto link -timeout 20m -replace referee/change.json pairs.json
```

The request adds `"branches": true` to a [derived guard](role-guards.md). Both forms check the same open contract. Choose branches to execute the condition directly. Leave out `branches` to get clauses and the minimum set of participants needed to decide from current counts. A request for branches requires `"derive": true` and cannot name a disclosure policy.

## Reading the program

In the JSON envelope, `decision.format` is `koto/role-branches/1`. Start at `entry`. Addresses 0 and 1 mean wait and pass, respectively. For any other address $j$, read `rows[j-2]`. Follow `yes` if the participant named by `role` has committed at least `position` actions. Otherwise follow `no`. Both targets have smaller addresses.

In the example, table 1 is tested first. Its third commitment sends its vote. At that point the installer needs table 2's count. With an earlier count the installer goes straight to table 3.

Only a pass licenses the conditional address `on_pass_pc`. A wait means the available reports do not justify the change. A null `on_pass_pc` means that even complete progress at this hold cannot justify it. The separate `accepted` and `resume_pc` fields refer to the specific snapshot in the input. A rejected snapshot includes a distinguishing experiment in `counterexample`.

Match the old installation, its routes and capacities, the candidate digest and the held position before using a decision. Preserve the exclusive hold and the original owner of each outstanding operation. A branch neither receives a message nor transfers a resource.

## When reports arrive late

An installer can take a `no` edge whenever a report is missing, even if the event has already happened. Every `yes` edge must have authentic evidence from this execution that is still valid at installation. A role can report different counts on different visits. No simultaneous read of all participants is needed.

Fix any vector $x$ that bounds the positive reports from above. There is a passing path justified by those thresholds at $x$ exactly when direct evaluation on $x$ passes. In particular, any successful path is sound at the actual held cut. An installer that skips an available report can miss an opportunity to change roles. It can try again while the same hold remains valid. The proof uses the fact that the source formula contains only positive tests. [Path semantics](../Proof/RoleBranches.lean)

## Why a local choice survives incomplete reports

Write $r$ for the held role and $p$ for its committed word. Let $h$ be the greatest reachable vector of commitment counts at this hold. For reports $l \le h$, define

$$
C(l)=\{x\mid x\text{ reachable},\quad x_r=|p|,\quad l\le x\le h\}.
$$

The reports need not describe a reachable cut. A report of a receive can imply a send that nobody reported. A send on a full channel can likewise imply an earlier receive. In this finite room a stopped reference execution fixes every role's word. On an initially empty route of capacity $c$, the prefixes must satisfy $R \le S \le R+c$, where $S$ and $R$ count sends and receives. Taking the shorter prefix at every participant takes the minimum of each count. Both bounds survive. By the FIFO cut characterization the resulting vector is reachable.

Thus $C(l)$ has a least element $m$. Every increasing predicate holds throughout $C(l)$ exactly when it holds at $m$. In particular, for any family of increasing alternatives $A_i$,

$$
(\forall x\in C(l),\ \exists i,\ A_i(x))
\iff
(\exists i,\ \forall x\in C(l),\ A_i(x)).
$$

Choose an alternative at $m$ and reuse it at every larger cut. Conversely, if the implication holds for every such family, take the possible cuts themselves as indices and $A_i(x)=(i\le x)$. The common index must be a least cut. This explains the restriction on observations. Knowing only that *one of two senders* has progressed could leave $(1,0)$ and $(0,1)$ possible but exclude $(0,0)$. Neither sender would then be a common witness. [Least cut and converse](../Proof/LeastCut.lean)

## From residuals to tests

The local language has constants, thresholds $x_i\ge k$, conjunction and disjunction. The compiler first compares two residual endpoints. Their current offers or returns and source states must agree. For each offered port, one of two facts must hold.

1. A known FIFO head rules out this input.
2. Both machines agree after trying the port and removing any consumed head. A step available on only one side distinguishes the machines.

At fixed past, a sender's progress can only extend its known prefix. Even after hypothetical reads, a conflicting head therefore becomes known at a single sender threshold, or never becomes known. This gives an increasing formula for agreement after **every** admissible future port sequence. [Local comparison](../Proof/RoleComparison.lean)

Next, for a positive threshold $x_i\ge k$, cap participant $i$ at $k-1$ and retain the ceiling $h$ elsewhere. Let $b$ be the greatest reachable vector under these limits. It may fall short of the hold. Let $f$ have value $|p|$ at $r$ and zero elsewhere. The test on reports is

$$
\max(f,l)\not\le b .
$$

If the inequality fails, $b$ itself is a compatible execution missing the event. If it holds, every compatible execution contains the event. This test can use a report from a different participant. The linker supplies one capped run per pending send. Lean checks the runs needed by the formula. Evaluating each compiled atom gives its value at the **same** least cut, so the compiler can keep conjunction and disjunction intact. [Compilation](../Proof/RoleFormula.lean) · [Generated certificate](../internal/link/branches.lean.txt)

## Cost and scope

The compiler simplifies the formula before lowering it. For example, $(A\lor C)\land(B\lor C)$ becomes $(A\land B)\lor C$. The resulting program stores one row per remaining threshold occurrence. It performs exactly the same ordered count reads and comparisons as direct short-circuit evaluation of that simplified formula, including repeated tests. [Execution and cost](../Proof/RoleBranches.lean)

For $k$ independent pairs the rule $\bigvee_i(a_i\land b_i)$ has a program of $2k$ rows. Every exact program in this branch language needs at least that many rows, since any one participant can determine the outcome. Every equivalent conjunction of disjunctions of individual thresholds needs at least $2^k$ clauses. Consider all reports with exactly one positive member per pair. Each fails a clause. Two distinct reports cannot fail the same clause because their pointwise maximum wins. [Both lower bounds](../Proof/RolePairs.lean)

These bounds concern the representation of the decision. Comparing two large endpoint trees can still be expensive. The proof counts neither compilation work nor bytes, CPU time, report transport or host memory. A successful guard uses the same [installation and capacity theorems](role-guards.md#composition-and-cost) as the clause form.
