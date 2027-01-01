# Recovering a pending effect from local evidence

[Realization](INDEX.md) · [Local equations](../examples/CutLocal.lean) · [Interleaving](../examples/CutProduct.lean) · [Scripts](../examples/CutSchedule.lean) · [Audit](../examples/cut-check.lean)

A client is waiting for an exchange. The writer disappears before its reply. The memory word might even have stayed equal to its old value. Which facts must survive, where could they have been written, and could the writer have known them at the time?

## Judgment

    Γ | Θ ⊢ resume i : need(x) | Δ ▷ Θ′
      ; χ ; Σ = none ; Μ ; Φ ; Π

This is a semantic fragment. It introduces no parser forms. Γ supplies a graph of cuts X, which can include full histories. Θ fixes the installation, pending result and local permissions. A step from x to y licenses changes at W(x,y). A writer of field a receives a local input p(a,x,y) and the old evidence on its grant G(a). Δ gives survivor i a side observation o(i,x) and a read grant R(i) at its live cuts. Θ′ contains the required residual and any returns. χ charges source writes. Μ fixes one type L(a) per evidence field. Φ permits replacement at a live cut with the invocation pinned. Π requires the same demand d(x) at every permitted recovery. Specify d using the client's actual observations. Equating two residuals requires a separate justification about their continuations.

A history labels the analysis. An installed writer takes only p and G. Place facts such as the old payload in p only if the operation actually gets them. Initialization supplies the initial labeling. Model a constrained initializer with an explicit incoming edge and local input. This distinction matters when the graph has disconnected components.

## Two tests on the same labeling

In [CutEvidence](../examples/CutEvidence.lean), a labeling f assigns f(x,a) in L(a). Every edge missing write authority at a forces f(x,a) = f(y,a). Two live cuts clash for i when their side observations agree and their demands differ. Decoding is possible exactly when each clash differs at some readable a. One direction follows by giving a decoder equal inputs. For the other, choose one preimage of each attainable observation. All its preimages have the same demand.

Each field is constant on the undirected components of edges that cannot write that field. The theorem `coloring` assigns one color per such component. Different fields may witness different clashes. This criterion alone gives a representation. To **maintain** it, require one further condition.

    x → y and u → v both write a
    p(a,x,y) = p(a,u,v)       f(x,b) = f(u,b) for every b in G(a)
    ─────────────────────────────────────────────────────────────
                         f(y,a) = f(v,a)

`CutLocal.writer` proves this condition equivalent to existence of the local emission function. `test` conjoins it with framing and separation. Colors must pass the implication again after any compression. Merging colors may create a new premise at a different field.

## The least forced equality

With unrestricted evidence types there is an exact obstruction. Start at each field with the equations of the unwritable edges. Close under symmetry, transitivity, reflexivity and the rule above, reading every equality as already forced. The rule can have infinitely many premises. Use inductive derivations instead of assuming that finitely many saturation rounds suffice.

**Principal criterion.** There exists an installation iff every clash has a permitted field whose endpoints escape this closure. Every solution respects every derived equation by induction. Conversely, give each cut its entire equivalence class at each field. Equality of these labels is precisely the derived relation. The last rule supplies the local function and the clash test supplies a decoder. This is a classical existence result for unrestricted domains. It makes no computability or finite memory claim.

For example, a writer can see the same invocation on two branches, with no old input. Giving each branch a separate final color satisfies the frame test if both edges permit the write. It violates the rule. More space alone cannot make the final colors different. A branch observation or a grant distinguishing the predecessors can change the answer.

## Composition and the executable case

`CutProduct.install` combines solutions by disjoint union of the fields. One component steps at a time. Both client observations and demands pair, and each writer keeps its own grant and local input. The converse in `compositional` assumes weak connectivity in each graph, a live cut on each side, and that writes advance the cut. Freeze a live neighbor. Its fields cannot distinguish any two cuts of the moving side because they are constant along every undirected path. Project the remaining evidence. Without connectivity a neighbor could encode the initial component. A visible write with unchanged payload still advances a history cut.

In `CutSchedule` a script gives only an address per action, all prefixes are recoverable and the demanded residual identifies the prefix. The writer sees the old tags, with no private instruction input. Local change and injectivity are necessary and sufficient. Injectivity itself determines the instruction. `separate` specializes the composition law without extra premises. At one bit per field, every step must toggle. The only freedom is the initial vector. Thus a solution exists exactly when every prefix parity vector is different. A repeated address twice in succession defeats that budget even if many unrelated bits are available.

The [service contract](service-handoff.md) bounds how many activations a changing implementation needs. This fragment asks what survives *within* an activation. Counting successful effects does not bound time between effects or establish that a replacement ever gets scheduled.
