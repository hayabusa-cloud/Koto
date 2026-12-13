# What can change after a roster is saved?

A lobby needs four ready tables to start. The host might later replace a table with one from another roster. It can save the result of today's vote in one bit. Tomorrow that bit may answer the wrong question.

Suppose the first three tables are unavailable. Whether the last table is ready makes no difference, even after replacing any two of the first three. Replace all three with ready tables and the last vote decides the game. This is the only pair of rosters the host can merge if it promises to support any two of those positions.

| What the host promises | Distinguishable cases |
|---|---:|
| Answer immediately | 2 |
| Choose two movable positions in advance | 8 |
| Save first, then choose any two | 15 |
| Allow all three without asking again | 16 |
| Start from the 15 reports and track exactly when to ask again | 24 |

The last row counts states **after** exchanges. The first four count initial reports. Fifteen and sixteen both take four bits in a fixed-width encoding. The distinction matters when a vote is unavailable or a participant wants to keep it private. These counts imply no secrecy guarantee.

## Deriving a report from the allowed exchanges

Let `x` assign a value to every position, and let `f(x)` be the observation that must survive. A cut `m` selects positions from two rosters. A menu `P` lists the cuts a host may use, in either direction, any number of times. All combinations of input values are possible. The host knows the menu when it executes a plan. It may have to save its reports earlier.

```text
mix(m,x,y)[j] = if m(j) then x[j] else y[j]
cell(P,i)     = {j | ∀ m ∈ P, m(j) = m(i)}
row(P,x,i)[z] = f(mix(cell(P,i),x,z))
```

A cell consists of positions that always travel together. Two input rosters may share a report exactly when their rows agree at every position, for every partner `z`. To test a cell, keep the side containing `i` at each cut, using the same partner for every discarded position. This isolates the cell. Conversely each exchange selects the entire row for a position from one parent. Replacing cells one at a time shows that equality of all rows also preserves the current answer. The argument gives a congruence for every tree of exchanges.

The number of exchanges needed to expose a mistake is bounded. If a report loses information, some experiment detects the loss within one use of each listed cut. More precisely the shortest failing depth is the size of a smallest unsupported subset. A failure at depth zero already changes today's observation. [Proofs of sufficiency, composition and the depth bound](../Proof/ReportExchange.lean)

For finite enumerated domains, assign equal rows equal labels. With a plan fixed, trace each output position through the cuts to its source leaf at compile time.

```text
label(eval(plan, rooms), i) = label(rooms[origin(plan,i)], i)
```

`ReportExchange.direct` justifies one source-label read per output position, the same as direct selection over the same stored labels. There is no need to evaluate a response row or materialize any intermediate roster at run time. Enumerating rows, specializing a plan, moving labels across a network and decoding the final decision have their own costs. This equality gives no timing or allocation bound.

## When the inputs are correlated

Suppose the first two positions describe one reservation. Exactly one player holds it. The third position is a ready signal. Taking one player's claim from each of two legal rooms could produce two holders or none. Moving the pair together preserves the invariant.

The [support example](../examples/exchange-support.lean) takes a list of legal inputs and candidate cuts. It retains a cut precisely when every pair of legal partners produces a legal result. For finitely many positions and nonempty support, a menu passes precisely when every tuple assembled from legal projections on its cells is legal. Positions inside one cell may be correlated.

Once this check passes, the row comparison and the same depth bound hold using **only legal partners**. The proof builds a legal tuple by choosing one donor for each cell. `direct_reads` compiles a list of requested output positions to source addresses. Its evaluator returns the correct labels and counts exactly one read per request, including repetitions, for any representation of the legal rows.

Legality and information are separate checks. Combining two menus that preserve legality still preserves legality. A report adequate for each menu separately can lose a distinction needed by the union. A failed legality test excludes unconditional exchanges between arbitrary partners. A guard might still admit particular pairs.

## Saving before the choice

For unanimity, write `P` for the positions that may be replaced individually. Keep one table fixed. A sufficient report records the unavailable positions within `P` and whether **all** tables outside `P` are ready. A partner ready everywhere else can test each field.

Now the choice comes later. Let `D` be a nonempty family of allowed menus closed under taking subsets. Let `M` contain the individually movable positions and let `k = |M|`. Save just two fields.

- `S` is the subset of `M` that is unavailable.
- `b` says some allowed menu leaves every table outside it ready.

For any chosen `P ∈ D`, the missing positions in it are `S ∩ P`. The remaining tables are all ready exactly when `b` holds and `S ⊆ P`. Every sufficient report must determine both fields. The single-position menus determine `S`, and the outside answers for all menus determine `b`.

This construction realizes **exactly** the requested family. For a forbidden menu, mark exactly the positions it names unavailable and vary the fixed table. The two archives coincide. Replacing every position in that menu with a ready donor separates their answers. In particular, two individually supported choices need not be safe to combine.

For finite inputs every subset `S ⊆ M` occurs with a false flag. It also occurs with a true flag exactly when `S ∈ D`. Counting the image gives the minimum number of distinct reports

```text
2^k + |D|.
```

Count each menu once, including the empty menu. In the example `D` consists of the seven proper subsets of three positions. [Image and minimality proofs](../Proof/ReportMenus.lean) · [The 15-record encoding](../examples/lobby/testdata/views/Menus.lean)

## When the plan changes again

Suppose the host has kept those 15 records and now wants to allow all three positions. A later exchange may need a fresh answer. For each expression, consider every choice of original rosters consistent with its leaf records. An exact evaluator must accept postponement when every such roster is missing a player, refuse when all would start, and ask when both results remain possible.

The evaluator keeps three movable bits and a fixed-table status of ready, absent or unknown. A move copies one bit from its donor and leaves the host's fixed status alone. All 24 states occur. Replacing all movable tables with ready ones reveals the fixed status. Donating any one table to a ready host reveals its bit. Thus any evaluator that composes two states and returns the exact three-way decision must distinguish all 24. Only the state with three ready tables and an unknown fourth requires the owner's vote. [Plan semantics and lower bound](../examples/lobby/testdata/views/Replan.lean)

### The general count

For a finite set of `k` individually movable positions, combine the permanently fixed positions into one absence bit. After saving the least report for `D`, allow arbitrary exchanges of these `k` positions. The [closure proof](../examples/replanning.lean) gives the following count by characterizing and separating the reachable states.

| Initial promise | States for exact answers after arbitrary exchanges |
|---|---:|
| Every subset is permitted | `2 · 2^k` |
| At least one subset is forbidden | `3 · 2^k` |

When `S ∈ D`, the report tells whether the fixed group is ready. Otherwise either answer is possible. A single forbidden subset therefore suffices to introduce uncertainty. Keep that fixed group and replace every movable position. This reaches **every** movable pattern with the fixed group still unknown. Starting with the empty set of absent movable tables reaches the same patterns with either known answer. The two tests above distinguish all of them.

This counts states for exact three-way answers before querying. A host that can store the full input from the outset may prefer it. The cost of asking a distributed group for its joint vote depends on where the inputs reside.

### At the referee

The [lobby replay](../examples/lobby/README.md#replanning-a-round) forms each new roster before the round. It can change the referee while votes are queued. The proof requires the pending votes to match that roster, the original referee to be at entry, and the queue capacity conditions to hold. The host supplies authentic observations and exclusive access to the port. Reports carry no authority over a session.

With capacities unchanged, [Regions.known_iff](../examples/lobby/testdata/views/reports.lean) gives the precise condition for deciding from the plan alone. The planner returns a definite answer exactly when every compatible room agrees on whether the replacement preserves the contract. For each possible roster the proof constructs a reachable room with one slot per queue. If two rosters disagree, they witness why the host needs a separate vote. Without it the original referee stays in place and reads the queued votes itself.

[Regional reports](retained-reports.md) · [Related results](../refs/reports.md#repeated-exchanges)
