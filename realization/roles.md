# Recurring roles

A recurring role describes one participant across turns. Each turn starts in a named state with immutable arguments. The participant follows the declared sequence of sends and receives, then either provides the arguments for its next turn or closes the session and releases its resources. The sequence must contain at least one action. The host can suspend the role between actions.

## Carry a decision into the next turn

The [keeper](../examples/penalty-kick/series/keeper.koto) starts by diving right. After a goal the keeper switches sides. After a save the keeper stays on the same side.

```text
role Keeper {
  session !Bool.?Bool.repeat;
  start Dive(false);
  state Dive(left: Bool) {
    send left;
    recv Bool as goal;
    become Dive(select(goal, !left, left));
  }
}
```

`Dive(false)` starts the keeper on the right. Each turn sends the chosen side and receives the verdict. At `become`, the keeper flips `left` if `goal` is true and keeps it otherwise.

There are two possible sides and two pending actions per side. Koto compiles the keeper to four instructions. The program counter records both the side and the action, so the host needs no loop counter, argument copy or runtime role object. The host still performs the sends and receives.

From the repository root, check the keeper alone, then link the three roles.

```sh
series=examples/penalty-kick/series
koto check -json "$series/keeper.koto"
koto link -repeat "$series/series.json"
```

The [striker](../examples/penalty-kick/series/striker.koto) changes sides after a save. The [referee](../examples/penalty-kick/series/referee.koto) sends the same verdict to both players. Each entry in `period` contains one kick's four messages.

| Kick | Shot | Dive | Both players receive |
| --- | --- | --- | --- |
| 1 | Left | Right | Goal |
| 2 | Left | Left | Save |
| 3 | Right | Left | Goal |
| 4 | Right | Right | Save |

The empty `prefix` means the cycle starts with the first kick. After the fourth, the referee, striker and keeper are back at `cycle_entry`, the three instruction addresses `[0, 0, 0]`.

To use the keeper in a browser, export its graph, check it against the source and generate TypeScript in a temporary directory.

```sh
out=$(mktemp -d)
koto ir -o "$out/keeper.kir" "$series/keeper.koto"
koto ir -check -o "$out/keeper.kir" "$series/keeper.koto"
koto target -o "$out/keeper.ts" "$out/keeper.kir"
```

With Node.js and `koto` on the path, run `node examples/penalty-kick/series/play.mjs` from the repository root. The [driver](../examples/penalty-kick/series/play.mjs) links the same images it compiles to WebAssembly. It plays the four kicks twice with different keepers.

1. Start with a [keeper that remembers the last dive and verdict](../examples/penalty-kick/series/history.koto). While waiting for the third verdict, try switching to the striker. The session word matches, but the future offers differ. Keep the current role, then switch to the compact keeper above. The pending receive moves from address 7 to 3.
2. During the next four kicks, switch to a [keeper that counts goals](../examples/penalty-kick/series/score.koto). Reject a late request bound to the previous implementation. Two goals later, the scoring keeper is at address 4. The compact keeper would be back at 0. Switch back using the checked table.

The players see the same four kicks in both cases. The driver repeats this exercise 50 times, for 400 kicks and 200 live changes.

## Source forms

```text
role    ::= "role" name "{" declaration* "session" transfer+ "repeat" ";"
             "start" call ";" state+ "}"
declaration ::= "type" name "=" (name ("|" name)+ | fields) ";"
              | "fn" name fields ":" type "=" expr ";"
              | "resource" ("buffer" | "fd") name ";"
fields  ::= "(" [name ":" type ("," name ":" type)* [","]] ")"
type    ::= "Bool" | name
transfer ::= ("!" | "?") type "."
state   ::= "state" name fields "{" ["invariant" expr ";"] body "}"
body    ::= "recv" type "as" name ";" body
          | "send" expr ";" body
          | "let" name "=" expr ";" body
          | "if" expr "{" body "}" "else" "{" body "}"
          | "become" call ";"
          | "close" ";" ("release" name ";")* "return" "(" ")" ";"
call    ::= name args
args    ::= "(" [expr ("," expr)* [","]] ")"
expr    ::= andExpr ("||" andExpr)*
andExpr ::= compare ("&&" compare)*
compare ::= unary (("==" | "!=") unary)*
unary   ::= "!" unary | atom ("." name)*
atom    ::= "true" | "false" | name | call | "select" args | "(" expr ")"
```

`koto fmt` parses the draft. Use `koto check` to resolve names, check types and verify each turn. Each `type` introduces a distinct type. `Bool` is the primitive type. A record must have at least one field. Its constructor takes the fields in order. With `type Seat = Red | Blue;` and `type Vote = (who: Seat, ready: Bool);`, the expression `Vote(Red, true).who` has type `Seat`.

Field selection binds most tightly, followed by `!`, then `==` and `!=`, then `&&` and finally `||`. Binary operators associate to the left. Equality and inequality compare values of the same type. `select(test, yes, no)` takes a Boolean and two values of the same type.

Pure functions can use their parameters, constructors and previously declared functions. They have no access to the role's resources or locals. State calls can refer forward. An invariant sees only its state's parameters and pure declarations. Every branch must type check, including arms eliminated by specialization. Koto checks invariant truth on reachable entries, starting with the initial call.

Enums declare \(2^k\) distinct cases for \(k\ge1\). Each case uses the zero-based index in declaration order, most significant bit first. This gives every input pattern a meaning. Records concatenate their fields' bits. One transfer in the source can therefore consume several Boolean host calls. Neither participant may run ahead of a pending bit. The [Beacon example](../examples/beacon/README.md) uses a three-bit event and a two-bit reply.

## Contract

Write \(D_i=(\vec x_i,I_i,b_i)\) for a declaration and \(k=(i,\vec v)\) for a closed entry. Each \(I_i\) is a pure predicate on that state's arguments. The role supplies a start key \(k_0\), an ordered resource context \(\Theta\) and one session word \(w\). The repeated protocol is guarded by \(|w|>0\). State arguments carry data. The role retains the same exclusive resource bindings across every recurrence.

\[
\frac{
  \Gamma\vdash \vec e:\vec T_j \qquad
  I_j(\llbracket\vec e\rrbracket_\rho) \qquad
  w_{\rm remaining}=\epsilon \qquad \Theta'=\Theta
}{
  (\rho,\Theta,\texttt{become}\ j(\vec e))
  \longrightarrow (j,\llbracket\vec e\rrbracket_\rho,\Theta,w)
}
\]

The arguments are evaluated simultaneously. A terminal arm also consumes the whole word. It closes the session, releases the declared resources in order and returns unit. A successful receive selects one continuation. A pending poll keeps the same instruction, including any unsent reply or pending release. The host must keep the physical owner reachable and respect outstanding loans until settlement. An application event such as a disconnect grants no release.

## Checking a cycle

The finite data fragment lowers to Boolean slots. A closed entry expands to a finite tree of sends, receives, and exits. A table \(E\) pairs each discovered key with a target address. Admission checks the start at address zero and every pair in \(E\), including its argument width, invariant and both answers to every receive. A recurring leaf must lead to its exact successor in \(E\). No proof follows an unbounded back edge. Every turn consumes a fixed number of wire actions, independent of how long the session runs.

The [role proof](../Proof/Role.lean) establishes equality of offered operations for every finite sequence of poll outcomes in the normalized source and the target. The state relation at a back edge must reestablish the successor's invariant. This is a safety condition. Fair service, delivery, clock accuracy and settlement of physical loans require host evidence.

The parser, nominal type checking, flattening to Boolean expressions, and correspondence of the generated Lean terms to the input text remain trust assumptions. The target uses the [endpoint ABI](endpoint-ir.md).

The [compiler](../internal/lang/role_graph.go) reserves one address per distinct reachable state and argument tuple, then emits its turn. This canonical layout is part of role image admission. The graph and a single expanded Boolean expression each have a limit of 4,096 nodes. A record holds at most 4,096 bits. Specialization can grow exponentially with the number of received bits. The limits bound accepted output, with additional time and memory required for checking. The number of turns is unrestricted.

A [role check report](../tooling.md#machine-readable-results) counts reachable state entries, graph instructions and wire actions per turn. It lists retained resources and required host methods. Each `wire_fields` entry identifies the zero-based message index (`message`), direction (`send`), field path (`path`), `type`, bit `offset` within the turn, `width` and ordered `cases`. State fields stay local to the role.

`ir`, `target`, `compile` and `verify` accept role source or its image. For a direct Go host, a turn boundary leaves `done` false. Only the terminal arm finishes the machine. The execution trace checker accepts finite endpoints only.

## Replacing a role

For two layouts with the same wire schema and resource bindings, let \(R\) be a relation on their addresses. A pair belongs to the greatest admissible relation when the offers agree and both successful reply choices lead back into \(R\). A pending poll leaves the pair unchanged. A resume row also needs a common arrival from both entries with the same observations. A missing row refuses that cut. The host transfers the control position once and keeps every physical owner reachable. A table cannot recover lost custody.

[Role relocation](../internal/lang/role_change.go) explores pairs of addresses from the two entries. A pair fails if its offers differ now or if some committed reply leads to a pair that already failed. When several new addresses are reachable at one old address, a single safe destination suffices.

[Lean checks](../Proof/RoleChange.lean) both outcomes of every row. A destination has a common arrival and agrees on all future offers. For a `null` row, every common arrival at that address admits a finite sequence of replies that exposes a difference. There might also be no common arrival at all. The proof checks both reply branches and the order of failures. A cycle with no path to a mismatch cannot justify a refusal. This evidence stays in the proof companion.

The frontend compares nominal wire schemas and resource names. The search admits up to 4,096 pairs. Exceeding that limit stops the command without certifying a refusal.

Use `koto relocate -o resume.json old.kir new.kir` to get a destination or `null` per old address. Use `-pc 1 -o change.lean` for a single cut. Both commands also accept role sources. Even if both versions have the same next send, a difference many rounds later can prevent the move. The test compares offers visible through the host ABI. Any stronger observation, such as a private score a later observer may request, must have its own contract.

For example, two histories can leave the keeper facing the same way with different scores. [Changing the scoreboard](role-memory.md) derives how much information to retain when a new observer asks about past play.

### Move to the state reached by this match

After two saves and after two goals the keeper faces the same way. The [score keeper](../examples/penalty-kick/series/score.koto) also remembers the number of goals modulo four. A host that knows only the direction cannot tell which score to restore.

When the replacement is known before play, ask Koto for an exact destination at every poll. From `examples/penalty-kick/series`, run

```sh
koto relocate -history -o history.json keeper.koto score.koto
koto relocate -history -check -o history.json keeper.koto score.koto
```

Both inputs may be sources or checked images. Install the table from entry. Keep the old program counter and one integer tag, initially both zero. At each poll read `history[pc][tag]`. A cell holds three integers in the order `[destination, onFalse, onTrue]`.

- To move now, resume the replacement at `destination`. Keep the same host, outstanding operation and resource bindings. Run one machine.
- If the poll is pending, keep the PC and tag as they are.
- On commitment, advance the old PC normally and replace the tag with `onFalse` or `onTrue` from the cell you read **before** advancing. Use the received bit. For other operations both choices coincide.

The tag is local to the current PC. Each row enumerates the distinct replacement addresses reachable at that old PC. A row of length one needs no extra information. Two cells per row suffice for the score keeper, so the observer needs one extra bit and no event log. The host still supplies storage for the table and updates the tag with the PC. The [driver](../examples/penalty-kick/series/memory.mjs) compares every cut against the replacement running independently on the same replies.

`-history` requires agreement from entry on every input, including both replies to each receive. A mismatch reports a committed path to different offers. Supplying only `-pc` cannot reconstruct the missing tag. Use ordinary relocation when a common arrival and agreement on future offers suffice.

The [certificate](../Proof/RoleHistory.lean) checks the initial pair and all four combinations of commitment and reply at every cell. It also checks a path to each destination and rejects duplicate destinations in a row. Consequently even an encoder that knows the whole match needs at least as many distinct names at that PC. This cost applies to the exact address with arbitrary replies, given the old PC and no other history. The proof paths are omitted from the JSON table.

## Recurring composition

The synchronous linker assigns one peer to each message in the word. For each round, project the proposed rendezvous events onto each participant. Each projection must consume its entire word, in order, at its actual address. Each event carries one bit from exactly one sender to a distinct receiver. A round boundary records the vector of addresses, including all local state selected by the replies.

If a prefix reaches vector \(v\) and a nonempty sequence of complete rounds returns to \(v\), the same sequence is executable any finite number of times. The witness establishes one recurring synchronous schedule. It assumes committed transfers and disjoint host resources. It gives no scheduling guarantee for other interleavings.

`koto link -repeat` uses the [link manifest](linking.md) with one peer slot per typed transfer. The linker infers omitted peers from the named message types and hints, then checks the full paired schemas. Use explicit peers when inference is ambiguous. All members must be recurring roles. A cycle must be found within 4,096 bit transfers. An exit along the selected path, a blocked rendezvous or exhaustion of the search budget prevents admission. The JSON result contains the prefix, period and cycle entry positions. Use `-emit-lean` to inspect the certificate. [Network proof](../Proof/RoleNetwork.lean)

The network certificate checks the normalized per-role graphs, the chosen bit routes and the repeated transfers. The Go reader connects the manifest, peer inference and nominal types to those inputs. The members and their routes stay fixed. Physical time requires a separate contract.

### When everyone sends first

In the [relay](../examples/relay/relay.json), Ada, Bo and Cy each publish a two-bit message before reading from the previous runner. A runner with the baton sets the first bit. The second records its color. [Ada](../examples/relay/anchor.koto) changes the color after each lap. [Bo and Cy](../examples/relay/runner.koto) pass it on. Synchronous linking stops before the first exchange.

One slot on every route also stalls. Each runner fills a queue with the first bit and waits to send the second. Give any one route a second slot and its sender can finish publishing, read the first incoming bit and free a slot for the previous runner.

The [game proof](../examples/relay/testdata/Baton.lean) imports the directed certificate. It checks the runner tables against the rule for passing the baton. At any given turn number exactly one runner announces possession. The proof determines the color and holder on every turn, including after a queue change. It compares messages at corresponding turn numbers, so the players may advance at different speeds.

Run these commands from the repository root.

```sh
koto link -repeat -fifo examples/relay/relay.json
koto link -repeat -placements examples/relay/relay.json
node examples/relay/play.mjs
sh examples/relay/sessions.sh
```

The uniform result (`koto/recurring-fifo/1`) needs two slots per route. Its `turns` give one round of send and receive operations. Each names an actor and peer. The actual role supplies each bit at execution time. The directed result (`koto/recurring-placements/1`) needs only four slots in total. Each row of `minimal_allocations` uses `routes` order and has a matching entry in `schedules`. An empty list of allocations proves that no layout works. In that case there are no schedules. To check another layout, satisfy at least one slot requirement per clause in `requirements`. Route indices start at zero.

These modes accept a fixed group of roles with no reachable exit. The linker matches whole messages in FIFO order on each route, then counts one slot per bit. A sender can pause between fields. A queue bound therefore describes committed bits, independent of the storage a host uses to carry them. The endpoints start at their declared entries with empty queues. A complete run leaves every queue empty.

The [capacity proof](../Proof/RoleFIFO.lean) works for any positive number of turns per player. It replaces bits with unit values for scheduling. One successful schedule can repeat from any valid entries. In the other direction, even a run with overlapping turns can be cut back to each runner's first turn. This keeps the same queue bounds. The proof recovers actual payloads from sender offers and FIFO heads. Every valid prefix within the chosen number of turns has a completion that retains its bits. No shared cycle of private states or barrier between turns is required.

The [WebAssembly driver](../examples/relay/play.mjs) changes Bo's implementation with a bit in flight. It also moves a slot from Ada's queue to Bo's after Bo reads the first bit. The [resize proof](../Proof/RoleResize.lean) requires a feasible new layout and enough space for every currently queued bit. Earlier occupancy may have exceeded the new limit. Preserve the current queue contents and role positions at a consistent cut. If every player is within the first `k` turns, the certificate's `lasting` theorem gives an exact test. Once the current bits fit, the new layout can finish turn `k+1` for everyone exactly when it admits one turn from empty. This holds even if the players overlap turns. In the [relay](../examples/relay/testdata/Baton.lean), one slot per route can drain the three remaining reads of turn one. Keeping those widths makes turn two impossible. Which sends would block can change, and eventual service still depends on the host.

The [Go driver](../examples/relay/sessions.sh) compiles both roles against a [session host](../examples/relay/testdata/host.go) using the lobby's vendored dependencies. The host admits bits up to each logical limit. It counts commits with `tempo` and drives `sess` operations through `kont` and `takt`. A blocked poll leaves the role at the same instruction. The [race test](../examples/relay/testdata/play_test.go) checks the owner and color at every send and receive.

### When a player pauses

Ada marks the next gate on a course. She sends its direction to Cy, the judge, then to Bo. Bo tells Cy which gate he took last turn before he reads the next one. Cy compares Bo's answer with Ada's previous signal. Each role knows only its own part of the exchange. [Scout](../examples/relay/scout.koto) · [Echo](../examples/relay/echo.koto) · [Judge](../examples/relay/judge.koto)

Suppose Cy stops reading. Four slots are available across three routes. After one turn by Ada and Bo, each has a bit waiting for Cy. Both can send again. If Bo takes the spare slot, he waits for Ada, who cannot send to Cy. If Ada takes it, she can still send to Bo. One choice ends play after five commits, the other after six.

```sh
koto link -repeat -pool examples/relay/pause.json examples/relay/gates.json
koto link -repeat -pool examples/relay/play.json examples/relay/gates.json
sh examples/relay/sessions.sh
```

The [first input](../examples/relay/pause.json) names the total number of bit slots, an ordered history of committed actors from empty queues and the actors to pause **after** the history. A pending poll contributes nothing to the history. Each directed queue reserves one slot. Other slots move at commit boundaries. The queues with depths d fit when `sum(max(1, d)) <= slots`. Serialize the capacity check and commit. A receive requires a bit and a send must leave the queues within budget. The roles and wiring have the same restrictions as the recurring FIFO link.

The result (`koto/pool-result/1`) starts at `cuts[0]` after the history. Its `phase` and `moves` use participant order, its `depth` uses route order. All indices start at zero. The phase selects the next bit of a player's turn, including the field within a message. Each available move gives the next cut and whether it preserves the best remaining number of commits across all players. An unavailable move is `null`. At a cut with `remaining: null`, arbitrarily long continuations exist.

A host can keep the cut index and admit any available `optimal` move. Koto also checks how much a player must observe to make that decision locally. After checking availability, use the player's phase and the current depth of **its next queue**, capped at `threshold`. Permit a move unless its `(actor, phase, capped depth)` occurs in `withhold`.

| Slots while Cy pauses | Best commits | Least threshold | What the host withholds |
|---|---|---|---|
| 3 | 4 | 0 | Nothing |
| 4 | 6 | 1 | Bo's send when his queue to Cy already holds a bit |
| 5 | 8 | 2 | Ada's send to Cy when that queue already holds two bits |

To see why Bo has to wait, inspect the certificate for the four-slot game.

```sh
koto link -repeat -pool examples/relay/pause.json -emit-lean examples/relay/gates.json
```

The entry `(8,1,0,1)` in `reasons` pairs cut 8 with Bo's local key. Bo is actor 1, at phase 0, with one bit queued for Cy. Look up `cuts[8]` in the JSON result. Two commits are still possible. Bo's send would take play straight to cut 10, where nobody can move. Ada can still send twice if she goes first. A rule that sees only Bo's key has to withhold his send wherever that key occurs. Bo can apply it without knowing the cut number.

An empty `withhold` erases the extra admission test. At threshold zero, the test can be specialized by local phase. A positive threshold comes with an `obstruction` cut for the next smaller threshold. A `null` threshold means that even the exact depth of that queue cannot decide safely at every cut. Use the graph in that case. The bound applies to one fixed rule per player with these observations and no private history. It covers every reachable cut, even after earlier decisions that the rule would have rejected.

#### Installing a local plan

A host can discard the graph. Ask for the rules in wire order.

```sh
koto link -repeat -pool examples/relay/pause.json -local examples/relay/gates.json
```

In `koto/pool-local/1`, `plan.roles` follows `participants` and `plan.depth` follows `routes`. Each role starts at its recorded `phase`. For example, Bo's first instruction is

```json
{"route": 2, "send": true, "withhold": [1]}
```

Route 2 runs from Bo to Cy. With `plan.threshold` equal to one, this instruction lets Bo send only when the queue is empty.

1. Match the participants, sources and directed queues to the live game. Check the starting phases and depths. Keep the machines and queued bits. `plan.remaining` describes progress from this starting point.
2. Skip a paused role. Select `steps[phase]` and read the **current** depth of its route. Withhold the move if `min(plan.threshold, depth)` occurs in the instruction's `withhold` list.
3. Check availability under `plan.slots` and commit the bit as one serialized operation with the admission check. A successful send or receive advances just this role's phase modulo its step count. A pending poll changes nothing.

The linker checks the same certificate for both outputs. If even exact queue depth is insufficient, `-local` fails without emitting a plan. Omit it to inspect the obstruction. In some cases a single extra comparison supplies the missing information.

#### Accounting for spare slots

A player needs the depth of its own queue for admission. The worker also needs to know whether a send can use a shared slot. At installation compute `free = plan.slots - sum(max(1, d) for d in plan.depth)`. After that, only the selected queue can change the count.

| Attempt | Available when | Change to `free` on commit |
|---|---|---|
| Send to an empty queue | Always, using its reservation | None |
| Send to a nonempty queue | `free > 0` | Subtract one |
| Receive the last bit | The queue holds one bit | None |
| Receive from a longer queue | The queue holds at least two bits | Add one |

An empty queue cannot supply a bit. Availability still depends on the role being active and the plan permitting the move. Keep the count unchanged on a refusal or pending poll. For example, when Cy takes the first of two bits from Ada, the freed slot is available to any sender. Taking the last bit leaves Ada's reservation in place.

The [second input](../examples/relay/play.json) resumes Cy with four bits still in flight. The [Go example](../examples/relay/testdata/pool_test.go) changes the admission rule in place and keeps all three machines and queues. The host must keep the original owners and preserve the bit order. The proof counts commits. It gives no deadline, service guarantee for an individual player or bound on pending polls. The finite search can grow with the product of the phase and queue ranges. [Certificate and proof boundaries](../correspondence.md#recurring-roles)

#### When one queue is insufficient

In [Detour](../examples/relay/detour/link.json), Ada sends one mark directly to Cy and two to Bo. Bo forwards the previous pair to Cy before reading the new pair. Cy pauses with five slots shared across the three queues. Try to derive a local plan.

```sh
cd examples/relay/detour
koto link -repeat -pool pause.json -local link.json
```

This command fails as expected. At phase zero, Ada sees one mark in her queue to Cy in both situations below. The best next move differs.

| Cut | Ada to Cy | Ada to Bo | Bo to Cy | What Ada should do |
| --- | ---: | ---: | ---: | --- |
| 6 | 1 | 2 | 0 | Wait for Bo. Sending now leaves only one more commit. |
| 17 | 1 | 0 | 2 | Send. Letting Bo go first ends play one commit early. |

Koto suggests one extra check. Start with the full report's `withhold` list. At phase zero with one mark queued to Cy, allow Ada to send if her queue to Bo is empty. Keep Bo's refusal and all availability checks. Read both depths and commit in the same serialized decision. Cy can stay paused for nine commits. The [Go host](../examples/relay/testdata/detour_test.go) then resumes Cy and drains both rounds without replacing a machine.

Run the first command below to see every cut. The second prints the checked certificate.

```sh
koto link -repeat -pool pause.json link.json
koto link -repeat -pool pause.json -emit-lean link.json
```

The `thresholds` theorem covers a single question at that one local key. For the test `depth(Ada to Bo) < t`, precisely `t = 1` and `t = 2` suffice. At any other threshold even a different policy using the same observations cannot preserve progress.

Koto first looks for one decision that a player can make by checking another queue it sends to or receives from. It also tries the worker's count of spare slots. If neither works at one decision, Koto checks whether the worker can use a single comparison across decisions. The worker can inspect a queue that neither player owns.

#### One comparison for several players

In [Finals](../examples/relay/finals/link.json), Clock sends each new mark to two teams. Pair reports two bits to the scoreboard, Trio three. The scoreboard pauses while the other players share six slots.

```sh
cd examples/relay/finals
koto link -repeat -pool pause.json -local link.json
```

This request fails. Clock and Trio each have one bit in their next queue, and neither sees Pair's queue to Board. Sending one more mark from Pair changes who must go first.

| Cut | Pair to Board | Only move that preserves progress | Commits left |
| ---: | ---: | --- | ---: |
| 27 | 1 | Trio sends its second bit | 5 |
| 38 | 2 | Clock sends its next mark to Trio | 2 |

The diagnostic gives the worker one question. Does Pair have fewer than two bits queued to Board? Start with the full report's `withhold` list. At next depth one, allow Trio at phase one if the answer is yes, or Clock at phase zero if the answer is no. Keep Pair's refusals and the physical availability checks. The worker can test the queue at these two decisions without giving either player access to its contents.

```sh
koto link -repeat -pool pause.json link.json
koto link -repeat -pool pause.json -emit-lean link.json
```

The certificate proves that two is the only working threshold for this queue.

#### Adding a seventh slot

One more slot lets the players commit eleven times instead of ten. It also changes the information they need. Keep all four roles and run the linker with [seven slots](../examples/relay/finals/seven.json).

```sh
koto link -repeat -pool seven.json -local link.json
koto link -repeat -pool seven.json -emit-lean link.json
```

The local request still fails. The diagnostic asks the worker whether **Pair to Board and Clock to Trio hold fewer than four bits in total**. The answer gives every player the same bit. Start with the seven-slot `withhold` list and make only these exceptions.

| Answer | Allow | Phase | Next queue depth |
| --- | --- | ---: | ---: |
| Yes | Trio | 1 | 1 |
| No | Clock | 0 | 1 |
| No | Pair | 0 | 2 |

Why count both queues? At cut 39 they hold two bits and one bit. Trio must move first. Another send by Pair gives cut 54, where Clock must move first. At cut 73 both queues hold two bits. Pair must move first even though every player is in the same phase as at cut 39. Reusing the six-slot exceptions would let Clock move at cut 39 and shorten the pause. That cut matters when installing a policy mid-round, even if the policy never visits it from the start.

For this budget, `requiresTwo` rules out using the exact spare count or any one fixed queue depth as the only extra input. The proof even allows a different function of that input at each decision. The `thresholds` theorem shows that four is the only working threshold for the selected sum. The search tries pairs in route order after individual comparisons fail. Koto gives the stronger lower bound only when it can rule out each exact reading too.

The [Go host](../examples/relay/testdata/finals_test.go) already knows Pair's next depth is two when its exception applies. It just checks whether Clock has at least two bits queued to Trio. Likewise, Clock checks whether Pair has at least three bits queued to Board. Only Trio needs both extra depths. Run `sh examples/relay/sessions.sh` from the distribution root to play both budgets, resume Board and check the marks.

The host must read the comparison and commit as one serialized decision. A cached answer can be wrong after a single send. If the host cannot do this or Koto finds no comparison, the full graph shows which moves preserve progress.

### Changing implementations during play

Run `koto link -repeat -emit-lean series.json` in the series directory. The certificate includes a theorem for each participant. For example, `Member2.live` covers the keeper over any finite number of periods. The [projection](../Proof/RoleNetwork.lean) gives the keeper its own sequence of committed polls and expected offers. The receive bit is the delivered value. A send uses `false` for its unused reply bit.

Between those commitments the host may retry a pending action or request a change using an [ordinary relocation table](#replacing-a-role). In the [model](../Proof/RoleLive.lean), `Live.Update.ofCheck` consumes the table's `certified` proof. A request for a different current graph or a missing destination leaves the cursor in place. An accepted change transfers control without polling. Keep the wiring, resource owners and pending I/O intact.

Each participant can make these choices independently. Every poll still offers the operation of the original role, and the committed offers follow the shared schedule. The implementation may take longer to repeat its private state. Use [history tracking](#move-to-the-state-reached-by-this-match) if that state is part of the application contract.
