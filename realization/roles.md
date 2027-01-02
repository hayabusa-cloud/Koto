# Recurring roles

A recurring role describes one participant across turns. Each turn starts in a named state with immutable arguments. The participant follows the declared sequence of sends and receives, then either provides the arguments for its next turn or closes the session and releases its resources. The sequence must contain at least one action. The host can suspend the role between actions.

[Check a service](#check-a-service) · [Write a role](#source-forms) · [Check a cycle](#checking-a-cycle) · [Replace a role](#replacing-a-role) · [Link recurring roles](#recurring-composition) · [Handle a pause](#when-a-player-pauses)

## Check a service

Suppose a player finds a key before a dungeon opens. A denial should leave the player holding the key. The next visit can spend it. Save the following role as `dungeon.koto`.

```text
role Gate {
  type Visit = (foundKey: Bool, mayEnter: Bool);
  type Turn = (open: Bool, keep: Bool);
  fn decide(ready: Bool, allowed: Bool): Turn = Turn(ready && allowed, ready && !allowed);
  fn enter(held: Bool, v: Visit): Turn = decide(held || v.foundKey, v.mayEnter);
  reduce enter(false, Visit(true, false));
  reduce fn holding(v: Visit): Turn = enter(true, v);
  serve(false, enter) {
    law access(held, v, t) = t.open == ((held || v.foundKey) && v.mayEnter);
    law inventory(held, v, t) = t.keep == ((held || v.foundKey) && !t.open);
  }
}
```

`serve(initial, step)` takes a closed initial value and a pure function of the current state and one input message. Its result is a record with two fields in order. The first is the reply. The second is the next state and must have the initial state's type. Here Koto infers `?Visit.!Bool.repeat`. Only the reply goes on the wire. The host retries a pending action at the same address. The next turn begins when the last reply bit commits.

```sh
koto check dungeon.koto
koto compile dungeon.koto
```

Each law names the state, the input and the **actual result** of the chosen step. These names are local to the law. Koto checks both laws for all eight combinations, including any states unreachable from the initial call. Try replacing the second field of `Turn` in `decide` with `false`. The first failure of `inventory` gives a replayable call, `reduce enter(false, Visit(true, false));`. The faulty decision returns `Turn(false, false)` and loses the key.

The two reductions in the original role produce ordinary Koto expressions and declarations.

```text
Turn(false, true)
fn holding(v: Visit): Turn = Turn(v.mayEnter, !v.mayEnter);
```

`reduce fn` binds the resulting function for later declarations. Koto reads the printed expression back and Lean checks equality on every argument. Once the player holds a key, the decision no longer depends on `foundKey`. The role still receives that field. Reductions run only on pure data. Neither the laws nor the example calls add instructions to the graph.

For a larger example, suppose a match has 16 seats. A helper chooses between two seats when a round is active. Specializing the helper to an active round leaves a single choice.

```text
type Seat = A | B | C | D | E | F | G | H | I | J | K | L | M | N | O | P;
fn pick(a: Seat, b: Seat, left: Bool, active: Bool): Seat = select(active && left, a, b);
reduce fn winner(a: Seat, b: Seat, left: Bool): Seat = pick(a, b, left, true);
```

Insert these declarations before `serve` in the gate example. Koto prints `fn winner(a: Seat, b: Seat, left: Bool): Seat = select(left, a, b);`. The proof covers all 512 combinations of seats and choices.

Lean can check each output bit separately. For instance, the first bit of `winner` reads only `left` and the first bit of each seat. Eight assignments cover those three inputs. Lean checks the other three output bits the same way. If a rewrite reads an extra input, Lean includes that input in the comparison too.

The size of a helper also matters to its callers. A rewrite that mentions an input twice can exceed the expansion limit when a caller supplies a large expression. For each output bit, Koto checks the [node count and the number of uses of each input bit](../Proof/RoleReduction.lean).

A caller can also reveal a comparison. For example, setting `a = x` and `b = !x` in `select(c, a, b)` gives `select(c, x, !x)`. Koto can then test `x` once and choose between `c` and `!c`.

You can also write `select(c, ready(p), !ready(p))` directly. Near the [expression limit](#checking-a-cycle), the negation can force Koto to rearrange comparisons in just the second call. If the expression still exceeds the limit, Koto can share the operand when both calls reduce to the same tree, down to the input slots they read.

If an expansion still exceeds the limit, Koto traces the oversized part back to the helper that produced it. Before restoring a helper's original body, Koto accounts for the arguments that would reappear, including those passed through other helpers. This lets Koto restore an outer comparison while keeping a simplification that eliminates a large argument. The [comparison proof](../examples/penalty-kick/inequality.lean) covers arbitrary arguments.

Sometimes a simplification removes the expression Koto needs to recognize a comparison. If local retries cannot make the caller fit, Koto tries the original function bodies together. If a different expression then exceeds the limit, Koto can keep the simplifications it needs while restoring the helpers used by the first expression.

For example, a [ballot](../internal/lang/role_data_test.go) computes `let live = active(big(bit));` and later sends a decision based on `live`. Reducing `active(x) = x && x` to `x` lets the binding use the large argument once. The send reads a single slot, so Koto can restore a comparison in the send without undoing that reduction. You may see a `reduce fn` declaration printed with its original body. Closed calls still reduce to values.

### Change an implementation

Copy `dungeon.koto` to `revised.koto`. Change the helper or replace it with a different implementation, keeping the same state, input and reply types. The revised service can even omit its law block and end in `serve(false, enter);`.

Both Go implementations define `KotoOffer` and `KotoNext`. Generate the revision in its own directory so you can build both packages together.

```sh
koto check -against dungeon.koto revised.koto
mkdir -p revised
koto compile -against dungeon.koto -o revised/gate.go revised.koto
koto check -against dungeon.koto -target revised/gate.go revised.koto
```

Koto takes the laws and initial state from the reference. It expands any helper used in those laws in the reference's scope. Changing a helper in the candidate cannot weaken an imported obligation. The reference must declare at least one law. The check covers the candidate's own laws as well.

`koto compile` repeats the checks and includes the reference predicates in the generated proof. Its theorem `Required.conforms` relates those predicates to the revised graph `Candidate.code`. The last command replays the proof and checks the saved code without rewriting either file. Supply the same reference when replaying the proof.

You can import both portable proofs into one Lean client. The original exports `main` and `driver_history`. The revision exports `Candidate.replay` and `Candidate.driver_history`. For compact graphs, the proofs about shared addresses live in `Sharing` and `Candidate.Sharing`, respectively.

A client proof that assumes only those laws applies to either implementation from the initial state. The [gate example](../examples/framed/README.md#compile-and-run-the-gate) applies the original proof to a [revised step](../examples/framed/gate/revised.koto) compiled for a different target. Unspecified behavior can differ. For instance, a law about opening the gate alone says nothing about keeping a key. Use [relocation](#replacing-a-role) to check an in-progress change with an outstanding reply.

The finite checker admits up to 4,096 combinations of state and input for a service, or of parameters for a reduced function. The [graph and expression limits](#checking-a-cycle) also apply. For a different message order, multiple states, or retained resource bindings, write the session and states explicitly. The [Go example](../examples/framed/README.md#carry-a-key-between-visits) supplies eligibility from the room at arrival. Its host owns the connection and any buffer still in use.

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

To use the keeper in a browser, stay in the same shell. Export the graph, check it against the source and generate TypeScript in a temporary directory.

```sh
out=$(mktemp -d)
koto ir -o "$out/keeper.kir" "$series/keeper.koto"
koto ir -check -o "$out/keeper.kir" "$series/keeper.koto"
koto compile -o "$out/keeper.ts" "$out/keeper.kir"
```

With Node.js and `koto` on the path, run `node examples/penalty-kick/series/play.mjs` from the repository root. The [driver](../examples/penalty-kick/series/play.mjs) links the same images it compiles to WebAssembly. Each match repeats the four kicks twice.

1. Start with a [keeper that remembers the last dive and verdict](../examples/penalty-kick/series/history.koto). While waiting for the third verdict, try switching to the striker. The session word matches, but the future offers differ. Keep the current role, then switch to the compact keeper above. The pending receive moves from address 7 to 3.
2. On the fifth kick, switch to a [keeper that counts goals](../examples/penalty-kick/series/score.koto) while the verdict is pending. Reject a late request bound to the previous implementation. Switch back to the compact keeper after the eighth kick.

Should the new keeper count the two goals from the first four kicks? Both choices produce the same dives. The driver alternates between two contracts for the switch at address 1.

| What the host preserves | Resume address | Goals remembered at the switch | Score after eight kicks, modulo four |
| --- | ---: | ---: | ---: |
| Future messages | 1 | 0 | 2 |
| Future messages and [the score since kickoff](#move-to-the-state-reached-by-this-match) | 5 | 2 | 0 |

The ordinary table can choose either equivalent address. This one selects 1. To preserve the score, the host keeps one extra bit from kickoff. Even while another keeper plays, the host can [read the compact address](#recover-the-compact-address) from the table it would use to switch back. Only the installed keeper advances on a live poll.

The players see the same four kicks under both contracts. The driver plays 50 matches, for 400 kicks and 200 live changes.

During the first switch back, the driver records the players’ offers and replies separately. It [checks the recordings](#combine-independent-recordings) against the original images on either side of the keeper’s read. Before the read, the referee’s verdict occupies one queue slot. After the read, the three histories also agree under rendezvous. Both reports recover the addresses in the running WebAssembly modules.

## Source forms

For a Go host, you may follow the final brace of the role with a [Go block](../compiler.md#embedding-go). The role below determines the state graph and the session. The block supplies Go declarations for the host.

```text
role    ::= "role" name "{" declaration* (service | machine) "}"
service ::= "serve" "(" expr "," name ")" (";" | "{" law+ "}")
law     ::= "law" name "(" name "," name "," name ")" "=" expr ";"
machine ::= "session" transfer+ "repeat" ";" "start" call ";" state+
declaration ::= "type" name "=" (name ("|" name)+ | fields) ";"
              | ["reduce"] "fn" name fields ":" type "=" expr ";"
              | "reduce" expr ";"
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

For a two-field record, try `koto check -json examples/framed/gate/gate.koto`. The `wire_fields` entries for `Visit.foundKey` and `Visit.mayEnter` share message number 0. The [Go host](../examples/framed/gate/host.go) takes one visit from a queue and retains its second field for the next read. The reply is message 1. That is why the report counts three bit transfers for two messages. [Follow the visit to the socket](../examples/framed/README.md#from-the-room-to-the-socket)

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

The [kernel program](../metatheory/realization.md#a-recurring-role) includes both branches of every receive before the role runs. A worker may change between polls. The I/O owner keeps outstanding work and the identities of every request it has already accepted.

The finite data fragment lowers to Boolean slots. A closed entry expands to a finite tree of sends, receives, and exits. A table \(E\) pairs each discovered key with a target address. Admission checks the start at address zero and every pair in \(E\), including its argument width, invariant and both answers to every receive. A recurring leaf must lead to its exact successor in \(E\). No proof follows an unbounded back edge. Every turn consumes a fixed number of wire actions, independent of how long the session runs.

The [role proof](../Proof/Role.lean) establishes equality of offered operations for every finite sequence of poll outcomes in the normalized source and the target. The state relation at a back edge must reestablish the successor's invariant. This is a safety condition. Fair service, delivery, clock accuracy and settlement of physical loans require host evidence.

The [independent reader](../Proof/RoleText.lean) checks the declarations, their Boolean encoding and the proposed entries against the source bytes. [Target replay](endpoint-ir.md#project-to-a-host-driven-target) binds those entries to the delivered file. Go declarations and the behavior of a concrete host retain their [own contract](../compiler.md#evidence-and-trust-boundary).

The [compiler](../internal/lang/role_graph.go) reserves one address per distinct reachable state and argument tuple, then emits its turn. The expanded graph and each expanded Boolean expression have a limit of 4,096 nodes. A record holds at most 4,096 bits. Specialization can grow exponentially with the number of received bits. The graph limit applies before address sharing. The number of turns is unrestricted.

For each bit, Koto expresses equality as `select(x, y, !y)`. The two occurrences of `y` can multiply the size of a nested comparison such as `a != (b != (c != d))`. If the expansion exceeds the limit, Koto revisits comparisons from the inside out and puts the larger operand in the test, where it occurs once. Substituting a helper’s arguments can change which operand is larger. The [comparison proof](../examples/penalty-kick/inequality.lean) shows that each rewrite preserves the result and scope and never enlarges the current expression.

A [role check report](../tooling.md#machine-readable-results) counts reachable state entries, graph instructions and wire actions per turn. It lists retained resources and required host methods. Each `wire_fields` entry identifies the zero-based message index (`message`), direction (`send`), field path (`path`), `type`, bit `offset` within the turn, `width` and ordered `cases`. State fields stay local to the role.

`ir`, `compile`, `check` and `trace` accept role source or its image. For a direct Go host, a turn boundary leaves `done` false. Only the terminal arm finishes the machine. The I/O owner keeps the same loan ledger across turns. [Replay two rounds](../examples/execution/README.md#a-loan-across-rounds) to see why closing the session can still leave a buffer in use.

### Share recurring addresses

The [referee](../examples/penalty-kick/series/referee.koto) needs to remember the shot while waiting for the dive. Once both directions are known, only the verdict and the player awaiting it matter. A save on the left and a save on the right can use the same pair of sends.

```sh
out=$(mktemp -d)
src=examples/penalty-kick/series/referee.koto
koto ir -o "$out/full.kir" "$src"
koto ir -compact -o "$out/referee.kir" "$src"
koto ir -compact -check -o "$out/referee.kir" "$src"
koto compile -o "$out/referee.ts" "$out/referee.kir"
koto relocate -o "$out/move.json" "$out/full.kir" "$out/referee.kir"
```

The expanded image has 11 instructions. The compact image has seven. One receives the shot, two receive the dive depending on the shot, and four send the verdict. The two players still receive separate messages. A retry stays on the same instruction.

Koto compares each offer, its position in the turn and both possible continuations, following calls into later turns. For a service it preserves the [live request or reply](#change-a-rule-during-a-request), including the state the next turn will see. Every reachable source call still has its own proof obligation.

Use the compact image as input to subsequent commands. Direct compilation of the source keeps the expanded layout. If no addresses can be shared, both exports are identical. When changing a running worker, apply the checked [relocation](#replacing-a-role) and keep its I/O owner reachable through settlement.

### Bound internal work

How much work can a role do between visible events? The [gate](../examples/framed/gate/gate.koto) needs at most two consecutive internal reductions. It binds an incoming bit and tests it before offering another receive or a send. When it sends the reply, it binds the result and calls the next state.

Try the same limit on [Round](../examples/execution/round.koto). The player can ask to play again, so Koto rejects the limit.

```sh
koto check -max-silent 2 examples/execution/round.koto
```

```text
koto: role Round exceeds -max-silent 2 (minimum 3)
  With received bits [true], wire action 2 of the first turn binds the bit, tests it and enters Play.
```

Round sends first. When the player replies `true`, the call to `Play` adds a third reduction. A `false` reply leads directly to a visible close operation. The limit must cover both choices, even if a particular player always stops.

The example counts messages and wire actions from one, including sends. The bit list contains only committed receives, in order. For a record or enum, Koto also shows how much of the message those bits determine. With `-max-silent 1`, the gate and the [beacon referee](../examples/beacon/referee.koto) both exceed the limit on the first receive.

| Field shown for `[true]` | What the example tells you |
| --- | --- |
| `Visit.foundKey=true` | The gate knows the player found a key. It has yet to read `mayEnter`. |
| `Event.command[0:1]=[true]` | The referee has the first bit of a two-bit [command](../examples/beacon/README.md#message-encoding). Both `Claim` (`10`) and `Expire` (`11`) remain possible. |

The range `[0:1]` starts at bit zero and ends just before bit one within the field. A [service handoff](#change-a-rule-during-a-request) uses the same notation for a partial request or reply.

Check the gate with a limit of two and compile Round with a limit of three. You can apply the same check to the saved target.

```sh
koto check -json -max-silent 2 examples/framed/gate/gate.koto
out=$(mktemp -d)
koto compile -max-silent 3 -o "$out/round.ts" examples/execution/round.koto
koto check -max-silent 3 -target "$out/round.ts" examples/execution/round.koto
```

The [certificate](../metatheory/realization.md#a-recurring-role) checks the least bound for the normalized role. The JSON field `max_silent_steps` includes startup and covers any number of turns. An uncommitted poll leaves the instruction in place. [Replay the first turn](../examples/execution/README.md#a-loan-across-rounds) to see the same receive attempted twice.

The generated table dispatches once per poll and carries no step counter. The limit measures reductions in the kernel model. Callback duration, time waiting for a completion and processor cycles are outside that model.

## Replacing a role

By default, `relocate` preserves every future offer. For two layouts with the same wire schema and resource bindings, let \(R\) be a relation on their addresses. A pair belongs to the greatest admissible relation when the offers agree and both successful reply choices lead back into \(R\). A pending poll leaves the pair unchanged. A resume row also needs a common arrival from both entries with the same observations. A missing row refuses that cut. The host transfers the control position once and keeps every physical owner reachable. A table cannot recover lost custody.

[Role relocation](../internal/lang/role_change.go) explores pairs of addresses from the two entries. A pair fails if its offers differ now or if some committed reply leads to a pair that already failed. When several new addresses are reachable at one old address, a single safe destination suffices.

[Lean checks](../Proof/RoleChange.lean) both outcomes of every row. A destination has a common arrival and agrees on all future offers. For a `null` row, every common arrival at that address admits a finite sequence of replies that exposes a difference. There might also be no common arrival at all. The proof checks both reply branches and the order of failures. A cycle with no path to a mismatch cannot justify a refusal. This evidence stays in the proof companion.

The frontend compares nominal wire schemas and resource names. The search admits up to 4,096 pairs. Exceeding that limit stops the command without certifying a refusal.

Use `koto relocate -o resume.json old.kir new.kir` to get a destination or `null` per old address. Use `-pc 1 -o change.lean` for a single cut. Both commands also accept role sources. Even if both versions have the same next send, a difference many rounds later can prevent the move. The test compares offers visible through the host ABI. Any stronger observation, such as a private score a later observer may request, must have its own contract.

For example, two histories can leave the keeper facing the same way with different scores. [Changing the scoreboard](role-memory.md) derives how much information to retain when a new observer asks about past play.

### Change a rule during a request

North and South bid for one prize. The [original rule](../examples/prize/north.koto) gives ties to North. The [revision](../examples/prize/south.koto) gives them to South. Both must award the prize to exactly one bidder when anyone bids, except during the one round of cooldown that follows a winning tie.

Suppose North has just heard “you won.” South is still waiting for `false`. Can the new rule send that reply?

Run the [prize round](../examples/prize/play.mjs) from the repository root with Node.js 24 and `koto` on your `PATH`.

```sh
node examples/prize/play.mjs
```

The example starts in WebAssembly and switches to TypeScript. North bids alone in the next round of both games.

```text
Only North bids | pc 6 | switch before South receives false | North wins next round
Both bid | pc 3 | switch after South receives false | No winner next round
```

At address 6, North won outright. The new rule can send `false` to South and start another ordinary round. At address 3, North won a tie. The new rule can never owe South `false` **and** enter cooldown, because it awards every winning tie to South. The old rule must finish the reply. The new rule can then take over at the start of cooldown.

#### Check the contract and the live position

By default, `koto relocate` preserves every future offer. It refuses every address in this example because a future tie can distinguish the rules. If the players rely only on the four laws in `north.koto`, use that service as the reference. From `examples/prize`, run the following commands.

```sh
koto check -json -against north.koto south.koto
out=$(mktemp -d)
koto relocate -against north.koto -o "$out/resume.json" north.koto south.koto
koto relocate -against north.koto -check -o "$out/resume.json" north.koto south.koto
cat "$out/resume.json"
```

In the first report, `service.laws` is empty because the revision declares no laws. `against.service.laws` lists the four imported laws. Koto checks them for all eight combinations of state and bids. Relocation checks both implementations against those laws and determines where the new one can resume.

The rule in effect when the last input bit commits decides the award. A poll that would block leaves the position unchanged.

| When the host asks to move | What must survive |
|---|---|
| After North bids | The cooldown state and North's bid. South's bid can complete the request under the new rule. |
| After both bids | The entire chosen award and the next cooldown state, even if the first send would block. |
| After one reply | The remaining reply and the next cooldown state. |

Between polls, look up the old program counter in the table. A number is the new address. On `null`, keep the old worker and try again after it advances. In the two runs above, entry 6 is `6` and entry 3 is `null`. Always use the table for the installed pair of programs. The host, pending I/O and buffer owners stay in place.

To inspect the refusal, ask for address 3 directly.

```sh
koto relocate -against north.koto -pc 3 -o "$out/change.lean" north.koto south.koto
```

The command fails with `pending Award.south=false with next state rest=true`. Try `-pc 6` to check the successful switch, or `-pc 1` to switch after North bids. If a cut splits an enum, Koto shows the relevant bits using a zero-based, half-open range within the field.

The [proof](../Proof/ServiceChange.lean) checks the obligations at each address against both compiled graphs and preserves the contract across repeated moves. Only the table is needed at handoff. The example also explores every reachable position in both directions, including retries.

For this pair, compiling `south.koto` with and without `-against north.koto` produces identical portable endpoint bytes on all five targets. The reference changes the proof. A host that changes rules still pays for the transfer, including the table lookup.

The [Go version](../examples/framed/README.md#change-a-tie-breaker-during-play) changes rules while both framed payloads are on loan. It compares the certified tables with the embedded inputs in the Go compilation reports and replays both receipt histories.

### Move to the state reached by this match

After two saves and after two goals the keeper faces the same way. The [score keeper](../examples/penalty-kick/series/score.koto) also remembers the number of goals modulo four. A host that knows only the direction cannot tell which score to restore.

When the replacement is known before play, ask Koto for an exact destination at every poll. From `examples/penalty-kick/series`, run

```sh
koto relocate -history -o history.json keeper.koto score.koto
koto relocate -history -check -o history.json keeper.koto score.koto
```

Both inputs may be sources or checked images. [Finite endpoints](endpoint-ir.md#recover-the-exact-destination) use the same format. Install the table from entry. Keep the old program counter and one integer tag, initially both zero. At each poll read `history[pc][tag]`. A cell holds three integers in the order `[destination, onFalse, onTrue]`.

- To move now, resume the replacement at `destination`. Keep the same host, outstanding operation and resource bindings. Run one machine.
- If the poll is pending, keep the PC and tag as they are.
- On commitment, advance the old PC normally and replace the tag with `onFalse` or `onTrue` from the cell you read **before** advancing. Use the received bit. For other operations both choices coincide.

For example, after three goals the keeper sends its next dive and waits for the verdict at PC 3 with tag 1. The cell `history[3][1]` is `[7, 1, 0]`. A move now resumes the score keeper at address 7, still waiting. A pending poll leaves the cell unchanged. A save keeps tag 1. A fourth goal wraps the score to zero and takes the keeper back to PC 0 with tag 0.

The tag is local to the current PC. Each row lists the distinct replacement addresses reachable there. A row of length one needs no extra information. The score keeper needs two cells per row. Given the table and the compact keeper’s PC, the host needs one extra bit to recover the score without an event log. The [scoreboard example](role-memory.md#replay-and-scope) checks every reachable transition against both WebAssembly roles.

`-history` requires agreement from entry on every input, including both replies to each receive. For example, replace `select(goal, !left, left)` with `left` in a copy of the keeper. Koto reports a difference after `[send false, recv true]`. Both keepers dive right and concede a goal. On the next kick the original sends `true` and the replacement sends `false`.

With `-pc`, Koto accepts any destination that shares a path to the given address and agrees on all future offers. If none qualifies, Koto reports either that no common path reaches the address or how one reachable replacement would diverge from that point. Supplying only `-pc` cannot reconstruct a missing history tag.

The [certificate](../Proof/RoleHistory.lean) checks the initial pair and all four combinations of commitment and reply at every cell. It also checks a path to each destination and rejects duplicate destinations in a row. Consequently even an encoder that knows the whole match needs at least as many distinct names at that PC. This cost applies to the exact address with arbitrary replies, given the old PC and no other history. The proof paths are omitted from the JSON table.

### Recover the compact address

On the third kick, the keeper that remembers the last verdict waits at address 7. Its return table maps 7 to compact address 3. Can the host use 3 to update the score tag even if it never switches back?

Yes. An ordinary return table preserves future offers. In the compact keeper, those offers uniquely identify each address. The two receives look alike until we ask which way the keeper would dive after a save.

| Compact address | Current offer | Next offer if the poll commits with bit zero |
| ---: | --- | --- |
| 0 | Dive right | Receive verdict |
| 1 | Receive verdict | Dive right |
| 2 | Dive left | Receive verdict |
| 3 | Receive verdict | Dive left |

The pairs identify each compact address. They say nothing about the next dive after a goal. A keeper that always dives left after a goal has the same four pairs. After two goals in a row, that keeper dives left again while the original dives right.

The [driver](../examples/penalty-kick/series/score.mjs) therefore tries both verdicts on the WebAssembly images before play. From address 7, a save must lead to an address that maps to 2 and a goal to one that maps to 0. A blocked poll must leave the keeper at 7.

During play the [host](../examples/penalty-kick/series/play.mjs) reads the return table at the installed address **before** advancing. It uses the resulting compact address and the saved tag to select a history cell. Only a committed poll updates the tag. The host still needs the tables, but it can omit a second program counter and a second call to `KotoNext`.

This shortcut has a direction. Score keeper addresses 1 and 5 agree on every future offer, so an ordinary table going the other way cannot tell which score the match reached. Keep the reference address separately if the host lacks a checked return row or a way to identify the address uniquely.

## Recurring composition

The synchronous linker assigns one peer to each message in the word. For each round, project the proposed rendezvous events onto each participant. Each projection must consume its entire word, in order, at its actual address. Each event carries one bit from exactly one sender to a distinct receiver. A round boundary records the vector of addresses, including all local state selected by the replies.

If a prefix reaches vector \(v\) and a nonempty sequence of complete rounds returns to \(v\), the same sequence is executable any finite number of times. The witness establishes one recurring synchronous schedule. It assumes committed transfers and disjoint host resources. It gives no scheduling guarantee for other interleavings.

`koto link -repeat` uses the [link manifest](linking.md) with one peer slot per message. To infer a missing peer, Koto checks the hints and compares the message types down to each field. Type names, field names, field order and enum case order must agree. For example, `type Event = In | Out` and `type Event = Out | In` both use one bit, but they give that bit opposite meanings. If more than one peer still fits across complete matchings, name the peer in the manifest.

All members must be recurring roles. In the default synchronous search, a cycle must be found within 4,096 bit transfers. An exit along the selected path, a blocked rendezvous or exhaustion of the search budget prevents admission. The JSON result contains the prefix, period and cycle entry positions. Use `-emit-lean` to inspect the certificate. [Network proof](../Proof/RoleNetwork.lean)

The network certificate checks the normalized per-role graphs, the chosen bit routes and the repeated transfers. The Go reader connects the manifest, peer inference and nominal types to those inputs. The members and their routes stay fixed. Physical time requires a separate contract.

### Compile a recurring exchange

In [Round](../examples/framed/README.md#generate-both-sides-of-round), both participants send before either can receive. Compile each with `koto link -repeat -role NAME -package NAME -transport framed -o role.go room.json`. The linker checks both sources and the directed routes. It can emit an exchange that ends after a finite number of turns. This mode makes no claim that the roles always choose to continue or exit together.

Each participant supplies a `.koto` role with session `!Bool.?Bool.repeat`, at most one buffer and no embedded host. Choose the same transport and record width for both participants. `framed` uses the message inbox. `stream` collects bytes into fixed-width records, with space for the peer’s current message and its next send. `-record-bytes` accepts 1 through 16,384 and defaults to 1. Every byte in a record must be `0` for `false` or `1` for `true`. The receiver rejects mixed values.

The generated package owns one output slot. Acceptance advances the role, even if the provider still holds the bytes. A later send needs that slot back. The worker can move while the [owner and its receipts](lifetime.md#derive-the-inventory-from-the-provider) stay reachable. The Lean companion checks the two sources, the manifest and the emitted method with its host declarations. The separate provider check covers the two Round bindings.

### Combine independent recordings

A keeper can start the next round before the referee reads the new dive. If each side records its own calls, can the two files describe the same match? Add `-calls` to check the recorded prefixes. This check needs no shared clock or preselected schedule.

```sh
series=examples/penalty-kick/series
koto link -repeat -fifo -calls "$series/cut.json" "$series/series.json"
```

The [index](../examples/penalty-kick/series/cut.json) uses format `koto/role-calls/1`. Its `traces` object maps each role name in the manifest to one [role recording](execution.md#recurring-roles). Trace paths are relative to the index. Source and image paths are relative to the manifest.

Koto checks each local execution from entry, then finds an order for its committed sends and receives. The order respects every role’s sequence and the peer of each typed message. A recording may end between the bits of a message or during final cleanup. A retry leaves the current bit in place. Close, release and provider events remain in the local execution.

| Delivery contract | What must hold at the cut |
| --- | --- |
| Rendezvous | Each send and its matching receive commit together. |
| `-fifo` | Each receive takes the oldest bit from the specified sender. A sent bit can still be waiting in its directed queue. |

On success, the `koto/role-cut/1` report includes the checked address, held resources and outstanding requests in each participant’s `execution`. With `-fifo`, `turns` gives one possible order. `minimum_uniform_capacity` is the least number of bit slots per directed queue that can explain this recording from empty queues. `in_flight` lists the remaining bits in delivery order. Every matching order leaves exactly those bits. The minimum applies to this prefix. The next turn may require more space, and a successful prefix alone does not guarantee that the remaining bits will be read.

A disagreement between valid recordings produces an error. With `-emit-lean`, the command also writes the checked refusal on standard output and exits unsuccessfully. A FIFO refusal excludes every uniform capacity. Malformed input or a failed local check has no such proof.

The [penalty example](../examples/penalty-kick/README.md#which-messages-are-still-in-flight) distinguishes the two contracts. The [live sender](../examples/framed/README.md#two-rounds-share-one-frame-slot) shows why the last message can arrive before its buffer is available.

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

Suppose a player sends `true` twice. The second packet can arrive first. It cannot satisfy the first receive, even though its payload matches. The [transport proof](../Proof/RecurringTransport.lean) assigns an occurrence to each committed send on a directed route. A receive needs both the first occurrence in that queue and the matching delivery. Retrying a packet creates another physical copy. It leaves the number of queued messages unchanged.

The [service proof](../Proof/ServiceLink.lean) compares the progress and control reported at each poll with the selected role’s trace. A commit must also agree on the offer and input. Under this agreement, each admitted finite prefix obeys the service contract through worker changes. The final queue lengths agree with the outstanding occurrences when they agreed at entry. After a stop or failure, the provider can discard undelivered copies and settle loans in either order. Its two lists are empty exactly when the closing events account for each outstanding entry once. A bound on queue slots alone cannot establish this.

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

What if other implementations ran between two exact handoffs? At the first handoff, the tracker identifies where both roles would be after the same polls. Start from either of those addresses and allow any sequence of polls and ordinary checked changes. Both runs offer the same actions. Feed each poll to the tracker once, including pending attempts. At the next handoff, the tracker again identifies both addresses from the start of play. The [proof](../examples/penalty-kick/series/Memory.lean) establishes this condition at entry in `Cut.entry` and restores it after each such sequence in `Cut.advance`. The host still checks which implementation is active before installing a change.
