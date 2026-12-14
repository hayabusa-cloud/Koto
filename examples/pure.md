# Specializing a pure utility

The [example](identity.kir) represents `Λα. fix (λself. λx:α. (λy:α. y) x)`. On an already evaluated argument it enters the recursive function once, calls the inner identity once and returns the original argument. Invoke the ordinary command from the repository root.

```bash
GOWORK=off go run ./cmd/koto specialize -fuel 3 -o result.json examples/identity.kir
GOWORK=off go run ./cmd/koto specialize -check -fuel 3 -o result.json - < examples/identity.kir
```

The result is `{"calls_removed":2,"term":0}`. Term `0` reads the supplied value in the first environment slot. The original program also needs one source step to instantiate its type abstraction, so a step allowance of two is insufficient. An exhausted allowance leaves termination open. A consumer observing individual call events must retain the original program.

The second command reads the same utility from standard input. When piping generated IR into `koto specialize`, keep the original bytes, including whitespace, for later proof replay.

The companion `result.json.proof.lean` names the original program and proves the returned-value and cost statement for every already evaluated source value, including an open owned input. To replay with the pinned Lean project, build the proof library and run the companion against the saved input. The reader checks both the input bytes and their decoded syntax.

```bash
lake build
lake env lean -DwarningAsError=true --run result.json.proof.lean examples/identity.kir replay.json
cmp result.json replay.json
```

## Pure IR

The document is `["koto/pure/1", term]`. Term and type variables have separate zero-based indices, with the innermost binder at zero.

| Position | Forms |
|----------|-------|
| Type | An index, `"Unit"`, `["arr", argument, result]`, `["all", body]` |
| Term | An index, `"()"`, `["lam", argumentType, body]`, `["app", function, argument]`, `["tabs", body]`, `["inst", function, type]` |
| Recursive function | `["rec", argumentType, resultType, body]`. Inside the body, term index 0 is the argument and 1 is the recursive function. |

The command accepts a closed utility of type `∀α. α → α` when its fixed elaboration passes the ownership check and its symbolic application returns within the supplied allowance. For example, `["tabs",["lam",0,0]]` returns in one call. The well-typed recursive utility `["tabs",["rec",0,0,["app",1,0]]]` repeats the same call forever. [Derivations and rejection witnesses](../Proof/UsageExamples.lean) · [Formal scope](../correspondence.md#owned-arguments-and-pure-utility-specialization)

## Reusing a callback

Suppose a lobby obtains a callback when a room opens and reuses it for each player. Both examples below take two calls to obtain the callback and apply it once. The difference shows up when the room has zero players or admits a second player.

```sh
koto specialize -profile -fuel 3 -o per-use.json examples/identity.kir
koto specialize -profile -fuel 3 -o at-setup.json examples/identity-setup.kir
koto specialize -check -profile -fuel 3 -o at-setup.json examples/identity-setup.kir
```

| Utility | Setup | Per call | No players | One player | Two players |
| --- | ---: | ---: | ---: | ---: | ---: |
| `identity.kir` | 0 | 2 | 0 | 2 | 4 |
| `identity-setup.kir` | 1 | 1 | 1 | 2 | 3 |

The JSON fields `setup` and `per_call` count ordinary and recursive function calls in the utility. Client code contributes its own calls. If a replacement is to cost at most as much in **every** typed pure client of the provider, both numbers must stay the same or decrease. This applies even when the client passes the provider to another function or caches several callbacks. The two profiles above favor different rooms. The companion's `costs` theorem binds the profile to the supplied IR. [Worked programs and proof](utility-costs.lean) · [Replacement criterion](../Proof/UtilityProfile.lean)

## Callable roles

A role body uses the same term grammar in `["koto/roles/1", names, body]`. Its innermost free variable, index 0, holds the owned input of opaque type `α`. Index `i+1` refers to the role at position `i` in `names`, with type `α → α`. Local binders shift these indices normally. Multiple positions may name the same role. The result must have type `α`.

The [role example](roles.kir) declares `award`, `score`, and `spectate`. The body computes its award function through a higher-order identity. It passes the owned input to `score`, then passes the returned value to `award`.

```bash
GOWORK=off go run ./cmd/koto specialize -fuel 3 -o result.json examples/roles.kir
GOWORK=off go run ./cmd/koto specialize -prefix -fuel 2 -o prefix.json examples/roles.kir
```

The complete result is `{"calls_removed":1,"protocol":["score","award"],"term":["app",1,["app",2,0]]}`. Calling the supplied roles incurs their actual costs. The direct expression removes the local identity call. The role names remain meaningful if the host later binds both positions to the same callback.

The prefix is `{"complete":false,"local_calls":1,"next_role":"award","protocol":["score"]}`. It describes the source after the preceding callback has answered. A pending callback can block indefinitely. The fuel counts each local reduction and each symbolically answered request once. A prefix with `next_role:null` may still need local work to reach its next request. The prefix mode also handles bodies that never return. Both modes emit an independently replayable Lean certificate and support `-check`. [Prefix and execution proofs](../Proof/RoleProtocol.lean) · [Certificate contract](../Proof/RoleImage.lean)

After the `score` answer, a replacement host can finish this body using only `award`. Giving that role the same finite returns and call costs on every supplied value preserves the result and total cost, including when a call blocks. The replacement receives the value the old `score` actually returned. [Replacement theorem](../Proof/RoleReplacement.lean)

## Recurring calls

A referee makes three requests each round. One room asks for two camera views and a score. Another room might ask for the score first. Both can use the same [role body](lobby/referee/reviews.kir). In ordinary function notation it reads `review(x) = award(review(third(second(first(x)))))`. Each round adds a pending award, so the whole expression never repeats. The next call to `review` always comes first.

```sh
src=examples/lobby/referee/reviews.kir
koto specialize -cycle -fuel 4 -o reviews.json "$src"
koto specialize -cycle -fuel 4 -check -o reviews.json "$src"
```

```json
{"entry_calls":0,"lap_calls":1,"period":["first","second","third"],"stem":[]}
```

The stem runs once. Each lap runs the period on the preceding result. Here one local recursive call and three symbolic replies suffice to establish every future request. No award can run. The proof covers the next request even when the host never answers it. A failed search leaves termination open.

To compile one lap, select the period. For a program with initial work, also compile `-block stem`. Each block uses the [native calling convention](#native-calls) and numbers its own callbacks in order of first use.

```sh
koto target -block period -fuel 4 -o review.wasm "$src"
koto target -block period -fuel 4 -bind review.wasm -o imports.json "$src"
```

The binding table is `["first","second","third"]`. Bind both `first` and `second` to the camera operation and `third` to the score operation. The host keeps the returned value for the next lap. A block boundary leaves the original computation pending. An empty period means the source continues locally without issuing another request. It grants no permission to release the value.

Use separate compilation units for the two blocks since both export `KotoApply`. The target command without `-block` still requires a complete returning utility. The [lobby](lobby/README.md#recurring-reviews) checks whether a different referee can take over after two camera replies. [Protocol and cost proofs](../correspondence.md#recurring-role-programs)

### When rounds grow

Change one rule. Before each score, ask for one more view than last time. The [second referee](lobby/referee/growing.kir) starts with the identity function for `g` and calls `review(g, x) = review(y ↦ camera(g(y)), score(g(x)))`. The first three scores now take zero, one and two camera requests.

```sh
koto specialize -prefix -fuel 25 -o growing.json examples/lobby/referee/growing.kir
```

```json
{"complete":false,"local_calls":19,"next_role":"camera","protocol":["score","camera","score","camera","camera","score"]}
```

The trace shows what happens up to the fourth round. To find out what a new worker will need at *any* handoff, ask Koto to read the recurrence itself.

```sh
src=examples/lobby/referee/growing.kir
koto specialize -growth -o schedule.json "$src"
```

```json
{"finish":["score"],"increment":["camera"],"reports":null}
```

Round `n` runs the increment `n` times, then the finish once. Both are sequences of callbacks. The checker recognizes `F g x = F (y ↦ U(g(y))) (V(g(x)))` with the identity as the initial `g`. It recovers the increment `U` and finish `V` in call order. Recognition uses the typed body and needs no fuel. A different recursion may fall outside this form.

The `reports` field gives the fewest distinct messages a worker needs to describe the remaining schedule. Here `null` means no fixed number suffices. The number of camera requests before the next score reveals how much of the current round remains. The gap to the following score reveals which round it is. A successor who must support every future review test can therefore distinguish any two different counts of answered requests. Sending that count suffices. It can grow without bound, even though there are still only two roles.

Bind both positions to a single operation called `inspect` and every worker sees the same unending sequence of inspections. Now the receiver needs no history to predict the requests. The [proof](lobby/referee/growing.lean) establishes both results at every reachable point. The host still passes the real value from one call to the next. A failed cycle search alone could establish neither result.

More generally, compare the two lists `U ++ V` and `V ++ U` after binding the role names. If they agree, the worker can repeat round one and keep a cursor within it. This preserves requests when the original round boundaries are invisible. For instance, if the increment is `view, vote` and the finish is `view, vote, view, vote`, the six calls have just two distinct phases. Koto reports 2. Send the number of replies modulo 2. A result of 1 requires no schedule bits, including when both lists are empty and the computation stays pending. [Handoff theorem](../correspondence.md#growing-rounds)

### Changing role bindings

Suppose a referee starts with both calls bound to `inspect`. Midway through a review, the next worker must tell a camera request from a score. After zero replies it owes a score. After one it owes a camera request. Both histories look identical to a worker that kept only its inspection phase.

Compare the two bindings before deciding what to retain. Supply the same role body with the same number of positions in both files. Only the names may change.

```sh
old=examples/lobby/referee/inspect.kir
src=examples/lobby/referee/growing.kir
koto specialize -growth -from "$old" -o change.json "$src"
koto specialize -growth -from "$old" -check -o change.json "$src"
```

The result describes the new schedule and what the old worker must retain.

```json
{
  "finish": ["score"],
  "handoff": {
    "additional": null,
    "joint": null,
    "previous": 1,
    "slots": [["inspect", "camera"], ["inspect", "score"]]
  },
  "increment": ["camera"],
  "reports": null
}
```

The old schedule needed one possible report. No fixed number of extra values can recover the split at every cut. Preserve the reply count from the start if a split must remain possible. In the reverse direction, `additional` is 1. The count already suffices.

| Field | Minimum number of distinct values |
| --- | --- |
| `handoff.previous` | For the old schedule alone |
| `reports` | For the new schedule alone |
| `handoff.additional` | To supplement the old phase for the new schedule |
| `handoff.joint` | In a single report sent before the receiver chooses a schedule |

In the [four-to-six example](../cmd/koto/tooling_test.go), the old worker scores every fourth request. The new one scores every sixth. Counts 0, 4 and 8 share the old phase and lead to three different new phases. For reply count `t`, save `(t / 4) % 3` using integer division alongside `t % 4`. Add four times the saved value to the old phase to recover `t % 12`. Reduce that result modulo six to resume. [Why these sizes are exact](../correspondence.md#growing-rounds)

The report covers the next requests at a reply boundary. The host must still authorize the change, carry the value returned by the last call and preserve ownership. A worker cannot reconstruct information it already discarded.

### Compile once for both bindings

The old worker could call a single `inspect` function everywhere. A module built with one import would have nowhere to plug in the second callback after the split. Compile the two bindings together to keep exactly the slots both installations need.

```sh
koto target -block round -from "$old" -o shared.wasm "$src"
koto target -block round -bind shared.wasm -o before.json "$old"
koto target -block round -bind shared.wasm -o after.json "$src"
```

Read `handoff.slots` by column. The first installation supplies `[inspect, inspect]`. The second supplies `[camera, score]`. The module stays the same. You can also emit `.go`, `.hpp`, `.cs` or `.ts` and pass the corresponding column as callback arguments. The report and the shared target have identical proof companions.

Each distinct pair needs one slot. In the four-to-six example the two workers may both ask for a view, both score, or disagree in either direction. Four callback slots cover all twelve phases. The host chooses a column when installing the block. The loop follows the original call order without testing which column was chosen.

### Run one round

```sh
koto target -block round -o review.go "$src"
koto target -block round -o review.wasm "$src"
koto target -block round -bind review.wasm -o imports.json "$src"
```

Call `KotoApply(value, n, camera, score)` to obtain the value for the next round. Round zero calls only `score`. The callback arguments follow first use in round one, so the same bindings work for every count. In WebAssembly, supply the callbacks as imports and call `KotoApply(value, n)`. When checking a binding, Koto distinguishes the finish from the repeated part. Two modules can agree at one repetition and disagree at zero.

Supply an unsigned 32-bit count per call. Go uses `uint32`, C++ uses `std::uint32_t`, C# uses `uint`, TypeScript checks the integer range, and WebAssembly interprets the bits of `i32` as unsigned. C++ needs a move-assignable value for the loop. The source has unbounded rounds. The host must preserve the full count and handle larger rounds before narrowing it. Wrapping to zero would skip calls.

For the camera and score rule, three cameras left in round five means calling the block with 3 and then with 6. The [lobby](lobby/README.md#resuming-a-growing-review) checks this kind of handoff against an uninterrupted run.

### Resume after any reply

A referee scores after [one camera view](lobby/referee/single.kir). A second referee needs [two views](lobby/referee/double.kir). After the first view the original referee should score, while the second should ask for one more view. Both can continue from the value the camera just returned. Neither needs to call it again.

Compile a single block for both choices. At a move, keep the number of answered calls modulo six. Once the host chooses the referee, reduce that phase modulo two or three respectively.

```sh
one=examples/lobby/referee/single.kir
two=examples/lobby/referee/double.kir
koto specialize -growth -from "$one" -o handoff.json "$two"
koto target -block resume -from "$one" -o review.wasm "$two"
koto target -block resume -bind review.wasm -phase 1 -o imports.json "$two"
cat imports.json
```

```json
["camera","score","camera","camera","score","camera"]
```

Install these functions as `roles.role0` through `roles.role5` and call `KotoApply(value)`. The result feeds the next invocation under the same table. Each invocation makes six calls and returns to the same phase. The review stays pending. The [Go referee](lobby/resume_test.go) passes the six callbacks directly. C++, C# and TypeScript use the same argument order.

The two camera positions agree at the start of the second schedule. One reply later they disagree. Sharing their slot would prevent this handoff. The `handoff.slots` columns describe counted rounds. A resume block instead reserves one slot per phase, in call order. With just one schedule, omit `-from` and the second referee needs only three slots.

`-phase` defaults to zero and must be smaller than the chosen schedule’s `reports`. Koto checks an existing WebAssembly block at that phase, including whether it can repeat. A successful check at one phase says nothing about another. If `reports` is `null`, use a counted round and retain the full position. A silent schedule has one phase and an empty block. Keep it pending without polling it in a loop.

Use this projection when the observable events are calls and replies. Keep `-block round` when a round boundary matters. [Why the slot count is exact](../correspondence.md#resuming-at-a-reply-boundary) · [Run the lobby](lobby/README.md#choosing-a-referee-at-handoff)

### Keeping a review ready for another move

An inspection desk always calls `inspect`. It can forget the entire schedule if the review ends there. What if it can send the review back to either referee?

Suppose the first referee hands over after one or three replies. Its own next call is `score` in both cases. The desk answers once. The two-view referee must now start with `score` in the first case and `camera` in the second. The first referee’s phase alone has lost that distinction.

Give Koto the [allowed moves](lobby/referee/routes.json) up front. The same role body runs at each site. A row supplies the names at its role positions (`null` reuses the source names) and the indices of the sites it can move to. The outer array holds `"koto/routes/1"`, the entry index and the rows. Indices start at zero.

```sh
src=examples/lobby/referee
koto specialize -growth -routes "$src/routes.json" -o retention.json "$src/single.kir"
koto target -block resume -routes "$src/routes.json" -o review.wasm "$src/single.kir"
```

The [result](lobby/referee/resume/retention.json) distinguishes the number of phases needed for the next call sequence (`reports`) from the number to keep for every permitted future (`retain`).

| Site | Can move to | reports | retain |
| --- | --- | ---: | ---: |
| 0 · One view | 1 | 2 | 6 |
| 1 · Inspection | 0, 2, 3 | 1 | 6 |
| 2 · Two views | 3 | 3 | 3 |
| 3 · Final inspection | — | 1 | 1 |

Start at zero. Advance once per answered call, reducing modulo the current `retain`. On a listed move, keep the answer and reduce the report modulo the destination’s `retain` without advancing. To install a table, use the destination’s role names and pass the report modulo its `reports` to `-phase`. Keep the larger report for any later moves.

A `null` count requires the exact reply count. If the entry needs that count, Koto can still report the policy but refuses a fixed repeating block. A disconnected site has no effect on the entry block. [Proof and assumptions](../correspondence.md#successive-moves) · [Try the two handoffs](lobby/README.md#choosing-a-referee-at-handoff)

### Can the installed module stay?

The two-view referee needs `camera camera score`. A module that calls imports `0 0 1` can run that sequence from phase zero. After one reply, the next sequence is `camera score camera`. Import 0 would need to be both `camera` and `score` in one installation.

Check all future installations at once. Supply the same policy and the bytes already deployed. The commands below use the six-call module from the previous example.

```sh
koto target -block resume -routes "$src/routes.json" -bind review.wasm -o installation.json "$src/single.kir"
lake env lean --run installation.json.proof.lean "$src/single.kir" "$src/routes.json" review.wasm replay.json
cmp installation.json replay.json
```

The `koto/installation/1` report has one offset per import. Each offset gives the position of its first call. A `null` offset means the module never calls that import. Each reachable site lists its repeating `roles`, the report size `retain` and its possible destinations. Unreachable sites are `null`.

Suppose the desk sends rank 5 to site 2. The receiver keeps `5 % 3 = 2`. For an import with offset `i`, it binds `roles[(2 + i) % roles.length]`. This starts with `score` even if the first instruction calls import 4. The [installer](lobby/referee/resume/install.mjs) performs the lookup once per import. The same instance can run repeatedly.

The call count alone cannot tell you whether an existing module will work. For six calls, the sequence `5 0 3 5 0 3` has `divisor = 3`. It works from site 2, where every future period divides three. It fails from site 0, where the one-view referee also needs period two. Use `-phase` for a single table or `-routes` for this [whole-policy check](../correspondence.md#reusing-an-existing-module).

### Changing the policy mid-review

Suppose a creator adds a way to reopen a review after final inspection. The new [return policy](lobby/referee/return.json) starts with the original one-view referee. It alternates `camera` and `score`. The six-call module can still run either sequence. But the final inspector kept only one possible rank. There is no way to tell which callback comes next.

Compare the old and new policies before a worker drops that information.

```sh
src=examples/lobby/referee
koto specialize -growth -from-routes "$src/routes.json" -routes "$src/return.json" -o transfer.json "$src/single.kir"
lake env lean --run transfer.json.proof.lean "$src/single.kir" "$src/routes.json" "$src/return.json" replay.json
cmp transfer.json replay.json
```

The [transfer report](lobby/referee/resume/transfer.json) names the old entry (`from`), the new entry (`to`) and the number of ranks needed there (`required`). Each reachable old site gets a row.

| Old site | Current ranks (`retain`) | Extra values (`additional`) | Ranks to keep while the option is open (`prepared`) |
|---|---:|---:|---:|
| One view | 6 | 1 | 6 |
| Inspection | 6 | 1 | 6 |
| Two views | 3 | 2 | 6 |
| Final inspection | 1 | 2 | 2 |

An `additional` value of one means the existing report suffices. At the first inspection desk, rank 5 can pass unchanged to the two-view site. The site uses `5 % 3` for its own callbacks and keeps 5 for later. If it had already kept only 2, it could no longer distinguish ranks 2 and 5. Waiting for more replies leaves them three apart.

To keep the option open, advance and project the rank using `prepared` on the old route. At an authorized switch, carry the held value once and reduce the rank modulo `required`. Install the new callbacks for that rank. A `null` site is unreachable. A `null` width calls for the exact count. A `null` supplement means no finite extra field suffices. The report counts possible values. For instance, two values require one bit.

If you want to keep the deployed module, read its `divisor` from [the installation report](#can-the-installed-module-stay). At a reachable site with finite counts, divide that number by `retain`. The result must be a multiple of `additional`. At final inspection, the six distinct slots give `6 / 1 = 6`, so keeping parity works. The module with slots `5 0 3 5 0 3` also works for inspection alone. Its divisor is three. Even with parity saved, a single import would have to play both roles three calls apart. Replace that module before reopening the review.

The old and new policies must bind the same checked role body. A change in the body, a reset or a transfer of physical I/O custody needs its own evidence. [Why the same test governs reports and code](../correspondence.md#changing-a-route-policy)

## Native calls

These commands compile and recheck the example for a Go host.

```sh
GOWORK=off go run ./cmd/koto target -fuel 3 -o utility.go examples/roles.kir
GOWORK=off go run ./cmd/koto target -check -fuel 3 -o utility.go examples/roles.kir
```

The generated function takes an input followed by two callbacks. Calling `KotoApply(value, score, award)` passes the answer from `score(value)` to `award` and returns the latter's answer. The host chooses the value type. A closed identity utility takes just the input and returns it directly.

Number the distinct names in the derived `protocol` by first use, starting at zero. Each name gets one binding. Every occurrence calls that binding, so two declarations with the same name share a callback. An unused declaration takes no argument. Names never become target identifiers. The code has one direct call per occurrence and forwards the actual returned value to the next callback.

| Suffix | Host entry point |
|---|---|
| `.go` | `endpoint.KotoApply[T](value, role0, …)` |
| `.hpp` | `koto::KotoApply(value, role0, …)` in C++17. Move an exclusively owned input of type `T` into the call. |
| `.cs` | `KotoUtility.KotoApply<T>(value, role0, …)` with unary delegates |
| `.ts` | Exported `KotoApply<T>(value, role0, …)` |
| `.wasm` | Exported `KotoApply(value)`. Supply the named imports `roles.role0`, `roles.role1`, and so on, each of type `externref → externref`. |

In C++, Koto passes each callback a `T` rvalue. The callback's result must be implicitly convertible to `T`. That conversion happens before the next callback runs. The final callback initializes the return value directly.

Include each distinct C++ utility in its own `.cpp` file. Each file can call its own `koto::KotoApply` with the same host callback types and get the call order specified by that utility.

With the pinned library built, replay `utility.go.proof.lean` using the original source and an output path ending in any supported suffix. The reader checks the supplied bytes, the abstract source type, ownership and completion of the symbolic computation. A native host must implement each callback's contract, including its custody of the input. [Layout proof](../Proof/UtilityTarget.lean) · [Runtime checks](targets/utility_test.go)

Compile the same example to WebAssembly, then inspect the file.

```sh
GOWORK=off go run ./cmd/koto target -timeout 45m -fuel 3 -o utility.wasm examples/roles.kir
lake build Proof.UtilityBytes
lake env lean --run examples/targets/wasm.lean utility.wasm
```

For the `score`, `award` example, it prints `[2,[0,1]]`. The first number counts imported callbacks. The list gives the order in which `KotoApply` calls them. The reader expects the type, function, export and code sections. A module with no imports can omit the import section or encode an import count of zero. The body loads its argument and calls its imports directly. Custom sections can appear at any boundary, and unsigned integers can use padding. An unsupported module prints `null`. Consistently renaming `score` and `award` to two distinct names preserves the bytes. Giving them the same name produces one import and the calls `[0,0]`. The host uses the source names to bind the slots. [Decoder and exact reuse criterion](../Proof/UtilityBytes.lean)

## Binding an existing module

Suppose a revised utility calls `score` twice. The module above already calls two imports in sequence. Bind both imports to `score` and use the same module for the revised source.

```sh
printf '%s\n' '["koto/roles/1",["score"],["app",1,["app",1,0]]]' > twice.kir
GOWORK=off go run ./cmd/koto target -timeout 45m -fuel 3 -bind utility.wasm -o bindings.json twice.kir
lake env lean --run bindings.json.proof.lean twice.kir utility.wasm replay.json
cmp bindings.json replay.json
```

The result is `["score","score"]`. Entry `i` names the callback to supply as `roles.role<i>` when creating the instance. A JSON `null` leaves that import free to take any function of the required type. An empty string denotes a callback named `""`. The companion checks the exact source and module bytes, including debug metadata. Use `-check` with the original command to verify both saved outputs.

Reversing this change may require new code. A module that calls `role0` twice cannot produce the sequence `score, award` with a fixed assignment to that import. [Static binding theorem](../Proof/UtilityBinding.lean)
