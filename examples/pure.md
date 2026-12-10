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

Suppose a lobby obtains a callback when a room opens and reuses it for
each player. Both examples below take two calls to obtain the callback
and apply it once. The difference shows up when the room has zero players
or admits a second player.

```sh
koto specialize -profile -fuel 3 -o per-use.json examples/identity.kir
koto specialize -profile -fuel 3 -o at-setup.json examples/identity-setup.kir
koto specialize -check -profile -fuel 3 -o at-setup.json examples/identity-setup.kir
```

| Utility | Setup | Per call | No players | One player | Two players |
| --- | ---: | ---: | ---: | ---: | ---: |
| `identity.kir` | 0 | 2 | 0 | 2 | 4 |
| `identity-setup.kir` | 1 | 1 | 1 | 2 | 3 |

The JSON fields `setup` and `per_call` count ordinary and recursive
function calls in the utility. Client code contributes its own calls.
If a replacement is to cost at most as much in **every** typed pure
client of the provider, both numbers must stay the same or decrease.
This applies even when the client passes the provider to another function
or caches several callbacks. The two profiles above favor different rooms.
The companion's `costs` theorem binds the profile to the supplied IR.
[Worked programs and proof](utility-costs.lean) · [Replacement criterion](../Proof/UtilityProfile.lean)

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

## Native calls

These commands compile and recheck the example for a Go host.

```sh
GOWORK=off go run ./cmd/koto target -fuel 3 -o utility.go examples/roles.kir
GOWORK=off go run ./cmd/koto target -check -fuel 3 -o utility.go examples/roles.kir
```

The generated function takes an input followed by two callbacks.
Calling `KotoApply(value, score, award)` passes the answer from
`score(value)` to `award` and returns the latter's answer. The host
chooses the value type. A closed identity utility takes just the
input and returns it directly.

Number the distinct names in the derived `protocol` by first use,
starting at zero. Each name gets one binding. Every occurrence calls
that binding, so two declarations with the same name share a callback.
An unused declaration takes no argument. Names never become target
identifiers. The code has one direct call per occurrence and forwards
the actual returned value to the next callback.

| Suffix | Host entry point |
|---|---|
| `.go` | `endpoint.KotoApply[T](value, role0, …)` |
| `.hpp` | `koto::KotoApply(value, role0, …)` in C++17. Move an exclusively owned input of type `T` into the call. |
| `.cs` | `KotoUtility.KotoApply<T>(value, role0, …)` with unary delegates |
| `.ts` | Exported `KotoApply<T>(value, role0, …)` |
| `.wasm` | Exported `KotoApply(value)`. Supply the named imports `roles.role0`, `roles.role1`, and so on, each of type `externref → externref`. |

In C++, Koto passes each callback a `T` rvalue. The callback's result must be implicitly convertible to `T`. That conversion happens before the next callback runs. The final callback initializes the return value directly.

Include each distinct C++ utility in its own `.cpp` file. Each file can call its own `koto::KotoApply` with the same host callback types and get the call order specified by that utility.

With the pinned library built, replay `utility.go.proof.lean` using
the original source and an output path ending in any supported suffix.
The reader checks the supplied bytes, the abstract source type,
ownership and completion of the symbolic computation. A native host
must implement each callback's contract, including its custody of the
input. [Layout proof](../Proof/UtilityTarget.lean) · [Runtime checks](targets/utility_test.go)

Compile the same example to WebAssembly, then inspect the file.

```sh
GOWORK=off go run ./cmd/koto target -timeout 45m -fuel 3 -o utility.wasm examples/roles.kir
lake build Proof.UtilityBytes
lake env lean --run examples/targets/wasm.lean utility.wasm
```

For the `score`, `award` example, it prints `[2,[0,1]]`. The first
number counts imported callbacks. The list gives the order in which
`KotoApply` calls them. The reader expects the type, function, export
and code sections. A module with no imports can omit the import section
or encode an import count of zero. The body loads its argument and calls
its imports directly. Custom sections can appear at any boundary, and
unsigned integers can use padding. An unsupported module prints `null`.
Consistently renaming `score` and `award` to two distinct names
preserves the bytes. Giving them the same name produces one import and
the calls `[0,0]`. The host uses the source names to bind the slots.
[Decoder and exact reuse criterion](../Proof/UtilityBytes.lean)

## Binding an existing module

Suppose a revised utility calls `score` twice. The module above already
calls two imports in sequence. Bind both imports to `score` and use the
same module for the revised source.

```sh
printf '%s\n' '["koto/roles/1",["score"],["app",1,["app",1,0]]]' > twice.kir
GOWORK=off go run ./cmd/koto target -timeout 45m -fuel 3 -bind utility.wasm -o bindings.json twice.kir
lake env lean --run bindings.json.proof.lean twice.kir utility.wasm replay.json
cmp bindings.json replay.json
```

The result is `["score","score"]`. Entry `i` names the callback to supply
as `roles.role<i>` when creating the instance. A JSON `null` leaves that
import free to take any function of the required type. An empty string
denotes a callback named `""`. The companion checks the exact source and
module bytes, including debug metadata. Use `-check` with the original
command to verify both saved outputs.

Reversing this change may require new code. A module that calls
`role0` twice cannot produce the sequence `score, award` with a fixed
assignment to that import. [Static binding theorem](../Proof/UtilityBinding.lean)
