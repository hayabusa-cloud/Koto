# Discovering a peer as players join and leave

Pip visits a gallery with a guide from Grove. Pip would also accept a Lantern guide. Aya holds the only Lantern place and would accept Music instead. Bo takes the Music place.

Can Pip count on Grove? While both places are occupied, yes. If Bo leaves and the Music guide stays available, Aya can switch to Music and Pip can switch to Lantern. Pip's own preferences never changed.

Run the [gallery](../examples/gallery/pair.json) decisions from the source tree with `koto` on your path.

```sh
cd examples/gallery
koto link -discover preview.json pair.json
koto link -discover withdraw.json pair.json
koto link -discover open.json pair.json
koto link -discover handoff.json pair.json
```

| Input | `current.forced` | `policy.forced` | What the host can rely on |
|---|---|---|---|
| [Preview](../examples/gallery/preview.json) | true | false | Grove is required if the host commits this exact roster. |
| [Withdrawal](../examples/gallery/withdraw.json) | false | false | Keeping Grove and switching to Lantern are both legal. |
| [Open gallery](../examples/gallery/open.json) | true | true | Lantern and Music now retire in pairs. Garden may keep spare guides without changing Pip's result. |
| [Handoff](../examples/gallery/handoff.json) | true | false | Keep Grove throughout a specified batch by enforcing the returned waits. |

`current` describes the end of one ordered event prefix. `policy` ranges over every finite population admitted by the declarations, with arbitrary multiplicity. When an action depends on the current answer alone, serialize installation with membership changes or recheck at the point of commitment. A policy guarantee also applies at every successful prefix of the same policy.

## Which changes have to wait?

In the [handoff](../examples/gallery/handoff.json), Aya and Bo are about to leave with their guides. Cy wants to join with a Glass guide. If Cy arrives first, Pip can take Lantern, Aya can take Music, Bo can take Glass and Cy can take Grove. The initial and final rosters both force Grove for Pip. Only the overlap causes a problem.

Supply the initial history in `events`. Put the proposed changes in `handoff`, in any order. Here is the resulting part of the report.

```json
{
  "handoff": {
    "wait_for": [{"op": "leave", "id": "Aya", "generation": 1}],
    "hold": [{"op": "join", "id": "Cy", "generation": 1, "kind": "Glass"}]
  }
}
```

Leave Cy pending until Aya's departure is visible. Bo can leave at any time. Waiting for Bo instead would work too. Koto selects one plan with the fewest participating changes. Once selected, enforce that plan at every membership update. To take a different route, recheck the remaining batch against the new prefix.

In general, publish none of `hold` until every event in `wait_for` has taken effect. Empty lists allow all orders. A departure that leaves a spare is a publication because it makes a guide available. Withdrawing the spare is a withdrawal. Each ID can change once per batch. Put successive changes to the same ID in successive batches. The linker rejects stale generations and batches whose initial or final roster allows another peer. Use ordinary `events` to inspect either roster.

## Did the host follow the plan?

Suppose Cy joined first and both departures followed. A check of the final roster would still say Grove. To check what Pip could do **between** changes, keep the original policy and record each change as it becomes visible. The proposed batch can be in any order. The log must be in the order players saw.

From `examples/gallery`, try a partial handoff. This example uses `jq` to copy the selected departure and Cy's arrival into a sample log.

```sh
out=$(mktemp -d)
koto link -discover handoff.json pair.json > "$out/plan.json"
jq '{format: "koto/applied/1", plan_sha256: .proof.certificate_sha256,
     events: (.handoff.wait_for + .handoff.hold)}' "$out/plan.json" > "$out/applied.json"
koto link -discover handoff.json -applied "$out/applied.json" pair.json
```

With Aya selected, `current` still lists Bo and Aya. The new `applied.roster` lists Cy and Bo. One change remains. Reverse the two events and the linker rejects Cy's arrival at event 1.

Use the original plan's `proof.certificate_sha256` for every replay. Two equally small plans can permit different orders. Each event must match a pending change, including its generation and the kind on a join. Pass the complete log object to `-applied`. Before the first change, set its `events` field to `[]` and keep the format and plan hash shown above. As changes become visible, append them to `events` in order. Record a departure once, even if its notice arrives more than once. The report identifies the file by `applied.log_sha256` and gives the number of pending changes in `applied.remaining`.

The first held publication is decisive. Before it, every prefix is free of held publications. If all required withdrawals have happened by then, they remain visible at every later prefix. Otherwise that first publication violates the plan. The [proof](../Proof/DiscoveryHandoff.lean) establishes both directions. The exported `everyPrefix` theorem uses this test to recover a valid roster with the promised peer at each cut.

### What can the host do next?

Stop the replay just after Aya leaves. Two changes remain. Can Cy join now, or does Bo have to leave first?

```sh
jq '.events |= .[:1]' "$out/applied.json" > "$out/first.json"
koto link -discover handoff.json -applied "$out/first.json" pair.json |
  jq '.applied | {remaining, enabled: [.enabled[].id]}'
```

With Aya selected, the result is `{"remaining":2,"enabled":["Cy","Bo"]}`. Cy can join and Bo can leave in either order. If Bo alone had left, the count would still be two, but only Aya's departure would be enabled.

`applied.enabled` lists the full events in proposal order. The host can apply any subset in any order, once each, while the plan stays fixed. Record each change when it becomes visible. A delayed notice can still make a publisher wait for evidence of a withdrawal.

Every outstanding withdrawal is enabled. Once the whole list takes effect, every remaining change is enabled too. An empty list means the batch is complete. The [proof](../Proof/DiscoveryHandoff.lean) gives this bound on admission decisions. Delivery and scheduling still depend on the host.

### Replay the log in Lean

From `examples/gallery`, use the same `$out` directory to export the proof. Run its reader with the manifest, policy and log in that order.

```sh
koto link -emit-lean -discover handoff.json -applied "$out/applied.json" pair.json > "$out/Replay.lean"
(
  cd ../..
  lake build Proof
  lake env lean -DwarningAsError=true --run "$out/Replay.lean" \
    examples/gallery/pair.json examples/gallery/handoff.json "$out/applied.json"
)
```

If Aya and Bo both left, that would also make a legal two-event log. Pip would be the only visitor. To tell those histories apart, the [Lean reader](../Proof/DiscoveryInput.lean) decodes the policy and the log from the same bytes it compares with the files. It resolves Cy's join against the Glass declaration and checks the complete event sequence. The exported `fileAccepted` theorem ties that reading to the final roster and the promise at every prefix. `nextChange` identifies exactly the permitted next events. `anyOrder` preserves the promised peer throughout any sequence of distinct enabled changes.

## What a participant contributes

The ordinary [link manifest](linking.md#input-and-result) must contain two finite roles that exchange a message and return. A role may supply a source or a portable image. Here the [visitor](../examples/gallery/visitor.koto) sends readiness and waits for the [guide](../examples/gallery/guide.koto) to confirm it. Each closes its session and releases its own buffer.

The policy names the distinguished request role. Its partner in the manifest is the original host. Each arrival offers a fresh instance of the host program and brings a fresh instance of the request program. Each client can keep its original offer or use one of its alternatives. One offer can serve at most one client. The original pairing therefore always works.

```json
{
  "format": "koto/discovery/1",
  "request": "Pip",
  "accepts": ["Lantern"],
  "kinds": [
    {"name": "Lantern", "accepts": ["Music"], "leave": "retire"},
    {"name": "Music", "leave": "spare"}
  ],
  "events": [
    {"op": "join", "id": "Aya", "generation": 1, "kind": "Lantern"},
    {"op": "join", "id": "Bo", "generation": 1, "kind": "Music"},
    {"op": "leave", "id": "Bo", "generation": 1}
  ]
}
```

Kind names must be unique and distinct from both role names. The root accepts declared kinds. A kind's client can also name the original host as an alternative. Omitted alternatives give no extra choices. The model treats offers of a kind as interchangeable when selecting a provider. The original host is unique. A peer forced by this policy must use that host. The result leaves choices between the other participants open.

Omit `events` for a policy decision alone. An empty array requests the current decision with only the original pair present. Events run in order.

| Operation | Required state | Effect |
|---|---|---|
| `join` | New or retired ID, declared kind and strictly newer positive generation | Add an occupied place. |
| `leave` | Current generation of an occupied place | Remove the client. With `retire` the offer also disappears. With `spare` it stays vacant. |
| `retire` | Current generation of a vacant place | Withdraw its remaining offer. |

Only `join` supplies a kind. Generations are unsigned 64-bit integers. Retirement preserves the last generation for that ID. Reuse the name only with a higher number. A delayed departure cannot remove the new incarnation. The linker rejects an invalid prefix as a whole.

## Reading the result

The `koto/discovery-result/1` report retains the linked pair's participants, source hashes, messages and proof. The messages describe one reference exchange. `policy_sha256` identifies the policy file including any events.

* A positive decision lists the least set of `protected` kinds, omitted if empty. All alternatives of the root are inside. Every occupied place inside can only switch within the set. No place inside is vacant. Each such offer is therefore needed by an existing client.
* A negative decision supplies a `roster` and an `alternative`. Read `first` as Pip's new host kind. Read `others` against the occupied places in roster order, skipping vacant entries. `unused` accounts for every remaining offer. In the withdrawal example, Pip takes Lantern, Aya takes Music, and Grove is unused. The host can hold the round or ask for an explicit choice.
* The current roster lists live IDs, generations and kinds, most recently changed first. A policy counterexample uses a possible roster without IDs. It may differ from the current one. Empty rosters are omitted.

The linker follows the clients displaced by each proposed switch. A spare or a path back to the original host completes a reassignment. Otherwise the visited kinds form the least protected set. Even a kind absent from the current roster can belong to that set. Adding an offer there may require another check.

## Why one finite check suffices

[Discovery.lean](../Proof/Discovery.lean) counts individual offers by permutation. A path to a spare or the original host supplies a complete alternative. Removing cycles lets it use a single instance of each kind. Conversely, inside a protected set the current clients already consume all the offers. There is no capacity for the distinguished client.

`forced_iff` characterizes one roster. `append_iff` characterizes composition. Two areas can combine their rosters exactly when a common boundary protects both. For example, the Lantern pair alone and the Music spare alone both leave Grove forced. Together they admit the switch above.

`representative` reduces the universal question to one place per kind, vacant wherever withdrawal permits it. A boundary for this one roster covers every admitted population. The reduction assumes independently available kinds and phases. A capacity limit or a rule that two kinds must arrive together changes the question.

The Go search visits each reached kind once. With indexed names, search and witness construction take linear work in the roster, kind declarations and alternatives. This cost excludes parsing and proof checking. Discovery adds no dispatch or lookup to the generated endpoint. Each committed pair uses the original code. `interleave` proves that a tagged execution is legal exactly when each pair's projection is legal. `finished` recovers both the forced host and every completed pair's endpoint observations.

## Why the barrier is minimal

Consider any collection of waits from withdrawals to publications. Check two rosters.

1. Apply every publication and just the withdrawals named by the waits.
2. Keep all original participants and apply just the publications outside the waits.

Both rosters are reachable under those waits. If both force the peer, one barrier between the same two groups suffices. Before it opens, the second roster covers every possible switch. After it opens, the first roster does. A spare covers all the switches previously available through its occupied place. The actual roster always has one entry per live ID.

The linker solves two cut problems on the graph of possible switches. It charges one unit per withdrawal in the first and per publication in the second. For each side it also supplies conflicting assignments with disjoint sets of charged events. Every safe plan must involve at least one event from each such set. [Lean checks both bounds](../Proof/DiscoveryBarrier.lean) against the assignment rules, independently of the flow algorithm. [Event replay](../Proof/DiscoveryHandoff.lean) connects the tests to every permitted prefix, including departures that create spares.

This minimizes the number of distinct participants in the waits, counted as membership events. The comparison covers arbitrary fixed waits from withdrawals to publications in this batch. It says nothing about the fewest edges, the most permissive order or the shortest elapsed time. Only the host applies the waits. Pair code and per-poll cost stay unchanged.

## Replay and host obligations

From the repository root, export a certificate and replay it against the original files with the pinned Lean toolchain.

```sh
koto link -emit-lean -discover examples/gallery/handoff.json examples/gallery/pair.json > /tmp/Gallery.lean
lake build Proof
lake env lean -DwarningAsError=true --run /tmp/Gallery.lean examples/gallery/pair.json examples/gallery/handoff.json
lake env lean -DwarningAsError=true examples/gallery/Admission.lean
sh examples/gallery/play.sh
```

The [driver](../examples/gallery/play.sh) compiles both endpoints, holds the ambiguous round and runs the preview and open rosters in 32 independent galleries over `sess`. During handoff, a `tempo` residual tracks which withdrawals the host has observed. The host plays a round after each change. The driver checks the recorded membership order with `-applied` and saves the result in `replay.json`. It checks the session polls separately with `koto link -calls`. The [host](../examples/gallery/testdata/gallery_test.go) must record all visible changes and assign each pair to the intended live owners.

Each held publisher can keep its own set of missing notices. A matching notice must describe a withdrawal already visible to the gallery. Late reports can delay a publication. Duplicates and reports for other generations leave the decision unchanged.

Why keep a set? Suppose the host needs both Aya and Bo. After receiving one notice, receiving Aya's notice again means different things depending on which notice arrived first. More generally, sending every notice except one tests whether that particular notice was already received. An exact monitor must distinguish every subset. The gallery uses a read-only event table and one bit per withdrawal in a 64-bit word. Larger plans can use more words. [Admission.lean](../examples/gallery/Admission.lean) proves the bound and the word operations. For plans that fit in one word, `word_order_iff` relates the offline test to the live one. The log passes exactly when each held publisher could have opened its gate using notices of withdrawals already visible before it published. The host must still deliver truthful notices and enforce the gate.

The certificate checks the encoded session, event replay, and either a least boundary or an alternative assignment. Its reader checks the exact manifest, policy and role bytes, including portable graphs. Go encodes the pair and computes the plan digest. With `-applied`, Lean independently checks the policy, the recorded digest and the ordered changes.

The host supplies a consistent membership snapshot and gives each live session fresh resources and an exclusive owner. A departure changes eligibility for a new round. Existing operations and borrowed bytes remain with their current owners until [settlement](../examples/framed/README.md).
