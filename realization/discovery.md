# Discovering a peer as players join and leave

Pip visits a gallery with a guide from Grove. Pip would also accept a Lantern guide. Aya holds the only Lantern place and would accept Music instead. Bo takes the Music place.

Can Pip count on Grove? While both places are occupied, yes. If Bo leaves and the Music guide stays available, Aya can switch to Music and Pip can switch to Lantern. Pip's own preferences never changed.

Run the four [gallery](../examples/gallery/pair.json) cases from the repository root with the [matching CLI](../tooling.md#build) on `PATH`. Stay in `examples/gallery` for the later commands until the [final replay](#replay-and-host-obligations).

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

`current` answers for the roster after the supplied events. `policy` asks whether the answer holds for every finite population allowed by the declarations, with arbitrary multiplicity. When an action depends on the current answer alone, serialize installation with membership changes or recheck at the point of commitment. A policy guarantee also applies at every successful prefix of the same policy.

[Order the changes](#which-changes-have-to-wait) · [Check the log](#did-the-host-follow-the-plan) · [Move the observer](#moving-the-observer) · [Read the evidence](#reading-the-result) · [Replay the proofs](#replay-and-host-obligations)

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

Leave Cy pending until Aya's departure is visible. Bo can leave at any time. Waiting for Bo instead would work too. Koto selects one plan with the fewest participating changes. Enforce it until the host installs a checked replacement or [checks the plans together](#can-publishers-follow-different-rules).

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

### Can the host drop the remaining waits?

Suppose Bo leaves first. Aya can no longer switch to Music, so Pip still needs Grove even if Cy arrives now. The installed plan still tells Cy to wait for Aya. Check both facts at the same point in the log.

```sh
jq '{format: "koto/applied/1", plan_sha256: .proof.certificate_sha256,
     events: [{op: "leave", id: "Bo", generation: 1}]}' "$out/plan.json" > "$out/bo.json"
koto link -discover handoff.json -applied "$out/bo.json" pair.json |
  jq '.applied | {enabled: [.enabled[].id], all_orders: .publications_first.forced}'
```

With Aya selected, the result is `{"enabled":["Aya"],"all_orders":true}`. The first field gives the host its current permissions. The second says that a replacement plan can let the remaining changes happen in any order.

One replay decides this question. Koto applies every pending publication and delays every remaining withdrawal. This gives visitors the most room to switch guides. If Pip still needs Grove, every subset in every order preserves that choice. Otherwise, `applied.publications_first.roster` and `alternative` show how the choice could change. Try the same command with an empty `events` array in the log. Cy could arrive before either departure and Pip could take Lantern.

To get a replacement plan, add the recorded changes to the history and remove them from the proposal.

```sh
jq --slurpfile log "$out/bo.json" \
  '.events += $log[0].events | .handoff -= $log[0].events' handoff.json > "$out/rest.json"
koto link -discover "$out/rest.json" pair.json | jq .handoff
```

Both lists are empty. The host can install this plan if the visible history still matches, including the generations. Until then, follow the original plan. Keep the original log for replay and start a fresh log with the new plan's digest. Existing sessions stay with their owners.

### Can publishers follow different rules?

Suppose the gallery wants to admit Cy as soon as **either** Aya or Bo leaves. Some publishers still follow the original rule. Can they keep serving visitors while the others switch?

Use `koto/rollout/1` at the point where the rules begin to overlap. Keep `events` for the changes already visible under the original plan. List every plan that may still authorize an event, including the original if it stays live. Start with an empty `commits` array. In this example Aya was selected and neither visitor has left yet.

```sh
jq --slurpfile batch handoff.json '
  {format: "koto/rollout/1", plan_sha256: .proof.certificate_sha256,
   events: [], plans: [.handoff, {
     wait_for: [$batch[0].handoff[] | select(.id == "Bo")],
     hold: .handoff.hold}], commits: []}' "$out/plan.json" > "$out/proposal.json"
koto link -discover handoff.json -applied "$out/proposal.json" pair.json |
  jq '.applied.rollout | {compatible, guard}'
```

Both plans hold Cy. The returned `guard.wait_for_any` contains two alternatives, one for Aya and one for Bo. The publisher can admit Cy after it sees a matching departure from either list. For a longer list, **every** withdrawal in that list must be visible. Pieces of different lists cannot be combined. A change outside `guard.hold` needs no notice.

Keep the proposal fixed and append changes to `commits` in visibility order. Try Bo's departure followed by Cy's arrival.

```sh
jq '.commits = (.plans[1].wait_for + .plans[1].hold)' "$out/proposal.json" > "$out/mixed.json"
koto link -discover handoff.json -applied "$out/mixed.json" pair.json |
  jq '.applied.rollout | {next: [.enabled[].id], present: [.roster[].id]}'
```

The result is `{"next":["Aya"],"present":["Cy","Aya"]}`. The original plan alone would have kept Cy waiting. The fields directly under `applied` still describe the instant before the change of rules. Use `applied.rollout.enabled` and `applied.rollout.roster` for the state after the commits. Each enabled change can happen once, in any order. The guard omits already visible withdrawals, duplicate alternatives and supersets. An empty alternative `[[]]` means every pending publication can proceed.

Each plan must list distinct full withdrawals in `wait_for` and distinct full publications in `hold` from this batch. A leave that creates a spare belongs in `hold` if it needs to wait. Check the whole family together. A sequence of changes authorized by three different plans may escape every pairwise check.

If `compatible` is false, keep the installed plan. `conflict.events` gives a permitted continuation under the proposal, and `conflict.roster` and `conflict.alternative` show how Pip could switch guides. Try setting the second plan's `wait_for` to `[]` before any commits. That plan would admit Cy immediately. The linker rejects commits under an incompatible proposal.

### Which notices must reach a publisher?

Suppose one plan waits for Aya and another waits for **both** Aya and Bo. As soon as Aya leaves, some plan permits Cy to enter. A host that switches to the second plan still needs to know whether Bo left. The two questions call for different information.

Try the stricter plan with the original proposal, before either departure.

```sh
jq '.plans[1].wait_for += .plans[0].wait_for' "$out/proposal.json" > "$out/strict.json"
koto link -discover handoff.json -applied "$out/strict.json" pair.json |
  jq '.applied.rollout | {any: (.guard.wait_for_any | map(map(.id))),
      routes: [.routes[] | [.withdrawal.id, (.publications | map(.id))]]}'
```

The combined guard mentions only Aya. The routes send both Aya's and Bo's departure notices to Cy's publisher. The command prints IDs for readability. Match the full events at runtime, including their generations.

* Use `guard` when any plan can authorize the next change.
* Use `routes` when a publisher must answer for a particular plan. Subscribe to each withdrawal whose `publications` include a change you own. Owners of several changes can share one copy of each notice. Select one plan and test all its outstanding waits if it holds the publication.

The linker lists both ends in proposal order. A commit removes the corresponding source or destination. Empty rows disappear. On a compatible rollout, an absent `routes` field means no pending publication needs a notice.

### Moving the observer

Keep the plans and event table fixed during the move. For each required withdrawal, suppose the old observer's snapshot includes every report before position `cut` and the new subscription delivers every report from position `start` onward. Each source can use its own positions. The exact condition for recovering every plan's answers for all histories is **`start ≤ cut` at each required source**.

For example, a snapshot through position 6 and a subscription from position 7 cover the whole history. Starting at 8 can miss Bo's departure at 7. Even a copy of the entire old history would leave the replacement unable to distinguish that case from Bo staying. An overlap is harmless because receiving a notice twice has the same effect as receiving it once.

In the [gallery](../examples/gallery/testdata/gallery_test.go), a set bit means a withdrawal is still missing. Combining the two words with bitwise AND keeps a bit set only if both observers missed the notice. The host can switch plans without replaying the event log. A source covered from position zero needs no snapshot bit.

The [transfer proof](../Proof/DiscoveryNotice.lean) assumes delivery over those ranges. It tells us what the replacement will know once the reports arrive. The host still needs to decide when to switch.

### When can the replacement take over?

Suppose Cy can join after either Aya or Bo leaves. The replacement receives a snapshot with both departures outstanding. Bo leaves before the reply arrives. The roster owner now expects one outstanding departure, so it rejects the reply reporting two. The old publisher remains active. Once the replacement learns about Bo, its next reply reports one. The owner can switch immediately, even though Aya is still here.

Why does a count suffice? For a fixed publication, count only distinct withdrawals in its routing table. Every report at the replacement must come from an already visible withdrawal. Its set of known withdrawals is therefore a subset of the owner's. If their missing counts agree, the sets coincide. Even a delayed reply works if it still matches, since neither side forgets a withdrawal during the move.

The [gallery host](../examples/gallery/testdata/publication_test.go) opens a fresh session for each move. It records each change once at installation, forwards the old observer's word and merges subsequent copies. The replacement replies with the number of set bits. The owner checks the binding and current count in the same serialized step that revokes the old publisher. If the old publisher admits Cy first, that consumes the right and cancels the move.

The count alone cannot distinguish Aya from Bo. The replacement keeps the word to answer individual plan queries. For *n* routed withdrawals, the [receipt proof](../Proof/DiscoveryReceipt.lean) shows that *n* + 1 possible replies are necessary and sufficient for one independent answer to the owner's comparison. The gallery fits all 65 possibilities in one byte. This assumes a fixed table, truthful endpoints and one reachable owner. A move can wait indefinitely if useful reports stop arriving. Existing sessions and loans stay with their original owners.

### Can one reply serve several publishers?

A roster owner may want to choose which rooms to move *after* receiving a reply. In the [four-room gallery](../examples/gallery/shared.json), Iris and Fern affect all four publishers. Lily, Rose and Aster each affect three. The [plans](../examples/gallery/testdata/shared_test.go) give every room a different view.

| Publisher | Also waits for notices from |
|---|---|
| Arch | Lily, Rose, Aster |
| Bay | Lily, Rose |
| Court | Lily, Aster |
| Deck | Rose, Aster |

Suppose the replacement knows that Lily and Rose left. While its reply travels, Aster leaves. Bay can switch immediately. The other three publishers must wait for another reply. Each owner can make that decision from the same message and its own visible notices.

One way to encode this reply by hand is to count the common departures still missing and keep three flags for the selective departures already seen. If the count is positive and the flags reach every room, subtract one from the count and invert all three flags. Only the message changes. The observer keeps the original notices.

Each owner compares its current missing count with the received count. At equality it checks its own flags directly. At one more it checks the inverted flags. Otherwise it waits. A plain reply cannot report fewer missing common departures than the owner knows about. For an inverted reply, every room can spot at least one departure it has already seen whose flag was cleared. That prevents a delayed reply from passing the direct check when another common departure becomes visible.

Four separate counts have 24 possible combinations. This scheme uses eight flag patterns at count zero and four each at counts one and two. [Lean proves](../examples/gallery/Shared.lean) that all 16 labels are necessary even if the decoder can consult the whole legal log. The gallery carries the four-bit value in one byte over a session bound to these candidates. The comparison authorizes a switch only while the owner still holds the publishing right. The label alone carries no authority.

### How small can the reply be?

The linker can derive a minimum table directly from the rollout. Start with the two departures that matter to Cy. From `examples/gallery`, use the [stricter plan](#which-notices-must-reach-a-publisher) from above.

```sh
koto link -receipts 3 -discover handoff.json -applied "$out/strict.json" pair.json |
  jq '.applied.rollout.receipts | {alphabet, labels, groups: [.groups[].withdrawals | map(.id)]}'
```

Aya and Bo reach the same publisher. A reply needs three values for zero, one or two departures seen. If the observer and owner have each seen one, they must have seen the same one. Every observation at the replacement already holds at the owner. The replacement still needs to remember **which** player left to handle a duplicate or answer a plan query.

With a fixed snapshot, the [gallery](../examples/gallery/play.sh) derives two tables for the same five departures using `-receipts 32`. Only the plans change.

| Notices required by each room | Grouped keys | Minimum labels | Fixed-width bits |
|---|---:|---:|---:|
| Two departures reach all four rooms, each other departure reaches three | 24 | 16 | 4 |
| Arch watches all five, Bay watches Iris and Fern, Court watches Iris, Lily and Rose, Deck watches Fern, Lily and Aster | 32 | 26 | 5 |

In the second case, at most 25 reports can be distinguished from one another in pairs. Why does the observer need a 26th label? Reusing a label for one pair restricts how the other reports can share labels. The [checked example](../examples/gallery/Gap.lean) shows that every assignment of 25 labels makes at least one room give a wrong answer.

Use `applied.rollout.receipts` for one fixed rollout and attempt. Each entry in `groups` lists withdrawals with the same audience and the publications that observe them.

1. **Send once.** Count the distinct withdrawals seen in each group, multiply each count by its group's `stride` and add the products. Use this zero-based key to read `labels[key]`. The result is below `alphabet`.
2. **Track only local departures.** A publisher starts with every key possible. When a new notice reaches it, discard keys whose count in that group falls below the publisher's count. The count at key *i* is `(i / stride) % (1 + len(withdrawals))` using integer division. Duplicate notices leave the set unchanged.
3. **Check the reply.** Accept if any surviving key carries the received label. The actual report was at or behind the publisher's current counts. A surviving key is at or ahead of them. Two such keys can share a label only if the publisher sees identical counts. Inclusion then gives agreement on the individual notices.

For up to 64 keys, the [gallery host](../examples/gallery/testdata/receipts_test.go) stores this set in one word. A precomputed mask for each label makes the final comparison a single intersection and a test for zero. The host checks the session binding and transfers the publishing right separately. Keep the table fixed while replies are in flight. A new prefix can change the meaning of a label.

The positive limit `N` in `-receipts N` bounds the number of keys. For each group of size *s*, there are *s* + 1 counts. Multiply these numbers across groups to get the table size. With no routes there is one key and one label, so no payload bits are needed. The request fails if the table exceeds the limit, the rollout is incompatible or `-timeout` expires. The linker compares pairs of keys and can explore exponentially many assignments. Omit `-receipts` to inspect routes or a conflict without running this search.

### What if the snapshot changes after the reply?

Suppose Cy's replacement sends a count of one. Aya and Bo have both left by the time Cy reads it. A snapshot covering Aya makes the replacement current if it heard about Bo. If it heard about Aya, Bo is still missing. To let Cy choose the snapshot after the reply arrives, declare which pending withdrawals a snapshot may supply.

```sh
jq '.snapshot_sources = .plans[0].wait_for' "$out/strict.json" > "$out/snapshot.json"
koto link -receipts 4 -discover handoff.json -applied "$out/snapshot.json" pair.json |
  jq '.applied.rollout.receipts | {alphabet, labels, snapshot_sources}'
```

The result needs four labels. Each event in `snapshot_sources` gets its own digit. Supply distinct, complete withdrawal events from the routes that remain after `commits`. Omit the field or use `[]` for the fixed case. A nonempty list requires `-receipts`.

The sender computes the same kind of key as before. At the owner, discard keys only on departures **outside** `snapshot_sources`. Intersect the remaining keys with those carrying the received label.

- If none remain, at least one missing notice is outside the snapshot's scope. Wait for another report.
- Otherwise choose any remaining key. For each eligible withdrawal visible to this owner, a zero digit marks a missing notice. Every surviving key gives the same answer on this row.

For several rooms, take the union of their missing notices. One snapshot suffices exactly when it covers that union. The snapshot must come from an actual prefix of the same history, and every routed withdrawal in that prefix must be eligible. Merge it into the replacement before installation. The report must come from this attempt, the replacement must retain what it reported, and the owner must already know every reported withdrawal on its row. Check that the publication is still pending when switching.

For the first four-room layout, the choice changes the smallest possible reply.

| Departures a snapshot may supply | Keys | Minimum labels |
|---|---:|---:|
| None | 24 | 16 |
| Lily | 24 | 20 |
| Iris | 32 | 24 |
| All five | 32 | 32 |

In the [live handoff](../examples/gallery/testdata/shared_test.go), Lily leaves before the snapshot and Aster leaves after it. Bay only needs Lily's departure. It can use the first reply while Arch, Court and Deck wait for a reply that includes Aster.

### Can a reply survive a change of plans?

Iris and Fern used to reach the same rooms. Either departure alone produced label `14`. Now Court needs Iris, Lily and Rose. Only Iris has left as far as Court can see. If the replacement reported Iris, Court can switch. If it reported Fern, Court still needs to supply Iris. Both reports fit the same label and the same local view.

Keep the original table and the binding to the report. Check the new plans at the current prefix and collect the withdrawals their publishers need. For those withdrawals, the owner must know every event the replacement reported. A supplied snapshot must also contain only genuine events visible on that row. Other withdrawals can remain unknown.

The [gallery host](../examples/gallery/testdata/recheck_test.go) asks which old reports fit those observations. It checks the label against a range of counts in each original group. The upper bound counts everything the report may contain, including withdrawals outside the new row. To test whether a switch could succeed, the lower bound counts visible withdrawals still needed after the snapshot. A newly required withdrawal outside the original table must come from another source.

| Result | What the owner knows | Next step |
|---|---|---|
| Impossible | No original report fits. | Check the binding, label and view. |
| Ready | Every possible report suffices. | Merge the snapshot and check the publishing right. |
| Stale | Every possible report falls short. | Supply more notices or obtain a fresh report. |
| Ask | Some reports suffice and others fall short. | Ask the sender whether its original report contains all the requested notices. |

The request contains every still-needed notice that at least one possible report omits. Supplying all of them always suffices for a consistent label. Removing even one loses that guarantee. Different reports may account for different omissions.

In Court's case, the question is “Did the report include Iris?” A yes or no settles it. If Bay can also establish that Fern was still present, the combined view already rules out every alternative to Iris. A host may combine observations only about the same report at a consistent cut.

One bit counts the answer alone. The request, session and identity of the move still have a cost. The replacement must retain its reported notices. Serialize the final check against the current view and install the candidate at most once. A label grants no publishing rights.

### Can the sender keep just one bit?

If the sender cannot keep the original report to answer questions about individual notices, let the linker choose a single question in advance. The sender keeps one bit alongside the attempt. Every room can use the same answer, even when the rooms switch to different plans.

Try the two departures from the [stricter plan](#which-notices-must-reach-a-publisher).

```sh
koto link -followup -receipts 4 -discover handoff.json -applied "$out/strict.json" pair.json |
  jq '.applied.rollout.receipts | {labels, followup}'
```

The four reports give `labels = [0,1,1,2]`. The inverse table is `followup = [[0,0],[1,2],[3,3]]`. The two middle reports still share label 1. The owner knows the sender saw exactly one departure. If a later plan needs to know which visitor, the bit distinguishes the two keys.

1. **At the sender**, compute the key as before. Send `m = labels[key]` and retain `key != followup[m][0]` for this attempt.
2. **At the owner**, use the label alone for the original plans. After a change, [recheck](#can-a-reply-survive-a-change-of-plans) the label first. Only an ambiguous result needs the bit. The request carries no list of notices.
3. **On receiving the bit**, read the first key in `followup[m]` for false and the second for true. Each group contains one withdrawal. It was reported exactly when its stride bit is set in the key. Equal keys mean the label alone identifies the report.

In the [gallery handoff](../examples/gallery/testdata/followup_test.go), label 1 means either Iris alone or everyone except Iris. The snapshot supplies Lily, Rose and Aster. Court still needs Iris and Deck needs Fern. A false answer lets Court move. A true answer lets Deck move. The other room keeps its original publisher.

For these five departures, the original plans need 16 labels. With a fixed follow-up answer they need 20. Allowing Lily in `snapshot_sources` for the original plans raises that number to 22. The [minimum](../correspondence.md#linked-execution-and-kernel-judgments) counts distinct first replies. It excludes the session, request and time spent waiting.

With `-followup`, the limit in `-receipts N` must fit every subset of the routed withdrawals, even when two withdrawals reach exactly the same rooms. Keep the original table and session binding. The bit recovers membership in the old report only. Verify the new plans and the current publishing right before installing the replacement.

Two independent rooms can also [share one answer](placement.md). The first messages depend on whether one observer sees both reports. The local decisions stay the same in either placement.

### Why the rollout check covers every order

First publish everything that at least one rule leaves unconditional. Then, starting again from the same visible prefix for each rule, take its outstanding withdrawals and publish everything remaining. For *n* rules these *n* + 1 roster tests suffice, even for rules that have never been checked separately.

Each test is an allowed history. Conversely, until one rule's withdrawals are all visible, every publication is covered by the first test. After that point, the test for that rule covers all publications. Additional withdrawals can only remove choices. [The proof](../Proof/DiscoveryRollout.lean) establishes the equivalence for any prefix of the same independent batch. The host must keep that prefix current when installing the rules and ensure every published change has exactly one owner.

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

For the remaining batch, `peakReplay` checks the roster after all pending publications. The certificate proves either `allOrders` or `orderMatters` from that roster. To replay the rollout, substitute `mixed.json` for `applied.json` in both commands. The [rollout certificate](../correspondence.md#linked-execution-and-kernel-judgments) checks the family and its commits. On success, `guardExact` connects the notice lists to the plans, `mixedNext` identifies the changes permitted next and `routesExact` checks the routes. Use `strict.json` to see a certificate with two active routes.

For a reply table, add `-receipts 3` and use `strict.json` for both steps. The exported proof accepts an optional fourth path where it writes the table after checking the three inputs. The theorem `replyExact` connects a delayed reply to each plan's answers. The theorems `replyUpper` and `replyMinimum` establish the exact number of labels.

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

Return to the repository root. Export a certificate and replay it against the original files with the pinned Lean toolchain.

```sh
koto link -emit-lean -discover examples/gallery/handoff.json examples/gallery/pair.json > /tmp/Gallery.lean
lake build Proof
lake env lean -DwarningAsError=true --run /tmp/Gallery.lean examples/gallery/pair.json examples/gallery/handoff.json
lake env lean -DwarningAsError=true examples/gallery/Admission.lean
sh examples/gallery/play.sh
```

The [driver](../examples/gallery/play.sh) compiles both endpoints, holds the ambiguous round and runs the preview and open rosters in 32 independent galleries over `sess`. It tries the original plan in one run and both rules together in another. A `tempo` residual tracks withdrawal notices. The host plays a round after each change. The driver checks both histories with `-applied`, saving `replay.json` and `mixed-replay.json`. It checks the session polls separately with `koto link -calls`. The [host](../examples/gallery/testdata/gallery_test.go) must record all visible changes and assign each pair to the intended live owners.

Each held publisher can keep its own set of missing notices. A matching notice must describe a withdrawal already visible to the gallery. Late reports can delay a publication. Duplicates and reports for other generations leave the decision unchanged.

Why keep a set? Suppose the host needs both Aya and Bo. After receiving one notice, receiving Aya's notice again means different things depending on which notice arrived first. More generally, sending every notice except one tests whether that particular notice was already received. An exact monitor must distinguish every subset. The gallery uses a read-only event table and one bit per withdrawal in a 64-bit word. Larger plans can use more words. [Admission.lean](../examples/gallery/Admission.lean) proves the bound and the word operations. For plans that fit in one word, `word_order_iff` relates the offline test to the live one. The log passes exactly when each held publisher could have opened its gate using notices of withdrawals already visible before it published. The host must still deliver truthful notices and enforce the gate.

For several alternatives, the gallery shares the word across all their distinct notices. A fixed mask per alternative selects the bits that still matter to that alternative. When one mask has no missing bits, the combined guard opens. `word_run_iff` proves the correspondence for up to 64 distinct notices. A publisher that only needs this combined answer can sometimes forget more. In the rollout run, the [replacement](#when-can-the-replacement-take-over) receives Bo's departure after the initial snapshot. It can then admit Cy under the second plan while the first still says to wait. `word_transfer` checks the merge and `word_receipt` checks when the replacement can answer every subsequent choice of plan.

The certificate checks the encoded session, event replay, and either a least boundary or an alternative assignment. Its reader checks the exact manifest, policy and role bytes, including portable graphs. Go encodes the pair and computes the plan digest. With `-applied`, Lean independently checks the policy, the recorded digest and the ordered changes.

The host supplies a consistent membership snapshot and gives each live session fresh resources and an exclusive owner. A departure changes eligibility for a new round. Existing operations and borrowed bytes remain with their current owners until [settlement](../examples/framed/README.md).
