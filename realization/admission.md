# Releasing storage with outstanding permissions

A read needs permission from both East and West. East has issued permission for request `(7,1)`, then sealed the buffer against new grants. West has issued permission for `(7,2)` and also sealed. The buffer can be released immediately. If both grants named `(7,1)`, their delayed delivery could start a read after release, even while the kernel had no outstanding request. [Executable example](../examples/execution/README.md#outstanding-permissions)

## Admission and release

A physical binding enumerates every class of operation that can borrow one resource incarnation. A class may offer several admission routes. Each route lists the sites whose permissions are jointly sufficient for one immutable request identity. An empty list of sites admits the class directly. Independent bindings for the same incarnation compose by taking the union of their routes.

Each site serializes new grants with its seal. Its report names outstanding grants, including those that could still be in transit. A site can forget a grant once the request has reached its genuine terminal or the issuer has irrevocably withdrawn it before submission. The owner can also learn either disposition after receiving the seal. Submitting work with earlier grants requires no contact with the owner.

For a route of class $c$, let $S$ be its sites whose seal reports the owner has received, $E_s$ the identities in site $s$'s report, and $D$ the dispositions the owner has learned. If $S$ is empty, the route remains open. Otherwise its possible borrowers are

$$
\{q \mid \operatorname{class}(q)=c\} \;\cap\;
\bigcap_{s\in S} E_s \;\setminus\; D.
$$

Release requires every route to have a reported site and an empty candidate set. Any one reported site supplies a finite list of candidate identities. Reports from different sites can arrive at different times. Additional reports and authenticated dispositions preserve a successful decision. A binding with no borrowing routes needs no reports. [Decision and composition](../Proof/LoanAuthority.lean)

The operational proof derives both lifetime conditions. Release excludes all live borrowers, and subsequent admissions cannot borrow the retired resource. The submitter checks permissions for its own identity. The retiree checks the reports it has received. A result, a cancellation request and a nonterminal completion all leave an existing loan live. [Physical protocol and lifetime refinement](../Proof/AdmissionProtocol.lean)

Under independent granting and a fresh identity supply in each borrowing class, every unresolved route has a counterexample. The owner can receive the same ordered reports and dispositions, including retransmissions, in an execution that has issued no physical request. A borrower can then submit. On a two-site route, if one reporter can subsequently name any single key, an exact independent message from the other must distinguish all $2^n$ subsets of $n$ eligible keys. The bound applies to this one-way reporting interface. Correlated permissions and extra observations change what a reporter needs to distinguish. [Reachability and information bound](../Proof/AdmissionEvidence.lean)

## Live route changes

Old grants may still be in transit when a host opens a new route. During that interval, submissions can use either binding. Koto can keep the existing release test exactly when every added route contains all sites of some old route of the same class. There is one degenerate case. An old route with no required sites already blocks every release.

For example, adding an East–West–Index route alongside East–West requires zero extra release checks and zero reports from Index. The old test also returns the same first outstanding request. Adding East alone can make previously disjoint grants usable. In that case the checker evaluates the combined binding. Lean produces an execution with genuine grants in which the old guard releases and the new issuer could then submit a borrower. The criterion assumes each added class has a possible request and the same incarnation keeps its existing seals. [Exact reuse criterion and physical counterexample](../Proof/AdmissionChange.lean)

Omit `add` from the admission binding when there is no replacement. For a replacement, list its borrowing routes in `add`. Use `"add": []` if it cannot borrow the buffer. Koto rejects `"add": null`.

When `add` is present, Koto considers both route families throughout the supplied prefix. It reports `guard_reused` and verifies that choice in Lean, even for an empty array. The host supplies the actual installation order.

## Checking a host trace

Pass the binding in a separate file with `koto trace -admission binding.json -events trace.json endpoint.koto`. The same command accepts portable `.kir`. The binding names the source resource and its routes. Each borrowing request in the trace declares its class. A request which does not borrow this resource omits the class. Every mentioned key includes both token and generation.

The `permissions` array records messages in delivery order. The `after` field counts ordinary trace events before each message. `grant` and `forget` carry a site and key. `seal` carries a site. `report` carries a site and its complete key set. `withdraw` and `learn` carry a key. The checker takes actual admissions, completions and committed releases from the source execution. A noncommitting release poll retains source ownership. A completed terminal still requires delivery to the deciding party before it can discharge an outstanding report there.

The report includes the binding digest and the first remaining obstacle. A route without a key admits fresh identities. A named key could already hold sufficient permissions. The certificate reconstructs the same witness from the owner’s receipts alone. Retransmission preserves the first report’s ordering. A null obstacle means every route has been excluded. Lean checks the same physical events as the endpoint and verifies the release result for every classification of identities outside the recorded inventory. Evidence checking runs offline. The source release and its emitted Go call use their existing representation.

Physical correspondence requires a complete binding for the incarnation, authentic grants and dispositions, stable seals, and a host that obeys the joint admission rule. A fresh incarnation needs its own identity. Crashes that erase a seal or an issuer's withdrawal record require an additional recovery protocol.

## Deriving routes from a Go issuer

An issuer can write from the protected slice after East's permission arrives and before West's arrives. Even if both sites have issued grants for the same key, the write can begin while West's grant is in transit. The owner must therefore account for a borrower with East alone. Inside the issuer both tests still matter.

The trace identifies each submission function by its Go name. The blank identifier `_` cannot name an entry. Each function takes a backend, the protected slice, a map of delivered grants, the current request key, a file descriptor and an offset. The key has unsigned 64-bit token and generation fields.

The issuer looks up a grant by site and full request key. A site name must decode to a nonempty UTF-8 string so that the Go map and the JSON trace identify the same site. For example, `"東"` and `"\xe6\x9d\xb1"` name one site. Koto rejects `"\xff"` because JSON encoding would change the key.

Branches may use Boolean combinations of grant lookups, immutable local aliases and early returns. A successful path submits a direct `urex.WriteOp` and returns its token, the same buffer variable and the error. Independent buffers are nonempty byte literals owned by the caller through completion. A refusal returns `0, nil, iox.ErrWouldBlock`. A successful entry must have one footprint for its immutable request. If two delivery states select different backing stores, the checker reports both. [Go example](../examples/execution/testdata/issuer.go) · [Source reader](../internal/refine/issuer.go)

Let $P$ contain the grants required on a path to the protected slice and $N$ the grants required to be absent. Suppose the issuer has received at least $L$ and the sites have issued at most $U$. Some delivery state can take the path exactly when $L \subseteq U$, $P \subseteq U$ and $(L \cup P) \cap N = \varnothing$. With issued grants alone, the inclusion-minimal positive sets of the feasible borrowing paths give the unique route family up to ordering and repeated sites.

An issuer may check East, consult an override and then check East again. Both reads of East must agree because the delivered grants are stable for one call. Koto keeps the override test and uses the first answer wherever the same path consults East again. A different path can still receive a different answer.

Each path in the compiled decision tests a site at most once. Every path is feasible, so the owner can collect its positive requirements directly.

Suppose a write already requires East. A later guard refuses the write if the caller belongs to a group, the group is blocked and East is absent. The issuer checks the block only for group members. Since East has already granted permission, neither membership nor the block can prevent the write.

Koto keeps both reads for replay. To derive the owner’s routes, it first removes the block test because both answers lead to the same continuation. The two membership branches now agree, so it can remove the membership test as well. Every route that includes either grant has a matching route without it.

The certificate checks that this simplification preserves the decision and the order of the minimal routes, including the first obstacle the owner reports. Distinct remaining continuations can still produce exponentially many paths. [Guard substitution, sharing and route order](../Proof/Issuer.lean)

Two checks executing in one call share a delivery state. A surrounding component can require delivery of every issued grant relevant to either implementation. Consequently two implementations agree in every such positive context exactly when they agree on borrowing for every delivered set. The compiler can use the owner’s simpler predicate at this intermediate point exactly when additional deliveries preserve borrowing. [Context and erasure theorems](../Proof/Issuer.lean)

Run `koto trace` with `-issuer original.go` to derive the binding. To check it again, save `execution.admission.derived` as `binding.json` and repeat the command with `-admission binding.json`. Koto checks that the declared and derived routes cover each other.

With `-next-issuer revised.go`, Koto derives [the replacement’s routes](#live-route-changes) under `add`. The original issuer’s grants still count throughout the overlap.

A recorded `install` changes the active issuer once. Each request names its authenticated Go `entry`. A `deliver` message makes an issued grant available to that key at the issuer. A `refused` message records a call whose guard returned before submission. The key remains usable until terminal completion or irrevocable withdrawal. Lean checks the installed implementation, the delivered grants and the backing at each reported admission. `-proof file.lean` writes the checked certificate, including the digests of the input Go files. [Execution proof](../Proof/IssuerExecution.lean) · [Replay example](../examples/execution/README.md#issued-and-delivered-grants)

## Reuse after the issuer exits

A queued authority can still reach another process after its sender exits. An admitted request can also hold the backing after the submitter closes its descriptor. Give each entry a set of ranges that stay occupied through every possible use of that incarnation. The host supplies the ranges and their physical meaning. For each entry, Koto checks all supplied issuer versions for a path that uses the protected slice. A borrower in this calculation is a holder that could use the backing, including a holder that has yet to submit.

In the [exclusion layout](../examples/execution/exclusion.json), `resource` names the protected slice and `entries` maps each Go function name to an array of unsigned 64-bit range IDs. Each name must appear exactly once, even if several issuer versions define it. The checker treats each array as a set. For example, `[1, 0, 1]` and `[0, 1]` produce the same range requirement.

At a fixed instant each probe reveals whether any holder occupies its range. Assume any subset of the listed entries may coexist. An independent entry can mask a range indefinitely while the backing is safe. Remove all such ranges from each borrower's alternatives. An exact release test must cover every remaining requirement. An empty requirement makes exact detection impossible. Otherwise the compiler selects a smallest covering set. Its size is also a worst-case lower bound for every deterministic adaptive test with this observation interface. The finite search runs offline and can be exponential. [Decision, compiler and lower bound](../Proof/Exclusion.lean)

A component exports the ranges independent entries can occupy and its inclusion-minimal requirements. When linking two components, remove each component's masked ranges from the other's requirements, combine them and remove redundant supersets. On every feasible component, both its local decisions and its mask are observable through composition. A context consisting of one extra borrower can distinguish any difference in the mask. Components that already admit no exact test remain infeasible on extension. [Separate compilation](../Proof/ExclusionInterface.lean) · [Contextual equivalence](../Proof/Exclusion.lean)

During concurrent execution the releaser acquires each selected range exclusively and holds it through reuse, for as long as the old incarnation could still admit an entrant. New issuers must acquire all their declared ranges before use. Transfers preserve them through delivery and through the last physical use of a submitted request. Under that binding the release theorem applies across grants, copies, completion and process death. The application needs separate evidence if it must report a lost write's outcome. The compiler leaves endpoint instructions unchanged. The host pays for its acquisitions, transfers and retries. [Operational proof and an unsafe sequence of transient observations](../Proof/ExclusionExecution.lean)

### Taking one range at a time

An unfinished entrant may hold every range except its last one. If two selected ranges belong to that entrant, one will appear busy before the entrant is authorized. A different test might try to interpret that partial observation. With arbitrarily many simultaneous attempts, Lean proves that an exact deterministic test exists for some acquisition order precisely when a set of ranges meets **each borrowing entry exactly once** and every independent entry zero times. Acquire the unique selected range last. The compiler checks all original rows when choosing this set. Even a row redundant in the whole-holder decision may rule out a serial order. Its ordinary minimum remains available to hosts with atomic grants. [Order synthesis, partial prefixes and lower bound](../Proof/ExclusionAcquisition.lean)

For borrowers holding pairs `{0,1}`, `{1,2}`, and `{0,2}`, two ranges suffice to observe complete holders. Every serial order permits an unfinished group to mask the addition of a completed borrower. In other layouts serial acquisition remains possible but costs an extra probe. The report's `acquisition` field gives its own minimum and per-entry order, or null when this observation interface cannot distinguish the two cases. [Executable example](../examples/execution/README.md#choosing-exclusions)

The build must use the selected source for every entry capable of submitting this backing. The checker trusts its Go syntax extraction, the authenticity of each entry and key, and the runtime's implementation of the native write. The issuer reads a stable grant map throughout each call. Independent delivery, a valid nonempty protected slice, favorable device admission and the returned buffer's lifetime are physical premises.
