# Skill: Verify Session Duality and Projection

## Trigger

verify duality, check projection, dual protocol, DUAL-INV, PROJ-DUAL

## Result

Check protocol duality, guardedness, projection and merge. For a pair of implementations, check their entry and exit frontiers and their reachable exchanges.

## Workflow

### 1. Compute Dual

For each declared `S_name = S`, establish `WF_S(S)`. To compute `dual(S)`,
swap sends with receives (`DL-SEND`, `DL-RECV`) and selections with offers
(`DL-SELECT`, `DL-OFFER`). Recurse under each binder (`DL-REC`) and keep
`end` and bound variables in place (`DL-END`, `DL-VAR`).
[Session formation and duality rules](../../metatheory/sessions-outcomes.md#vii1--duality-and-local-well-formedness)

### 2. Verify DUAL-INV

Confirm the involution property:

```text
dual(dual(S)) ≡ S   (structural equality up to α-equivalence)
```

Failure identifies a structural error in recursion or branching.

### 3. Verify PROJ-DUAL (for binary globals)

For each named global type `G_name = G` with `roles(G)={p,q}`:

1. Compute `proj(G, p)` and `proj(G, q)` using `EP-*` rules.
2. Verify: `dual(proj(G, p)) ≡ proj(G, q)`.
3. If this fails, the binary global type has a projection conflict.

Do not apply pairwise `PROJ-DUAL` to an arbitrary pair of roles in a
multiparty global type. Multiparty safety instead requires every projection to
be defined, all uninvolved-role branch merges to succeed, and the local
compatibility obligations declared by the choreography to hold.

### 4. Verify Merge Condition

For global types with more than two roles, check that uninvolved-role
projections are mergeable:

```text
∀r∉{p,q}. defined(merge(proj(G₁,r),proj(G₂,r)))
```

Apply this obligation at every canonical binary choice. Surface n-ary choices
must first elaborate to the binary core; branches that project differently for
an uninvolved role fail the merge obligation.

### 5. Check Guardedness

Apply the [guardedness check](../../rules/modeling/guardedness.md) at every
recursive binder, retaining outer scope and respecting shadowing. Report
unbound variables, immediate self-reference, and noncontractive paths separately.

### 6. Check the paired behaviors

At each reachable session step check the output against the peer’s input and
continue with the actual value or label. At a bind, pass its result and world
to the continuation. Check that the exit frontiers are dual or jointly
absent. State the transport, terminal and progress premises for a suspended
or infinite execution. This establishes the `DT-PAIR` premise of `P-COMP-SESS`.

When the application also requires exact projected languages, check
`DT-TRANSFORMER` on the same closing instances. For a guarded infinite trace,
justify its productive execution. [Session observations and pairing](../../metatheory/sessions-outcomes.md#vii3--session-transformer-lift)

For a component replacement, identify whether its peer must stop at the
declared exit or may continue through it. In the finite binary fragment,
the latter contract is decided by equality of normalized local behaviors
when equality of result values is decidable. [Closing experiment](../../correspondence.md#when-may-another-component-continue-on-the-session)

### 7. Durable Output

If the target already has a Koto model and the result will be useful again,
record the protocol, its dual, and the argument in that model's derivation
section. For example, `S = μα.!Bool.α` has dual `μα.?Bool.α`.
Taking the dual a second time recovers `S`. In both types a communication
guards the return to `α`.

## Optional Tool Verification

If a checker or dual printer exists in the target project, run its documented verification commands and record the command, version, and result with the target model. Otherwise, verify by the declarative rules above and state that scope.

## Constraints

- Must verify `DUAL-INV` before claiming a protocol duality result.
- Must verify `PROJ-DUAL` before claiming binary global-type projection safety.
- Must verify guardedness for recursive protocols.
