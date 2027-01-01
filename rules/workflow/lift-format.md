# Target-Owned Koto Lift Format

A lift records how a target's behavior corresponds to a Koto term and its judgment.

## Naming Convention

Reusable Koto-formal lifts are written under the target-owned documentation root when the target project supplies one. The storage root name and target-scope name are not part of Koto semantics:

```text
{target-root}/{target-scope}/lift/{concept}.md
{target-root}/{target-scope}/lift/INDEX.md
```

Examples:

- `{target-root}/transport/lift/lobby-protocol.md`
- `{target-root}/runtime/lift/file-io-handler.md`
- `{target-root}/context/lift/router-middleware.md`
- `{target-root}/outcome/lift/result-bridge.md`

Rules:

- `{target-scope}` = the primary target component, package, module, service, or document family the term describes.
- `{concept}` = kebab-case descriptive name, usually 2–5 words.
- Target-local lift filenames do not repeat the target-scope name.
- Durable evidence, decisions, and closed verdict rationale go to `notes/`, not `lift/`.
- Maintain Koto's own definitions directly in the specification, workflows, rationale, or references.

---

## File Structure

````markdown
# {Concept} Koto Lift

## Status

active | merged | needs-update

## Koto Artifact

Write the source term `e_target` and its effect row `Δ_target`. If it uses a
wire format, give the fields of `M` in wire order and its message type `τ_M`.
Give the local session `S_target` or global protocol `G_target` when applicable.

```text
M = [(f_i : τ_i)]_{i∈I}
τ_M = elab(M)
Δ_target = {family::op_j : τ_j ⇝ σ_j}_{j∈J}
```

## Judgment

```text
Γ | Θ ⊢ e_target @ r : T | Δ_target ▷ Θ'
  ; χ ; Σ ; Μ ; Φ ; Π

Obs[P,E] = P × Ctrl[E]
```

Say explicitly if the model uses no session, runner memory, or temporal
assumptions. If a session is present and the term leaves it unchanged, its
transformer is `id_Σ`.

`M`, `Δ_target`, `S_target`, and `G_target` name parts of the model in the
metalanguage. Write the term using Koto's declared source constructors.

## Surface Map

- Code:
- GoDocs:
- README:
- README translations:
- Docs:
- CI:
- Tests:

## Derivation

Record the typing, reduction, duality, Kripke, correspondence, and verification
steps that make the lift valid for the target surface.

## Obligations

For each applicable claim, give its assumptions, evidence, and any open work.

- [ ] State the soundness claim and justify it from the rules used in the derivation.
- [ ] Name the fragment or bound within which the lift claims completeness.
- [ ] Show what the contract preserves when composed with another component.
- [ ] Check session duality. For example, each send must match a receive of the same payload type at its peer.
- [ ] Relate the target's observable behavior to that of the source term.
- [ ] For a Kripke claim, show that it holds under the specified world extensions.
- [ ] Check the published documentation against the contract.
- [ ] Record how the result was verified and what the check establishes.

## Target Mapping

Target-language code, docs, and CI changes must correspond to this lift after
the lift is written. Generated code is only one target realization.

## Context

Rationale:
Reusable scope:
Related reusable notes:
````

---

## Lifecycle

1. **Created** by design, debug, review, or investigation workflow.
2. **Updated in place** whenever the target semantic surface changes.
3. **Merged** when the lift has been compiled into source/docs/CI and correspondence has been checked.
4. Reusable lifts must be re-typechecked after calculus changes.

### Replacement Rules

- A changed lift for the same concept should update the existing lift in place.
- If both lifts are valid for different aspects, keep both `active`.

### Verification on Load

When loading a reusable lift:

1. Reconstruct the declared Koto artifact from its definitions and judgment.
2. Re-typecheck against the active Koto kernel and its ordered companion rules.
3. If typechecking fails, mark as `needs-update` and note which rules changed.
4. If typechecking succeeds, the lift is valid for continued reasoning.

---

## Index Entry Format

In `{target-root}/{target-scope}/lift/INDEX.md`:

```text
| File | Scope | Summary |
|------|-------|---------|
| {concept}.md | {target scope} | One-line description |
```

---

## When to Create or Update

Create or update a target-owned lift when:

- The [reasoning rules](reasoning.md) specify when to preserve a reusable artifact.
- Design workflow saves a semantic artifact.
- Review workflow maintains a reusable lifted term.
- Debug workflow saves a corrected term.
- Cross-target verification changes a reusable Koto term.
- Any target source change that changes semantics.

Do not create a new lift when:

- the reasoning was purely clerical and has no semantic effect;
- the lift already exists and has not changed;
- the artifact is only evidence, closed verdict rationale, or rationale that belongs in `notes/`.
