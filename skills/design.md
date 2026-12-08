# Skill: Koto Design

## Trigger

design protocol, design effect, design handler, design message, formalize, specify

## Result

Give a well-typed term or protocol for the requirement. State the laws it must obey and how to check that the selected target preserves them.

## Workflow

1. Write the source term and give its type. When a wire format is required, declare
   the fields in order, `M = [(fᵢ : τᵢ)]ᵢ`, and use `elab(M)` for the
   message type. Otherwise use the declared source type. Give every operation
   in the effect row its qualified signature (`family::op : τ ⇝ σ`). Include
   the local session or global protocol type the requirement calls for.
2. Derive the judgment using [typing](../typing.md), [sessions](../metatheory/sessions-outcomes.md), and [properties](../metatheory/properties.md). Check operation declarations, handler coverage, duality, branch compatibility, projection, payload/control separation, and policy.
3. Reduce under the stated laws. Reassociation requires `assocAdmissible(m,f,g,χ,Φ)`.
4. For each required target, derive [compilation](../realization/compilation.md) and [mapping](../rules/target/mapping.md) obligations. Run an available checker or generator and record its command, version, and result; otherwise report declarative obligations.
5. Save reusable target models using the [lift format](../rules/workflow/lift-format.md), with decisions and evidence kept separately:

```text
{target-root}/{target-scope}/lift/{concept}.md
{target-root}/{target-scope}/lift/INDEX.md
```

## Constraints

- Formalize and typecheck before target mapping; repair failed obligations.
- Preserve `ok`, `wouldBlock`, `errMore`, and `fail(e)`.
- Claim generation or compilation only for concrete validated artifacts.
- Persist target models only when a target-owned documentation root exists and the result has future value.
