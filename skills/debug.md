# Skill: Koto Debug

## Trigger

debug issue, investigate bug, fix protocol, fix handler, fix effect, fix session

## Result

Give the term that describes the observed behavior, the term required by the contract, and the rule that distinguishes them. Check the corrected target against the intended term.

## Workflow

1. Express what the target actually does as a Koto term. Write a second term for the expected behavior.

2. Compare types, operation/handler rows, session transitions, and `Obs[P,E]`/`Ctrl[E]`/`Π`. Identify the violated rule or unresolved correspondence.
3. Correct the term under [typing](../typing.md), effect coverage, session duality, and explicit endpoint policy.
4. Update the target's reusable model and map the corrected term back to the implementation.

5. Run the smallest relevant target checks. Go example:

```bash
go test ./... -run {relevant_test}
```

6. Save the corrected model and update its index under the [lift format](../rules/workflow/lift-format.md):

```
{target-root}/{target-scope}/lift/{concept}.md
{target-root}/{target-scope}/lift/INDEX.md
```

## Constraints

- State actual and expected terms before mapping the fix.
- Persist a lift only when the target supplies a documentation root and the result has future value; update the existing concept in place.
- Match validation to the target and record unresolved obligations.
