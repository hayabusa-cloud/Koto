# Skill: Lift Target Code to Koto

## Trigger

lift, abstract, formalize existing code, understand code in Koto, reverse-compile, review existing implementation

## Result

Recover a Koto term from the target, derive its judgment, and identify the implementation behavior each part describes. Record any correspondence that still needs evidence.

## Workflow

1. Read the target's syntax, type information, and relevant protocol/effect contracts.
2. Apply [abstraction](../realization/abstraction.md), [compilation inverses](../realization/compilation.md), and [target mappings](../rules/target/mapping.md).
3. Write the source term that describes the target behavior and give it a
   declared source type. When the target has a wire schema, recover its
   ordered fields `M = [(fᵢ : τᵢ)]ᵢ` and its message type `elab(M)`.
   Record the qualified operation signatures (`family::op : τ ⇝ σ`) in the
   effect row and any local session or global protocol the target implements.
4. Derive [typing](../typing.md), [reduction](../reduction.md), [session/control](../metatheory/sessions-outcomes.md), effect coverage, and correspondence obligations. A failed derivation may indicate an incomplete lift; establish the cause before reporting a target defect.
5. Run an available checker with its command and version recorded. Otherwise state the declarative verification scope.
6. Save reusable models under the [lift format](../rules/workflow/lift-format.md), and keep evidence and verdicts in target-owned notes:

```text
{target-root}/{target-scope}/lift/{concept}.md
{target-root}/{target-scope}/lift/INDEX.md
```

## Target Boundaries

- Reconstruct `directKontHandler_Ω(D_m,h)` before lifting `kont.Handle` as a source handler.
- Derive the local protocol from ordered session operations and the caller's contract; `*sess.Endpoint` is transport evidence.
- Lift `iox.Outcome` to `Ctrl_cf`; `OutcomeFailure` carries no failure payload.
- Lift host `error` through `fromError_Ω` to `Outcome[HostError]`; a different failure type requires an explicit witness.
- Lift codecs to a schema `M`, its `elab(M)`, and `LayoutWitness_Ω(M)`; do not infer a source wire type from a host representation.

## Common Lifting Patterns

### Go handler struct → Koto handler

```go
// Go
type Read struct {
	kont.Phantom[[]byte]
	FD int
}

type myHandler struct{}

func (myHandler) Dispatch(raw kont.Operation) (kont.Resumed, bool) {
	switch raw.(type) {
	case Read:
		return []byte{}, true
	default:
		panic("unhandled operation")
	}
}
```

With an exhaustive `D_m` and payload witness, this satisfies
`directKontHandler_Ω(D_m,h)` and lifts to:

```text
handle m with {
  return x → pure x,
  io::Read(fd, k) → k [],
}
```

### Go session effect composition → Koto protocol

```go
// Go
type Credentials struct{}
type AuthResult struct{}

client := sess.SendThen(Credentials{},
	sess.RecvBind(func(AuthResult) kont.Eff[struct{}] {
		return sess.CloseDone(struct{}{})
	}))
```

Lifts to:
```text
S_Login = !Credentials.?AuthResult.end
```

The local session is reconstructed from the ordered effect composition and its
caller-owned protocol contract. `*sess.Endpoint` supplies the transport; it
does not carry `S_Login` as a Go type argument.

---

## Constraints

- Derive `J_K` and cite the rules used. Keep each part of the judgment
  explicit and distinct as required by `canonicalLevel`. [Kernel judgment](../kernel.md#0--principal-kernel)
- Preserve handler boundaries, residual effects, communication order, and exact target correspondence.
- Persist only reusable lifts in a target-owned documentation root and index them.
