# Values, Staging, and Delimited Control

These worked derivations use closed terms over `Unit` and `Bool`. Each
starts with an empty effect row, owns no resources, and leaves the session
and the other components of the judgment unchanged. You can follow each
step in the [typing](../typing.md), [reduction](../reduction.md), and
[runner](../realization/runner.md) rules.

## Return Requires a Value

Let `f = λu:Unit.u`. By `T-MAP`, `map (pure ()) f : Eff[Unit]`.

```text
map (pure ()) f
  ↦ let x=f () in pure x       M-MAP
  ↦ let x=() in pure x         β
  ↦ pure ()                   β-LET
```

Both `pure` and `ExprPure` take a value. The `let` evaluates `f ()` first
and passes the resulting `()` to `pure`.

## Staging and Machine Control

`R-PURE` supplies the finite premise required by `R-MAP`:

```text
reify(map (pure ()) f) ↦ ExprMap(ExprPure(()),MapFrame(f))

⟨ExprMap(ExprPure(()),MapFrame(f)),[]⟩
  ⇒ ⟨ExprPure(()),[MapFrame(f)]⟩
  ⇒ ⟨reify(let x=f () in pure x),[]⟩
  ⇒* ⟨ExprPure(()),[]⟩
  ⇓ Value(())
```

After the machine applies `MapFrame(f)`, it still has to evaluate
`reify(let x=f () in pure x)`. The machine admits this expression as
`Control_E`. Rule `TM-ADMIN` lets it take the source steps needed to reach
`ExprPure(())`. These steps use no runner allocation.

## Fixed Answer Type

Set the answer type to `R = Bool`. The `shift` below has type
`Cont[Bool,Unit]`. It gives its body a continuation `k : Unit⊸[ε]Eff[Bool]`.
Calling `k ()` resumes the rest of the bind, which returns `true`.
`T-CONT-BIND` gives the bind type `Cont[Bool,Bool]`, and `T-RESET` gives
the whole expression type `Eff[Bool]`. The capture in `D-SHIFT`
transfers the frames into the one-shot claim `κ[C]`.

```text
reset (bind (shift (λk.k ())) (λu:Unit.pure true))
  ↦ κ[reset (bind □ (λu:Unit.pure true))] ()
  ↦* pure true
```

If the shift body returns `pure false` immediately, the bind that would
return `true` never runs. `handlerExit` permits this exit because the
discarded continuation leaves resources and sessions unchanged. If the
body calls `k`, the first call consumes its affine binding.

### A question with no possible reply

`Throw[Unit] : Unit ⇝ ⊥` never supplies a return value. Compare the two
contexts at a shallow handler catching this operation at session `end`.

```text
C₁ = then □ (pure ())       C₁[pure a] : Eff[Unit]     ψ₁ = id_Σ
C₂ = then □ close           C₂[pure a] : Eff[Unit]     ψ₂ removes r at end
```

Check each body under a fresh `a : ⊥`. A clause may discard `κ[C₁]`.
Discarding `κ[C₂]` would abandon the role's close. Trying every possible
reply gives the same evidence in both cases. The open-frame checker
distinguishes them before extracting the endpoint. [Checked separation](../Proof/OpenHandler.lean)

## Staging Is Not a Termination Theorem

```text
loop ≜ (fix (λself.λu:Unit.self ())) () : Eff[Unit]
loop ↦ loop                                               (β-FIX)
```

`T-REIFY` gives `reify loop` a type. Each unfolding returns to the same
application, so the loop supplies no finite staging derivation `⇓_stage`.
To place a computation in `ReifyDomain_K`, exhibit such a derivation. A
claim that the runner reaches an answer or makes progress also needs its
own evidence. These examples are hand derivations. The
[correspondence guide](../correspondence.md) identifies the fragments checked in Lean.
