import Proof.SourceFrame

/-! Direct reduction on annotated source bodies. The interface only
    supplies annotations for newly inserted values. The rules do not
    consult the type checker or the kernel inspector. -/
namespace Koto.SourceEntry
open Kernel
variable {V : Type} {I : Interface V} {D : Definitions V} {X : Port V}

inductive Contract (I : Interface V) (D : Definitions V) : Body V → Body V → Prop where
  | letIn : a.read = some v → Contract I D (.letIn a A q) (q.sub (single v))
  | branch : a.read = some v → Contract I D (.branch b a p q) (if b v then p else q)
  | pureBind : a.read = some v → Contract I D (.bind (.pure a A) q) (q.sub (single v))
  | pureMap : a.read = some v →
      Contract I D (.map (.pure a A) f B) (.pure (.map f (.lit v)) B)
  | pureThen : a.read = some v → Contract I D (.thenDo (.pure a A) q) q
  | call : a.read = some v → Contract I D (.call i a) ((D.method i).sub (single v))
  | eval : xs.close e = some z → RecursiveFunctions.Step z y →
      Contract I D (.eval e xs τ) (.eval y .nil τ)
  | result : xs.close e = some z → RecursiveFunctions.Value z →
      Contract I D (.eval e xs τ) (.pure (.lit (D.pureValue z)) (I.eval τ))
  | finish : a.read = some v → Contract I D (.handle h (.pure a A))
      (((D.boundary h).ret (I.region h).outside.result).sub (single v))
  | capture : Seen I D p (.question o v) ks → lookup I D h o = some (m,c) →
      Contract I D (.handle h p)
        (fill (I.answer o) (reinstall m h ks) (c.sub (single v)))
  | bind : Contract I D p p' → Contract I D (.bind p q) (.bind p' q)
  | map : Contract I D p p' → Contract I D (.map p f A) (.map p' f A)
  | thenDo : Contract I D p p' → Contract I D (.thenDo p q) (.thenDo p' q)
  | handle : Contract I D p p' → Contract I D (.handle h p) (.handle h p')

theorem capture_ok (wf : WellFormed I D)
    (typed : AtPort I [] s p (I.region h).inside)
    (seen : Seen I D p (.question o v) ks) (hit : lookup I D h o = some (m,c)) :
    AtPort I [] s (fill (I.answer o) (reinstall m h ks) (c.sub (single v)))
      (I.region h).outside := by
  obtain ⟨_,body,inc⟩ := typed
  obtain ⟨_,allowed,openHole⟩ := seen.cut wf body
  cases allowed with
  | question arg mem =>
    have row := inc _ _ mem
    have arm := (wf.boundary h).arm row hit
    have hole : Open I ks (I.answer o) s (I.region h).inside :=
      fun Γ x a => (openHole Γ x a).widen inc
    apply (arm.sub (assign_single arg)).plug (hole.reinstall m)
    cases m with
    | deep => exact .refl _
    | shallow =>
      have lookupEq : ((D.boundary h).lower.lookup o) = some (.shallow,c.lower) := by
        rw [Boundary.arm_lower _ (I.region h).outside.result]
        exact congrArg (Option.map (fun a => (a.1,a.2.lower))) hit
      exact ((wf.boundary h).lower.cuts o s _ _ row lookupEq).1 rfl

/-- The summary may shrink after choosing an arm. The result sort and
    final state remain exact, with the original effects as an upper bound. -/
theorem Contract.preserves (wf : WellFormed I D) (r : Contract I D p q)
    (d : Derive I [] s p X) : AtPort I [] s q X := by
  induction r generalizing X s with
  | letIn read =>
    cases d with | letIn a b => exact (b.beta (a.read read)).atPort
  | branch read =>
    cases d with
    | branch _ a b =>
      split
      · exact a.atPort.widen (fun _ _ => Or.inl)
      · exact b.atPort.widen (fun _ _ => Or.inr)
  | pureBind read =>
    cases d with
    | bind a b =>
      cases a with
      | pure v => exact (b.beta (v.read read)).atPort.widen (fun _ _ => Or.inr)
  | pureMap read =>
    cases d with
    | map a f =>
      cases a with
      | pure v => exact (Derive.pure (.map (.lit (v.read read)) f)).atPort
  | pureThen =>
    cases d with
    | thenDo a b => cases a; exact b.atPort.widen (fun _ _ => Or.inr)
  | call read =>
    cases d with
    | call a => exact (wf.method _).sub (assign_single (a.read read))
  | eval read step =>
    cases d with
    | eval ty xs =>
      obtain ⟨_,close,closed⟩ := xs.closed ty
      cases Option.some.inj (close.symm.trans read)
      exact (Derive.eval (RecursiveFunctions.preservation step closed) .nil).atPort
  | result read value =>
    cases d with
    | eval ty xs =>
      obtain ⟨_,close,closed⟩ := xs.closed ty
      cases Option.some.inj (close.symm.trans read)
      exact (Derive.pure (.lit (wf.pureValue _ _ value closed))).atPort
  | @finish _ i _ _ read =>
    cases d with
    | handle a _ same last =>
      cases a with
      | pure v =>
        have ret := (wf.boundary i).ret
        rw [← same,← last] at ret
        exact ret.sub (assign_single (v.read read))
  | capture seen hit =>
    cases d with
    | handle p row same last =>
      have a := p.atPort.widen row
      rw [same,last] at a
      exact capture_ok wf a seen hit
  | bind _ ih =>
    cases d with | bind a b => exact (ih a).thenBind b.atPort
  | map _ ih =>
    cases d with
    | map a f =>
      obtain ⟨d,h,row⟩ := ih a
      exact ⟨d,.map h f,row⟩
  | thenDo _ ih =>
    cases d with
    | thenDo a b =>
      obtain ⟨d,h,row⟩ := ih a
      have tail := Derive.thenDo h b
      exact ⟨_,tail,fun _ _ => Or.imp (row _ _) id⟩
  | handle _ ih =>
    cases d with
    | handle a row same last =>
      have d := (ih a).widen row
      rw [same,last] at d
      exact d.handle.atPort

inductive Next (I : Interface V) (D : Definitions V) : Body V → Prop where
  | done : a.read = some v → Next I D (.pure a A)
  | step : Contract I D p q → Next I D p
  | signal : Seen I D p e ks → Next I D p

theorem progress (D : Definitions V) (typed : Derive I [] s p X) : Next I D p := by
  generalize eq : ([] : Context V) = Γ at typed
  induction typed with
  | pure h => subst_vars; exact .done h.closed.choose_spec.1
  | letIn h => subst_vars; exact .step (.letIn h.closed.choose_spec.1)
  | branch h => subst_vars; exact .step (.branch h.closed.choose_spec.1)
  | perform h => subst_vars; exact .signal (.perform h.closed.choose_spec.1)
  | action => exact .signal .action
  | call h => subst_vars; exact .step (.call h.closed.choose_spec.1)
  | eval h args =>
    subst_vars
    obtain ⟨_,read,ty⟩ := args.closed h
    obtain value | ⟨_,step⟩ := RecursiveFunctions.progress ty
    · exact .step (.result read value)
    · exact .step (.eval read step)
  | bind _ _ ih _ =>
    cases ih eq with
    | done r => exact .step (.pureBind r)
    | step r => exact .step (.bind r)
    | signal r => exact .signal (.bind r)
  | thenDo _ _ ih _ =>
    cases ih eq with
    | done r => exact .step (.pureThen r)
    | step r => exact .step (.thenDo r)
    | signal r => exact .signal (.thenDo r)
  | map _ _ ih =>
    cases ih eq with
    | done r => exact .step (.pureMap r)
    | step r => exact .step (.map r)
    | signal r => exact .signal (.map r)
  | @handle _ _ _ _ h _ _ _ _ ih =>
    cases ih eq with
    | done r => exact .step (.finish r)
    | step r => exact .step (.handle r)
    | @signal _ e _ seen =>
      cases e with
      | io => exact .signal (.handle seen trivial)
      | question o _ =>
        cases hit : lookup I D h o with
        | none => exact .signal (.handle seen hit)
        | some pair => cases pair; exact .step (.capture seen hit)

end Koto.SourceEntry
