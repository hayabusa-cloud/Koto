import SourceContraction

/-! Every closed ground computation reaches its typed answer. -/
namespace Koto.SourceData
variable {Γ Δ Ω : Scope} {e : Term} {a t : Ty} {i : Nat}


/-- Only eliminators cost a contraction. Substituting a value can
    increase tree size, but does not increase this measure. -/
def work : Term → Nat
  | .var _ | .unit | .bool _ => 0
  | .pair l r => work l + work r
  | .inl x | .inr x => work x
  | .fst x | .snd x => work x + 1
  | .letIn x y | .unpack x y => work x + work y + 1
  | .branch c l r | .casesOf c l r => work c + max (work l) (work r) + 1

theorem Value.zero_work (v : Value e) : work e = 0 := by
  induction v <;> simp_all [SourceData.work]

theorem work_act (e : Term) (σ : Action) (n : Nat) (ok : ∀ d i, Value (σ d i)) :
    work (e.act σ n) = work e := by
  induction e generalizing n <;> simp_all [Term.act,work,Value.zero_work (ok _ _)]

theorem Value.subst (v : Value e) (d i : Nat) : Value (SourceData.subst e d i) := by
  induction d generalizing i with
  | zero => cases i with
    | zero => exact v
    | succ => exact .var
  | succ d ih => cases i with
    | zero => exact .var
    | succ j => exact (ih j).weaken

theorem Value.replace (v : Value e) (f : Term) : work (f.replace e) = work f :=
  work_act f _ 0 v.subst

theorem Step.decreases (step : Step e f) : work f < work e := by
  induction step with
  | two vx vy => rw [Term.replacePair,vx.replace,vy.weaken.replace]; simp only [work]; omega
  | one v | takeL v | takeR v => rw [v.replace]; simp only [work]; omega
  | _ => simp only [work]; omega

inductive Path : Nat → Term → Term → Prop where
  | refl : Path 0 x x
  | next : Step x y → Path n y z → Path (n+1) x z

theorem Path.bound (h : Path n e f) : n + work f ≤ work e := by
  induction h with
  | refl => simp
  | next s _ ih => have := s.decreases; omega

theorem Path.preserve (h : Path n e f) (p : Has Γ e a Δ) : Has Γ f a Δ := by
  induction h generalizing Γ a Δ with
  | refl => exact p
  | next s _ ih => exact ih (s.preserve p)

theorem Has.normal {e : Term} (h : Has Γ e a Δ) (op : Opaque Γ) : ∃ n v, Path n e v ∧ Value v := by
  rcases h.progress op with val | ⟨_,step⟩
  · exact ⟨_,_,.refl,val⟩
  · obtain ⟨_,_,steps,val⟩ := (step.preserve h).normal op
    exact ⟨_,_,.next step steps,val⟩
termination_by work e
decreasing_by exact step.decreases

/-- The same change of environment at any depth of local binding. -/
inductive Under (ρ τ : List Val) : Nat → List Val → List Val → Prop where
  | start : Under ρ τ 0 ρ τ
  | extend : Under ρ τ d xs ys → Under ρ τ (d+1) (v :: xs) (v :: ys)

variable {ρ τ xs ys : List Val} {n : Nat} {v : Term}

theorem eval_act {σ : Action}
    (read : ∀ {d xs ys}, Under ρ τ d xs ys → ∀ i, eval ys (σ d i) = xs[i]?)
    (env : Under ρ τ n xs ys) (e : Term) : eval ys (e.act σ n) = eval xs e := by
  induction e generalizing n xs ys with
  | var => exact read env _
  | unit | bool => rfl
  | pair _ _ l r => simp only [Term.act,eval,l env,r env]
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih => simp only [Term.act,eval,ih env]
  | letIn _ _ l r =>
    simp only [Term.act,eval,l env]
    exact congrArg (Option.bind _) (funext fun _ => r (.extend env))
  | unpack e _ l r =>
    simp only [Term.act,eval,l env]
    cases eval xs e with
    | none => rfl
    | some v => cases v <;> try rfl
                exact r (.extend (.extend env))
  | branch _ _ _ g l r => simp only [Term.act,eval,g env,l env,r env]
  | casesOf e _ _ g l r =>
    simp only [Term.act,eval,g env]
    cases eval xs e with
    | none => rfl
    | some v =>
      cases v <;> try rfl
      · exact l (.extend env)
      · exact r (.extend env)

theorem eval_weaken (e : Term) (x : Val) (ρ : List Val) :
    eval (x :: ρ) e.weaken = eval ρ e := by
  refine eval_act (σ := fun n i => .var (shift n i)) ?_ .start e
  intro d xs ys ext i
  induction ext generalizing i with
  | start => rfl
  | extend _ ih => cases i with
    | zero => rfl
    | succ j => exact ih j

theorem eval_replace (e : Term) (value : eval ρ v = some x) :
    eval ρ (e.replace v) = eval (x :: ρ) e := by
  refine eval_act (σ := subst v) ?_ .start e
  intro d xs ys ext i
  induction ext generalizing i with
  | start => cases i with
    | zero => exact value
    | succ => rfl
  | extend _ ih => cases i with
    | zero => rfl
    | succ j => rw [subst,eval_weaken,ih j]; rfl

theorem Step.equal (h : Step e f) (typed : Has Γ e a Δ) (env : Fits Γ ρ) :
    eval ρ f = eval ρ e := by
  induction h generalizing Γ a Δ with
  | left _ ih => cases typed with | pair l r => simp only [eval,ih l env]
  | right _ _ ih => cases typed with | pair l r => simp only [eval,ih r (l.sound env).1]
  | fst _ ih => cases typed with | fst p _ => simp only [eval,ih p env]
  | snd _ ih => cases typed with | snd p _ => simp only [eval,ih p env]
  | inl _ ih => cases typed with | inl p => simp only [eval,ih p env]
  | inr _ ih => cases typed with | inr p => simp only [eval,ih p env]
  | letIn _ ih => cases typed with | letIn l r => simp only [eval,ih l env]
  | unpack _ ih => cases typed with | unpack l r => simp only [eval,ih l env]
  | branch _ ih => cases typed with | branch p _ _ => simp only [eval,ih p env]
  | casesOf _ ih => cases typed with | casesOf p _ _ => simp only [eval,ih p env]
  | projL _ _ =>
    cases typed with
    | fst p _ =>
      cases p with
      | pair l r =>
        obtain ⟨mid,_,p,_⟩ := l.sound env
        obtain ⟨_,_,q,_⟩ := r.sound mid
        simp [eval,p,q]
  | projR _ _ =>
    cases typed with
    | snd p _ =>
      cases p with
      | pair l r =>
        obtain ⟨mid,_,p,_⟩ := l.sound env
        obtain ⟨_,_,q,_⟩ := r.sound mid
        simp [eval,p,q]
  | one _ =>
    cases typed with
    | letIn l _ =>
      obtain ⟨_,_,p,_⟩ := l.sound env
      simp [eval,p,eval_replace _ p]
  | two _ _ =>
    cases typed with
    | unpack p _ =>
      cases p with
      | pair l r =>
        obtain ⟨mid,_,p,_⟩ := l.sound env
        obtain ⟨_,_,q,_⟩ := r.sound mid
        rw [Term.replacePair,eval_replace _ p,eval_replace _ ((eval_weaken _ _ _).trans q)]
        simp [eval,p,q]
  | yes | no => rfl
  | takeL _ =>
    cases typed with
    | casesOf p _ _ =>
      cases p with
      | inl l =>
        obtain ⟨_,_,q,_⟩ := l.sound env
        simp [eval,q,eval_replace _ q]
  | takeR _ =>
    cases typed with
    | casesOf p _ _ =>
      cases p with
      | inr l =>
        obtain ⟨_,_,q,_⟩ := l.sound env
        simp [eval,q,eval_replace _ q]

theorem Path.equal (h : Path n e f) (typed : Has Γ e a Δ) (env : Fits Γ ρ) :
    eval ρ f = eval ρ e := by
  induction h generalizing Γ a Δ with
  | refl => rfl
  | next step _ ih => exact (ih (step.preserve typed) env).trans (step.equal typed env)

#koto_audit Value.zero_work
#koto_audit work_act
#koto_audit Value.subst
#koto_audit Value.replace
#koto_audit Step.decreases
#koto_audit Path.bound
#koto_audit Path.preserve
#koto_audit Has.normal
#koto_audit eval_act
#koto_audit eval_weaken
#koto_audit eval_replace
#koto_audit Step.equal
#koto_audit Path.equal

end Koto.SourceData
