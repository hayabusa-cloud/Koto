import SourcePartition

/-! Principal instances for unannotated data and branch terms. -/
namespace Koto.SourceData
open OwnershipPlan (Assignment)
variable {Γ Δ Ω : Scope} {e : Term} {a t : Ty} {i : Nat}


/-- One choice of the absent summand at each injection. No expected
    judgment, resource split, type for a binder or branch answer is
    required. -/
def Slots : Term → Type
  | .var _ | .unit | .bool _ => Unit
  | .inl e | .inr e => Ty × Slots e
  | .fst e | .snd e => Slots e
  | .pair e f | .letIn e f | .unpack e f => Slots e × Slots f
  | .branch e l r | .casesOf e l r => Slots e × Slots l × Slots r

abbrev Answer := Option (Ty × Scope)

def fetch : Nat → Scope → Answer
  | 0, some a :: Γ => some (a,leave a :: Γ)
  | i+1, b :: Γ => do
    let (a,Δ) ← fetch i Γ
    return (a,b :: Δ)
  | _, _ => none

def finish (a : Ty) (ans : Answer) : Answer := do
  let (c,b :: Δ) ← ans | none
  if b = leave a then some (c,Δ) else none

def agree (l r : Answer) : Answer := if l = r then l else none

def infer (Γ : Scope) : (e : Term) → Slots e → Answer
  | .var i, _ => fetch i Γ
  | .unit, _ => some (.unit,Γ)
  | .bool _, _ => some (.bool,Γ)
  | .pair e f, (s,t) => do
    let (a,Δ) ← infer Γ e s
    let (b,Ω) ← infer Δ f t
    return (.prod a b,Ω)
  | .fst e, s => do
    let (.prod a b,Δ) ← infer Γ e s | none
    if b.free then some (a,Δ) else none
  | .snd e, s => do
    let (.prod a b,Δ) ← infer Γ e s | none
    if a.free then some (b,Δ) else none
  | .inl e, (b,s) => do
    let (a,Δ) ← infer Γ e s
    return (.sum a b,Δ)
  | .inr e, (a,s) => do
    let (b,Δ) ← infer Γ e s
    return (.sum a b,Δ)
  | .letIn e f, (s,t) => do
    let (a,Δ) ← infer Γ e s
    finish a (infer (some a :: Δ) f t)
  | .unpack e f, (s,t) => do
    let (.prod a b,Δ) ← infer Γ e s | none
    finish a (finish b (infer (some b :: some a :: Δ) f t))
  | .branch e l r, (s,t,u) => do
    let (.bool,Δ) ← infer Γ e s | none
    agree (infer Δ l t) (infer Δ r u)
  | .casesOf e l r, (s,t,u) => do
    let (.sum a b,Δ) ← infer Γ e s | none
    agree (finish a (infer (some a :: Δ) l t)) (finish b (infer (some b :: Δ) r u))

theorem fetch_iff : fetch i Γ = some (a,Δ) ↔ Reads Γ i a Δ := by
  constructor
  · induction i generalizing Γ Δ with
    | zero =>
      cases Γ with
      | nil => simp [fetch]
      | cons t Γ =>
        cases t <;> simp [fetch]
        rintro rfl rfl
        exact .here
    | succ i ih =>
      cases Γ with
      | nil => simp [fetch]
      | cons _ Γ =>
        rw [fetch]
        intro ok
        obtain ⟨⟨t,Ω⟩,h,eq⟩ := Option.bind_eq_some_iff.mp ok
        cases eq
        exact .there (ih h)
  · intro h
    induction h with
    | here => rfl
    | there _ ih => simp [fetch,ih]

theorem finish_iff : finish a ans = some (c,Δ) ↔ ans = some (c,leave a :: Δ) := by
  cases ans with
  | none => simp [finish]
  | some p =>
    obtain ⟨b,Γ⟩ := p
    cases Γ with
    | nil => simp [finish]
    | cons y Γ => by_cases h : y = leave a <;> simp [finish,h]

theorem agree_iff : agree l r = some (c,Δ) ↔ l = some (c,Δ) ∧ r = some (c,Δ) := by
  unfold agree
  split
  · subst_vars; simp
  · rename_i h
    exact ⟨by simp,fun eq => (h (eq.1.trans eq.2.symm)).elim⟩

theorem complete (d : Has Γ e a Δ) : ∃ s, infer Γ e s = some (a,Δ) := by
  induction d with
  | var r => exact ⟨(),fetch_iff.mpr r⟩
  | unit | bool => exact ⟨(),rfl⟩
  | pair _ _ l r =>
    obtain ⟨s,h⟩ := l
    obtain ⟨t,p⟩ := r
    exact ⟨(s,t),by simp [infer,h,p]⟩
  | fst _ u ih | snd _ u ih =>
    obtain ⟨s,h⟩ := ih
    exact ⟨s,by simp [infer,h,u]⟩
  | @inl _ _ _ _ b _ ih =>
    obtain ⟨s,h⟩ := ih
    exact ⟨(b,s),by simp [infer,h]⟩
  | @inr _ _ _ _ a _ ih =>
    obtain ⟨s,h⟩ := ih
    exact ⟨(a,s),by simp [infer,h]⟩
  | letIn _ _ l r | unpack _ _ l r =>
    obtain ⟨s,h⟩ := l
    obtain ⟨t,p⟩ := r
    exact ⟨(s,t),by simp [infer,h,p,finish_iff]⟩
  | branch _ _ _ g l r | casesOf _ _ _ g l r =>
    obtain ⟨s,h⟩ := g
    obtain ⟨t,p⟩ := l
    obtain ⟨u,q⟩ := r
    exact ⟨(s,t,u),by simp [infer,h,p,q,finish_iff,agree_iff]⟩

theorem sound {s : Slots e} (h : infer Γ e s = some (a,Δ)) : Has Γ e a Δ := by
  induction e generalizing Γ Δ a with
  | var => exact .var (fetch_iff.mp h)
  | unit => cases h; exact .unit
  | bool => cases h; exact .bool
  | pair e f l r =>
    obtain ⟨s,t⟩ := s
    rw [infer] at h
    obtain ⟨⟨x,Ω⟩,p,q⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨y,Φ⟩,u,v⟩ := Option.bind_eq_some_iff.mp q
    cases v
    exact .pair (l p) (r u)
  | fst e ih =>
    rw [infer] at h
    obtain ⟨⟨x,Ω⟩,p,q⟩ := Option.bind_eq_some_iff.mp h
    cases x <;> try cases q
    simp only at q
    split at q
    · cases q; exact .fst (ih p) (by assumption)
    · contradiction
  | snd e ih =>
    rw [infer] at h
    obtain ⟨⟨x,Ω⟩,p,q⟩ := Option.bind_eq_some_iff.mp h
    cases x <;> try cases q
    simp only at q
    split at q
    · cases q; exact .snd (ih p) (by assumption)
    · contradiction
  | inl e ih =>
    obtain ⟨b,s⟩ := s
    rw [infer] at h
    obtain ⟨⟨_,_⟩,p,q⟩ := Option.bind_eq_some_iff.mp h
    cases q
    exact .inl (ih p)
  | inr e ih =>
    obtain ⟨b,s⟩ := s
    rw [infer] at h
    obtain ⟨⟨_,_⟩,p,q⟩ := Option.bind_eq_some_iff.mp h
    cases q
    exact .inr (ih p)
  | letIn e f l r =>
    obtain ⟨s,t⟩ := s
    rw [infer] at h
    obtain ⟨⟨_,_⟩,p,q⟩ := Option.bind_eq_some_iff.mp h
    exact .letIn (l p) (r (finish_iff.mp q))
  | unpack e f l r =>
    obtain ⟨s,t⟩ := s
    rw [infer] at h
    obtain ⟨⟨x,Ω⟩,p,q⟩ := Option.bind_eq_some_iff.mp h
    cases x <;> try cases q
    exact .unpack (l p) (r (finish_iff.mp (finish_iff.mp q)))
  | branch e l r g i j =>
    obtain ⟨s,t,u⟩ := s
    rw [infer] at h
    obtain ⟨⟨x,Ω⟩,p,q⟩ := Option.bind_eq_some_iff.mp h
    cases x <;> try cases q
    obtain ⟨a,b⟩ := agree_iff.mp q
    exact .branch (g p) (i a) (j b)
  | casesOf e l r g i j =>
    obtain ⟨s,t,u⟩ := s
    rw [infer] at h
    obtain ⟨⟨x,Ω⟩,p,q⟩ := Option.bind_eq_some_iff.mp h
    cases x <;> try cases q
    obtain ⟨a,b⟩ := agree_iff.mp q
    exact .casesOf (g p) (i (finish_iff.mp a)) (j (finish_iff.mp b))

theorem principal :
    (∃ s, infer Γ e s = some (a,Δ)) ↔ Has Γ e a Δ :=
  ⟨fun ⟨_,ok⟩ => sound ok,complete⟩

namespace Test
open SourceType.Calls (schema)
def fd := Ty.token .fd

/-- One arm wraps the second descriptor in a pair. The other passes it
    directly. The case arms remove the different wrappers. -/
def route := Term.casesOf
  (.branch (.var 3) (.inl (.pair (.var 2) .unit)) (.inr (.var 2)))
  (.unpack (.var 0) (.var 1)) (.var 0)

def choices : Slots route :=
  (((),(fd,(),()),(.prod fd .unit,())),((),()),())

def caller : Scope := [some (.token .buffer),some fd,none,some .bool]

theorem admitted :
    infer (inputs schema 1) route choices = some (fd,caller) ∧
    pick schema 1 route = some ⟨.fd,0⟩ := ⟨rfl,rfl⟩

theorem unchanged (σ : Assignment) (b : Bool) :
    eval (args σ schema [b]) route = some (.token ⟨.fd,σ .fd 0⟩) := by
  have d := sound admitted.1
  rw [interchange (n := 1) (k := .fd) d d σ [b] rfl,admitted.2]
  rfl

theorem alternatives (t : Ty) :
    infer [] (.inl .unit) (t,()) = some (.sum .unit t,[]) := rfl

/-- Checking the taken arm alone would accept this program. None of
    the slot assignments can reconcile the two different callers. -/
theorem incompatible :
    ¬ ∃ a Δ, Has (inputs schema 1) (.branch (.bool true) (.var 1) (.var 2)) a Δ := by
  rintro ⟨_,_,h⟩
  obtain ⟨⟨_,_,_⟩,p⟩ := complete h
  contradiction

theorem no_loss :
    infer (inputs schema 1) (.letIn (.var 1) .unit) ((),()) = none ∧
    infer (inputs schema 1) (.fst (.pair (.var 1) (.var 2))) ((),()) = none ∧
    infer (inputs schema 1) (.pair (.var 2) (.var 2)) ((),()) = none :=
  ⟨rfl,rfl,rfl⟩

def swap := Term.branch (.var 3) (.pair (.var 1) (.var 2)) (.pair (.var 2) (.var 1))

theorem pair_changes :
    Has (inputs schema 1) swap (.prod fd fd) [some (.token .buffer),none,none,some .bool] ∧
    eval (args names schema [false]) swap ≠ eval (args names schema [true]) swap :=
  ⟨sound (s := ((),((),()),((),()))) rfl,by decide⟩

end Test

#koto_audit fetch_iff
#koto_audit finish_iff
#koto_audit agree_iff
#koto_audit complete
#koto_audit sound
#koto_audit principal
#koto_audit Test.admitted
#koto_audit Test.unchanged
#koto_audit Test.alternatives
#koto_audit Test.incompatible
#koto_audit Test.no_loss
#koto_audit Test.pair_changes

end Koto.SourceData
