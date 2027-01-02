import SourcePartition

/-! Substitution is a simulation of reads, lifted under each binder. -/
namespace Koto.SourceData
variable {Γ Δ Ω : Scope} {e : Term} {a t : Ty} {i : Nat}


/-- A simultaneous substitution acts at each binder depth. -/
abbrev Action := Nat → Nat → Term

def Term.act (σ : Action) (d : Nat) : Term → Term
  | .var i => σ d i
  | .unit => .unit
  | .bool b => .bool b
  | .pair e f => .pair (act σ d e) (act σ d f)
  | .fst e => .fst (act σ d e)
  | .snd e => .snd (act σ d e)
  | .inl e => .inl (act σ d e)
  | .inr e => .inr (act σ d e)
  | .letIn e f => .letIn (act σ d e) (act σ (d+1) f)
  | .unpack e f => .unpack (act σ d e) (act σ (d+2) f)
  | .branch e l r => .branch (act σ d e) (act σ d l) (act σ d r)
  | .casesOf e l r => .casesOf (act σ d e) (act σ (d+1) l) (act σ (d+1) r)

abbrev Coupling := Scope → Scope → Prop

inductive Lift (F : Coupling) : Nat → Scope → Scope → Prop where
  | base : F xs ys → Lift F 0 xs ys
  | up : Lift F n xs ys → Lift F (n+1) (b :: xs) (b :: ys)

def Unique (F : Coupling) := ∀ {xs ys zs}, F xs ys → F xs zs → ys = zs

variable {F : Coupling} {n : Nat}

theorem Lift.same (uniq : Unique F) (p : Lift F n Γ Δ) (q : Lift F n Γ Ω) : Δ = Ω := by
  induction p generalizing Ω with
  | base h => cases q with | base k => exact uniq h k
  | up _ ih => cases q with | up k => rw [ih k]

def Preserves (F : Coupling) (σ : Action) :=
  ∀ {d xs ys i b zs}, Lift F d xs ys → Reads xs i b zs →
    ∃ ws, Has ys (σ d i) b ws ∧ Lift F d zs ws

/-- To prove substitution at all the binders, it suffices to implement
    one variable read and to preserve agreement at branch joins. -/
theorem Has.act {σ : Action} (d : Has Γ e t Δ) (p : Lift F n Γ Ω)
    (uniq : Unique F) (ok : Preserves F σ) :
    ∃ U, Has Ω (e.act σ n) t U ∧ Lift F n Δ U := by
  induction d generalizing Ω n with
  | var h => exact ok p h
  | unit => exact ⟨_,.unit,p⟩
  | bool => exact ⟨_,.bool,p⟩
  | pair _ _ l r =>
    obtain ⟨_,a,m⟩ := l p
    obtain ⟨_,b,g⟩ := r m
    exact ⟨_,.pair a b,g⟩
  | fst _ u l =>
    obtain ⟨_,a,m⟩ := l p
    exact ⟨_,.fst a u,m⟩
  | snd _ u l =>
    obtain ⟨_,a,m⟩ := l p
    exact ⟨_,.snd a u,m⟩
  | inl _ l =>
    obtain ⟨_,a,m⟩ := l p
    exact ⟨_,.inl a,m⟩
  | inr _ l =>
    obtain ⟨_,a,m⟩ := l p
    exact ⟨_,.inr a,m⟩
  | letIn _ _ l r =>
    obtain ⟨_,a,m⟩ := l p
    obtain ⟨_,b,g⟩ := r (.up m)
    cases g with
    | up h => exact ⟨_,.letIn a b,h⟩
  | unpack _ _ l r =>
    obtain ⟨_,a,m⟩ := l p
    obtain ⟨_,b,g⟩ := r (.up (.up m))
    cases g with
    | up h =>
      cases h with
      | up t => exact ⟨_,.unpack a b,t⟩
  | branch _ _ _ c l r =>
    obtain ⟨_,a,m⟩ := c p
    obtain ⟨_,b,g⟩ := l m
    obtain ⟨_,x,h⟩ := r m
    cases Lift.same (F := F) uniq g h
    exact ⟨_,.branch a b x,g⟩
  | casesOf _ _ _ c l r =>
    obtain ⟨_,a,m⟩ := c p
    obtain ⟨_,b,g⟩ := l (.up m)
    obtain ⟨_,x,h⟩ := r (.up m)
    cases g with
    | up w =>
      cases h with
      | up j =>
        cases Lift.same (F := F) uniq w j
        exact ⟨_,.casesOf a b x,w⟩

def shift : Nat → Nat → Nat
  | 0, i => i+1
  | _+1, 0 => 0
  | n+1, i+1 => shift n i + 1

def more (b : Option Ty) : Coupling := fun xs ys => ys = b :: xs

theorem Reads.shifted (p : Lift (more b) n Γ Ω) (h : Reads Γ i t Δ) :
    ∃ U, Reads Ω (shift n i) t U ∧ Lift (more b) n Δ U := by
  induction p generalizing i Δ with
  | base eq =>
    unfold more at eq
    subst_vars
    exact ⟨_,.there h,.base rfl⟩
  | up _ ih =>
    cases h with
    | here => exact ⟨_,.here,.up (by assumption)⟩
    | there r =>
      obtain ⟨_,q,k⟩ := ih r
      exact ⟨_,.there q,.up k⟩

def Term.weaken (e : Term) := e.act (fun d i => .var (shift d i)) 0

theorem Has.weaken (h : Has Γ e a Δ) (b : Option Ty) :
    Has (b :: Γ) e.weaken a (b :: Δ) := by
  have step : Preserves (more b) (fun d i => .var (shift d i)) := by
    intro _ _ _ _ _ _ p r
    obtain ⟨_,q,k⟩ := r.shifted p
    exact ⟨_,.var q,k⟩
  obtain ⟨_,t,u⟩ := h.act (.base (show more b Γ (b::Γ) from rfl))
    (fun l r => Eq.trans l (Eq.symm r)) step
  cases u with
  | base eq =>
    unfold more at eq
    exact eq ▸ t

def subst (v : Term) : Action
  | 0, 0 => v
  | 0, i+1 => .var i
  | _+1, 0 => .var 0
  | n+1, i+1 => (subst v n i).weaken

def Term.replace (e v : Term) := e.act (subst v) 0

inductive Value : Term → Prop where
  | var : Value (.var j)
  | unit : Value .unit
  | bool : Value (.bool b)
  | pair : Value x → Value y → Value (.pair x y)
  | inl : Value x → Value (.inl x)
  | inr : Value y → Value (.inr y)

theorem Reads.free (d : Reads Γ i a Δ) (u : a.free) : Δ = Γ := by
  induction d with
  | here => simp [leave,u]
  | there _ ih => rw [ih u]

theorem Value.free (v : Value e) (h : Has Γ e a Δ) (u : a.free) : Δ = Γ := by
  induction v generalizing Γ a Δ with
  | var => cases h with | var use => exact use.free u
  | unit | bool => cases h; rfl
  | pair _ _ l r =>
    cases h with
    | pair x y =>
      obtain ⟨m,n⟩ := (Bool.and_eq_true ..).mp u
      exact (r y n).trans (l x m)
  | inl _ ih => cases h with | inl p => exact ih p ((Bool.and_eq_true ..).mp u).1
  | inr _ ih => cases h with | inr p => exact ih p ((Bool.and_eq_true ..).mp u).2

theorem Value.act (h : Value e) (ok : ∀ d i, Value (σ d i)) :
    Value (e.act σ n) := by
  induction h with
  | var => exact ok _ _
  | unit => exact .unit
  | bool => exact .bool
  | pair _ _ l r => exact .pair l r
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih

theorem Value.weaken (h : Value e) : Value e.weaken := h.act (fun _ _ => .var)

/-- Before the read the argument's footprint is reserved. A second
    use of an unrestricted value must restore exactly the same split. -/
inductive Pending (a : Ty) (reserve : Scope) : Coupling where
  | live : Split ys reserve xs → Pending a reserve (some a :: xs) ys
  | used : Pending a reserve (none :: xs) xs

variable {U : Scope} {v : Term}

theorem Pending.unique : Unique (Pending a U) := by
  intro xs ys zs l r
  cases l with
  | live p => cases r with | live q => exact p.whole q
  | used => cases r; rfl

theorem substitute_read (core : Has U v a (Split.copyable Γ))
    (copy : a.free → U = Split.copyable Γ) : Preserves (Pending a U) (subst v) := by
  intro d xs ys j b zs lift read
  induction lift generalizing j b zs with
  | base p =>
    cases p with
    | live split =>
      cases read with
      | here =>
        obtain ⟨_,result,rest⟩ := core.frame split
        cases rest.flip.neutral (Split.canonical Γ)
        refine ⟨_,result,.base ?_⟩
        by_cases yes : a.free
        · simp only [leave,yes,ite_true]
          exact .live (by rw [copy yes]; exact rest)
        · simp only [leave,yes,Bool.false_eq_true,ite_false]
          exact .used
      | there r =>
        obtain ⟨_,result,rest⟩ := r.frame split.flip
        exact ⟨_,.var result,.base (.live rest.flip)⟩
    | used =>
      cases read with
      | there r => exact ⟨_,.var r,.base .used⟩
  | up inner ih =>
    cases read with
    | here => exact ⟨_,.var .here,.up inner⟩
    | there r =>
      obtain ⟨_,result,p⟩ := ih r
      exact ⟨_,result.weaken _,.up p⟩

theorem substitute (val : Value v) (arg : Has Γ v a Δ)
    (body : Has (some a :: Δ) e t (leave a :: Ω)) : Has Γ (e.replace v) t Ω := by
  obtain ⟨U,core,reserve⟩ := arg.hide (Split.canonical Δ).flip
  have copy (u : a.free) : U = Split.copyable Δ := by
    have same := val.free arg u
    subst Γ
    exact reserve.component (Split.canonical Δ).flip
  have start : Lift (Pending a U) 0 (some a :: Δ) Γ := .base (.live reserve)
  obtain ⟨out,ok,endState⟩ := body.act start Pending.unique (substitute_read core copy)
  have eq : out = Ω := by
    cases endState with
    | base p =>
      unfold leave at p
      split at p
      · rename_i yes
        cases p with
        | live h =>
          rw [copy yes] at h
          exact h.flip.neutral (Split.canonical Δ)
      · cases p; rfl
  exact eq ▸ ok

/-- Remove the inner binder first. Its argument is lifted past the
    still-bound first component before the second substitution. -/
def Term.replacePair (e x y : Term) := (e.replace y.weaken).replace x

theorem substitute_pair (vx : Value x) (vy : Value y)
    (left : Has Γ x a Δ) (right : Has Δ y b L)
    (body : Has (some b :: some a :: L) e t (leave b :: leave a :: Ω)) :
    Has Γ (e.replacePair x y) t Ω := by
  exact substitute vx left (substitute vy.weaken (right.weaken _) body)

#koto_audit Lift.same
#koto_audit Has.act
#koto_audit Reads.shifted
#koto_audit Has.weaken
#koto_audit Reads.free
#koto_audit Value.free
#koto_audit Value.act
#koto_audit Value.weaken
#koto_audit Pending.unique
#koto_audit substitute_read
#koto_audit substitute
#koto_audit substitute_pair

end Koto.SourceData
