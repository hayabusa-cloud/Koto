import SkiffContext

/-! Derive the order from client safety, for arbitrary sets of decisions. -/
namespace Koto.Skiff
variable {E X K : Type}

abbrev Policy (E : Type) := Mark E → Prop
def Meet (u v : Mark E) : Mark E := fun i => u i ∧ v i

structure Regular (P : Policy E) : Prop where
  empty : P (fun _ => False)
  full : P (fun _ => True)
  meet : ∀ {u v}, P u → P v → P (Meet u v)
  join : ∀ {u v}, P u → P v → P (SumOf u v)

def Local (P : Policy E) := ∀ u, ¬P u →
  ∃ l : List E, ∀ v, (∀ i ∈ l, u i ↔ v i) → ¬P v

def must (P : Policy E) : Order E where
  dep x y := ∀ u, P u → u x → u y
  self _ _ _ h := h
  via a b u h t := b u h (a u h t)

theorem impliesCut {P : Policy E} {u} (a : P u) : Cut (must P) u :=
  fun _ _ h t => t u a h

theorem approximate {P : Policy E} (g : Regular P) {u} (c : Cut (must P) u)
    (l : List E) : ∃ v, P v ∧ ∀ i ∈ l, u i ↔ v i := by
  classical
  have one (i) (h : u i) (k : List E) :
      ∃ v, P v ∧ v i ∧ ∀ j ∈ k, v j → u j := by
    induction k with
    | nil => exact ⟨_,g.full,trivial,by simp⟩
    | cons j k ih =>
      obtain ⟨v,t,a,m⟩ := ih
      by_cases b : u j
      · exact ⟨v,t,a,fun z e f => (List.mem_cons.mp e).elim
          (fun r => r.symm ▸ b) (fun d => m z d f)⟩
      have n : ¬must P i j := fun d => b (c h d)
      obtain ⟨w,f⟩ := Classical.not_forall.mp n
      obtain ⟨pw,f⟩ := Classical.not_imp.mp f
      obtain ⟨wi,wj⟩ := Classical.not_imp.mp f
      refine ⟨_,g.meet t pw,⟨a,wi⟩,?_⟩
      intro z e q
      rcases List.mem_cons.mp e with rfl|e
      · exact False.elim (wj q.2)
      exact m _ e q.1
  have many (k : List E) : ∃ v, P v ∧ (∀ i ∈ k, u i → v i) ∧ ∀ i ∈ l, v i → u i := by
    induction k with
    | nil => exact ⟨_,g.empty,by simp,fun _ _ => False.elim⟩
    | cons i k ih =>
      obtain ⟨v,t,a,m⟩ := ih
      by_cases b : u i
      · obtain ⟨w,f,d,e⟩ := one i b l
        refine ⟨_,g.join t f,?_,fun y s h => h.elim (m _ s) (e _ s)⟩
        intro z h q
        rcases List.mem_cons.mp h with rfl|h
        · exact .inr d
        exact .inl (a _ h q)
      refine ⟨_,t,?_,m⟩
      intro z h q
      rcases List.mem_cons.mp h with rfl|h
      · exact False.elim (b q)
      exact a _ h q
  obtain ⟨v,t,a,m⟩ := many l
  exact ⟨_,t,fun i h => ⟨a i h,m i h⟩⟩

theorem regular (R : Order E) : Regular (Cut R) :=
  ⟨fun _ _ => False.elim,fun _ _ _ _ => trivial,
    fun a b _ _ h t => ⟨a h.1 t,b h.2 t⟩,
    fun a b _ _ h t => h.imp (fun i => a i t) (fun i => b i t)⟩

theorem localCut (R : Order E) : Local (Cut R) := by
  intro u n
  obtain ⟨x,n⟩ := Classical.not_forall.mp n
  obtain ⟨y,n⟩ := Classical.not_forall.mp n
  obtain ⟨h,n⟩ := Classical.not_imp.mp n
  obtain ⟨r,f⟩ := Classical.not_imp.mp n
  exact ⟨[x,y],fun _ e t => f ((e y (by simp)).mpr (t ((e x (by simp)).mp h) r))⟩

theorem characterize (P : Policy E) : P = Cut (must P) ↔ Regular P ∧ Local P := by
  constructor
  · intro e
    rw [e]
    exact ⟨regular _,localCut _⟩
  rintro ⟨g,f⟩
  funext u
  apply propext
  refine ⟨impliesCut,fun c => Classical.byContradiction fun n => ?_⟩
  obtain ⟨l,t⟩ := f u n
  obtain ⟨v,a,h⟩ := approximate g c l
  exact t v h a

theorem recover (R : Order E) : must (Cut R) = R :=
  Order.ext fun i _ => ⟨fun t => t _ (pastCut R i) (R.self _),fun h _ c a => c a h⟩

open Tern
noncomputable def useVersion (code : E → Bool → K → Bool) (u : Mark E) (i : E) : K → Bool := by
  classical
  exact code i (decide (u i))

def contract (m : Machine E K X) (code : E → Bool → K → Bool) : Policy E :=
  fun u => m.Safe (useVersion code u)

theorem finiteFault (m : Machine E K X) (code : E → Bool → K → Bool) :
    Local (contract m code) := by
  intro u n
  obtain ⟨x,h⟩ := Classical.not_forall.mp n
  obtain ⟨l,h⟩ := Classical.not_forall.mp h
  obtain ⟨p,h⟩ := Classical.not_imp.mp h
  refine ⟨l,fun v e g => h (g x l (m.replay p ?_))⟩
  intro i t
  by_cases a : u i
  · simp [useVersion,a,(e i t).mp a]
  simp [useVersion,a,mt (e i t).mpr a]

theorem extraction (m : Machine E K X) (code : E → Bool → K → Bool) :
    contract m code = Cut (must (contract m code)) ↔ Regular (contract m code) := by
  rw [characterize,and_iff_left (finiteFault _ _)]

end Koto.Skiff
