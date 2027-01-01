import RidgeRefute

/-! Search forks only on new merges. Its result generates all solutions
up to inclusion, which allows later downward-closed requirements. -/
namespace Koto.Ridge
open Grove Grove.System
variable {I : Type} {s : System I} {need : Clause s → Prop}

structure Agenda (s : System I) (need : Clause s → Prop) where
  pick : Clause s → Option (Clause s)
  done : ∀ l, s.Closed (mem l) → pick l = none → ∀ c, need c → Hit (mem l) c
  newChoice : ∀ l c, s.Closed (mem l) → pick l = some c → need c ∧ ∀ a ∈ c, a ∉ l

def Extends (s : System I) (need : Clause s → Prop) (l : Clause s) (p : s.Rel) :=
  Works s need p ∧ s.Le (mem l) p

variable [DecidableEq s.Atom] (m : s.Menu) (g : Agenda s need)

def step (l : Clause s) : Option (Clause s) :=
  match (System.next m l).find? (fun a => decide (a ∉ l)) with
  | some a => some [a]
  | none => if testAll m l then g.pick l else some []

theorem stepSpec (l : Clause s) :
    match step m g l with
    | none => Works s need (mem l)
    | some c => (∀ a ∈ c, a ∉ l) ∧ ∀ p, Extends s need l p → Hit p c := by
  unfold step
  cases e : (System.next m l).find? (fun a => decide (a ∉ l)) with
  | none =>
    have k : s.Closed (mem l) := by
      apply (exactStep m).mp
      intro a v
      simpa using List.find?_eq_none.mp e a v
    by_cases good : testAll m l = true
    · rw [ite_eq_left good]
      cases h : g.pick l with
      | none => exact ⟨⟨k,(allIff m l).mp good⟩,g.done l k h⟩
      | some c =>
        obtain ⟨v,w⟩ := g.newChoice l c k h
        exact ⟨w,fun _ b => b.1.2 c v⟩
    · rw [ite_eq_right good]
      refine ⟨by simp,fun p a => False.elim (good ((allIff m l).mpr ?_))⟩
      exact fun i x => (s.test i).shrink (a.1.1.2 i x) (a.2 i x)
  | some a =>
    refine ⟨by simpa using List.find?_some e,fun p h => ⟨a,by simp,?_⟩⟩
    exact extendIn m h.1.1.1 h.2 _ _ _ (List.mem_of_find?_eq_some e)

def walk : Nat → Clause s → List (Clause s)
  | 0,_ => []
  | n+1,l =>
    match step m g l with
    | none => [l]
    | some c => c.flatMap fun a => walk n (a::l)

def solve := walk m g (m.atoms.items.length + 1) []

/-- Proof by remaining atoms. The finite covers may contain duplicates. -/
theorem traverse {n} {l : Clause s} (nd : l.Nodup) (room : m.atoms.items.length < l.length + n) :
    (∀ u ∈ walk m g n l, Extends s need l (mem u)) ∧
    ∀ p, Extends s need l p → ∃ u ∈ walk m g n l, s.Le (mem u) p := by
  induction n generalizing l with
  | zero =>
    have := nd.length_le_of_subset (fun a _ => m.atoms.full a)
    omega
  | succ n ih =>
    have h := stepSpec m g l
    rw [walk]
    cases e : step m g l with
    | none =>
      rw [e] at h
      refine ⟨?_,fun _ a => ⟨l,List.mem_cons_self,a.2⟩⟩
      intro u v
      obtain rfl := List.mem_singleton.mp v
      exact ⟨h,fun _ _ _ b => b⟩
    | some c =>
      rw [e] at h
      have child := fun a (v : a ∈ c) => ih (List.nodup_cons.mpr ⟨h.1 a v,nd⟩)
        (by simp only [List.length_cons]; omega)
      constructor
      · intro u v
        obtain ⟨a,t,b⟩ := List.mem_flatMap.mp v
        obtain ⟨w,f⟩ := (child a t).1 u b
        exact ⟨w,fun i x y j => f i x y (.tail _ j)⟩
      intro p ok
      obtain ⟨a,t,b⟩ := h.2 p ok
      have more : s.Le (mem (a::l)) p := by
        intro i x y v
        rcases List.mem_cons.mp v with rfl|j
        · exact b
        exact ok.2 i x y j
      obtain ⟨u,v,w⟩ := (child a t).2 p ⟨ok.1,more⟩
      exact ⟨u,List.mem_flatMap.mpr ⟨a,t,v⟩,w⟩

theorem basis :
    (∀ u ∈ solve m g, Works s need (mem u)) ∧
    ∀ p, Works s need p → ∃ u ∈ solve m g, s.Le (mem u) p := by
  have h := traverse m g (l := []) (n := m.atoms.items.length+1) (by simp) (by simp)
  exact ⟨fun u v => (h.1 u v).1,fun p ok => h.2 p ⟨ok,by simp [Le,mem]⟩⟩

theorem reuse (accept : s.Rel → Prop)
    (down : ∀ p q, s.Le p q → accept q → accept p) :
    (∃ p, Works s need p ∧ accept p) ↔ ∃ l ∈ solve m g, accept (mem l) := by
  constructor
  · rintro ⟨p,h,b⟩
    obtain ⟨l,v,w⟩ := (basis m g).2 p h
    exact ⟨l,v,down _ _ w b⟩
  rintro ⟨l,v,w⟩
  exact ⟨mem l,(basis m g).1 l v,w⟩

end Koto.Ridge
