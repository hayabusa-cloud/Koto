import PennonRun

namespace Koto.Pennon.Plant
open Skiff
variable {E F P : Type} {a : Plant E P} {b : Plant F P}

def Probe (a : Plant E P) (allowed : Mark P) (i : P) :=
  ∃ s, a.Public s ∧ Sub s allowed ∧ s i

/-- A single successful probe may have used any subset of the permitted
ports. Its clock and its internal history are unavailable to the tester. -/
theorem recover {s} : a.Public s ↔ Small s ∧ ∀ i, s i → a.Probe s i := by
  constructor
  · intro h
    refine ⟨?_,fun _ t => ⟨s,h,fun _ x => x,t⟩⟩
    apply h.induct
    · exact ⟨[],fun _ x => x.elim⟩
    intro u i _ _ _ f
    obtain ⟨l,g⟩ := f
    exact ⟨i::l,fun x y => List.mem_cons.mpr (Or.imp id (g x) y)⟩
  rintro ⟨⟨l,bound⟩,test⟩
  have gather (xs : List P) :
      ∃ t, a.Public t ∧ Sub t s ∧ ∀ i, i ∈ xs → s i → t i := by
    induction xs with
    | nil => exact ⟨_,a.beginAt,fun _ h => h.elim,by simp⟩
    | cons i xs ih =>
      obtain ⟨t,r,le,k⟩ := ih
      by_cases d : s i
      · obtain ⟨v,f,c,m⟩ := test i d
        refine ⟨_,f.join r,fun j h => h.elim (c j) (le j),?_⟩
        intro j h y
        rcases List.mem_cons.mp h with rfl|z
        · exact Or.inl m
        exact Or.inr (k j z y)
      refine ⟨t,r,le,fun j h y => k j ?_ y⟩
      exact (List.mem_cons.mp h).resolve_left (by rintro rfl; contradiction)
  obtain ⟨t,r,le,k⟩ := gather l
  rwa [show s = t from funext fun i => propext ⟨fun h => k i (bound i h) h,le i⟩]

def Stream (a : Plant E P) (x : Nat → Mark P) :=
  ∃ y : Nat → Mark E, a.Reach (y 0) ∧
    ∀ n, a.Run (y n) (y (n+1)) ∧ a.view (y n) = x n

theorem stream {x} : a.Stream x ↔ ∀ n, a.Public (x n) ∧ Sub (x n) (x (n+1)) := by
  constructor
  · rintro ⟨y,r,step⟩ n
    have all (m : Nat) : a.Reach (y m) := by
      induction m with
      | zero => exact r
      | succ m ih => exact ih.append (step m).1
    refine ⟨⟨_,all n,(step n).2⟩,?_⟩
    rw [← (step n).2,← (step (n+1)).2]
    exact fun _ ⟨i,h,e⟩ => ⟨i,(step n).1.keep i h,e⟩
  intro h
  let T (n : Nat) := { v // a.view v = x n }
  obtain ⟨u,r,z⟩ := (h 0).1
  have more (n : Nat) (v : T n) : ∃ w : T (n+1), a.Run v.val w.val := by
    obtain ⟨w,g,k⟩ := extend (v := v.val) (h (n+1)).1 (by rw [v.property]; exact (h n).2)
    exact ⟨⟨w,k⟩,g⟩
  let y : (n : Nat) → T n := Nat.rec (motive := T) ⟨u,z⟩ fun n v => (more n v).choose
  exact ⟨fun n => (y n).val,r,fun n => ⟨(more n (y n)).choose_spec,(y n).property⟩⟩

/-- Accepting a stream can depend on the complete public history. -/
def May (a : Plant E P) (client : (Nat → Mark P) → Prop) :=
  ∃ x, a.Stream x ∧ client x

def Refines (a : Plant E P) (b : Plant F P) := ∀ s, a.Public s → b.Public s

theorem basis : (∀ u i, a.Probe u i → b.Probe u i) ↔ a.Refines b := by
  constructor
  · intro h s r
    obtain ⟨f,t⟩ := recover.mp r
    exact recover.mpr ⟨f,fun i d => h s i (t i d)⟩
  exact fun h _ _ ⟨s,r,d,g⟩ => ⟨s,h s r,d,g⟩

theorem clients : a.Refines b ↔ ∀ c, a.May c → b.May c := by
  constructor
  · rintro h c ⟨x,g,r⟩
    exact ⟨x,stream.mpr fun n =>
      ⟨h _ (stream.mp g n).1,(stream.mp g n).2⟩,r⟩
  intro h s r
  obtain ⟨y,t,d⟩ := h (fun x => x 0 = s)
    ⟨fun _ => s,stream.mpr fun _ => ⟨r,fun _ k => k⟩,rfl⟩
  exact d ▸ (stream.mp t 0).1

end Koto.Pennon.Plant
