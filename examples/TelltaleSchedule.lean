import TelltaleChannel

namespace Koto.Telltale

variable {S W D : Type}

def Legal (f : Phase S W) (K : State S W) (m : Link S W → W → D) :=
  ∀ e, f.net e → ∀ u v, K e.src u v ∨ e.guard u v → m e u = m e v

def receive (f : Phase S W) (K : State S W) (m : Link S W → W → D) : State S W :=
  fun i u v => f.fresh i u v ∧ (f.keep i → K i u v) ∧
    ∀ e, f.net e → e.dst = i → m e u = m e v

theorem usable (f : Phase S W) (K : State S W) : Legal f K (packet K) := by
  rintro e _ u v (h|h)
  · exact row.mpr (.localEq h)
  exact row.mpr (.hidden h)

theorem exactStep (f : Phase S W) (K : State S W) :
    receive f K (packet K) = advance f K := by
  funext i u v
  simp only [receive,packet,row,advance]

theorem finest {f : Phase S W} {K : State S W} {m : Link S W → W → D}
    (h : Legal f K m) : refines (advance f K) (receive f K m) := by
  rintro i u v ⟨a,b,k⟩
  exact ⟨a,b,fun e t z => (k e t z).respects
    (fun _ _ w => h e t _ _ (.inl w)) (fun _ _ w => h e t _ _ (.inr w))⟩

structure Slot (S W : Type) where
  phase : Phase S W
  due : State S W

/-- At each deadline the site's memory must determine the required
response. Competitors may use a different message type in each slot. -/
inductive Play : State S W → List (Slot S W) → State S W → Prop where
  | done (K) : Play K [] K
  | send {K L : State S W} {a : Slot S W} {as : List (Slot S W)}
      {T : Type} {m : Link S W → W → T} :
      Legal a.phase K m → refines (receive a.phase K m) a.due →
      Play (receive a.phase K m) as L → Play K (a::as) L

def run : State S W → List (Slot S W) → State S W
  | K, [] => K
  | K, a::as => run (advance a.phase K) as

def valid : State S W → List (Slot S W) → Prop
  | _, [] => True
  | K, a::as => refines (advance a.phase K) a.due ∧ valid (advance a.phase K) as

variable {K L P : State S W} {as : List (Slot S W)}

theorem best (h : Play L as P) (e : refines K L) :
    valid K as ∧ refines (run K as) P := by
  induction h generalizing K with
  | done => exact ⟨trivial,e⟩
  | send a d _ ih =>
    have v := compose (monotone _ e) (finest a)
    obtain ⟨u,l⟩ := ih v
    exact ⟨⟨compose v d,u⟩,l⟩

theorem implements (h : valid K as) : Play K as (run K as) := by
  induction as generalizing K with
  | nil => exact .done K
  | cons a as ih =>
    exact .send (usable a.phase K) (by rw [exactStep]; exact h.1)
      (by rw [exactStep]; exact ih h.2)

theorem complete :
    (∃ P, Play K as P ∧ refines P L) ↔ valid K as ∧ refines (run K as) L := by
  constructor
  · rintro ⟨P,h,e⟩
    obtain ⟨v,p⟩ := best h (refl K)
    exact ⟨v,compose p e⟩
  exact fun ⟨h,e⟩ => ⟨_,implements h,e⟩

theorem link (bs : List (Slot S W)) :
    valid K (as ++ bs) ↔ valid K as ∧ valid (run K as) bs := by
  induction as generalizing K with
  | nil => simp [valid,run]
  | cons _ _ ih => simp only [List.cons_append,valid,run,ih,and_assoc]

/-- The empty suffix with an arbitrary final test observes precisely
the information needed for substitution under all subsequent schedules. -/
theorem future :
    refines K L ↔ ∀ (bs : List (Slot S W)) (goal : State S W),
      (∃ P, Play L bs P ∧ refines P goal) → ∃ P, Play K bs P ∧ refines P goal := by
  constructor
  · rintro h bs goal ⟨P,p,e⟩
    obtain ⟨v,k⟩ := best p h
    exact complete.mpr ⟨v,compose k e⟩
  intro h
  exact (complete.mp (h [] L ⟨L,.done _,refl L⟩)).2

end Koto.Telltale
