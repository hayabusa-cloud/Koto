import MastGate
import RippleCut

/-! Information can flow through cycles. The semantic closure ignores
timing and silence. It contains exactly the events forced by available
positive evidence, including events enabled by a previous release. -/
namespace Koto.MastNet
open RippleCut
variable {A : Type}

structure Rules (A : Type) where
  ready : Seen A → A → Prop
  mono : ∀ {s t}, Sub s t → ∀ i, ready s i → ready t i

variable (g : Rules A) (s : Seen A)

def Closed (t : Seen A) := ∀ i, g.ready t i → t i

def reach (i : A) := ∀ t : Seen A, Sub s t → Closed g t → t i

theorem start : Sub s (reach g s) := fun _ h _ m _ => m _ h

theorem stable : Closed g (reach g s) := by
  intro i h t m c
  exact c i (g.mono (fun _ p => p t m c) _ h)

theorem least {t} (m : Sub s t) (c : Closed g t) : Sub (reach g s) t :=
  fun _ h => h t m c

theorem mono {t} (m : Sub s t) : Sub (reach g s) (reach g t) :=
  least g s (fun i h => start g t _ (m i h)) (stable g t)

def Can (i : A) := ¬ s i ∧ g.ready s i

inductive Steps (g : Rules A) : Seen A → List A → Seen A → Prop where
  | nil (v) : Steps g v [] v
  | cons {v i xs w} : Can g v i → Steps g (RippleCut.insert v i) xs w → Steps g v (i::xs) w

variable {s} {t : Seen A} {xs : List A}

theorem fire {i} (h : Can g s i) :
    reach g (RippleCut.insert s i) = reach g s := by
  have left := least g (RippleCut.insert s i) (t:=reach g s) (by
    rintro a (rfl|u)
    · exact stable g s _ (g.mono (start g s) _ h.2)
    exact start g s a u) (stable g s)
  have right := mono g (t:=RippleCut.insert s i) (s:=s) (fun _ m => .inr m)
  exact funext fun a => propext ⟨left a,right a⟩

theorem invariant (run : Steps g s xs t) : reach g t = reach g s := by
  induction run with
  | nil => rfl
  | cons h _ ih => exact ih.trans (fire g h)

theorem items (run : Steps g s xs t) :
    Sub s t ∧ xs.Nodup ∧ ∀ i, i ∈ xs ↔ t i ∧ ¬ s i := by
  induction run with
  | nil => exact ⟨fun _ => id,.nil,by simp⟩
  | @cons v i xs w h _ ih =>
    obtain ⟨m,d,k⟩ := ih
    refine ⟨fun _ p => m _ (.inr p),List.nodup_cons.mpr ⟨?_,d⟩,?_⟩
    · exact fun a => ((k i).mp a).2 (.inl rfl)
    intro j
    rw [List.mem_cons,k]
    by_cases eq : j = i
    · subst j
      exact iff_of_true (.inl rfl) ⟨m _ (.inl rfl),h.1⟩
    simp only [RippleCut.insert,eq,false_or]

theorem maximal (run : Steps g s xs t) :
    (∀ i, ¬ Can g t i) ↔ t = reach g s := by
  rw [← invariant g run]
  constructor
  · intro none
    have cl : Closed g t := fun i h => Classical.byContradiction fun no => none i ⟨no,h⟩
    exact funext fun a => propext ⟨start g t a,least g t (fun _ => id) cl a⟩
  rintro eq i ⟨no,yes⟩
  have p := stable g t i
  exact no (eq.symm ▸ p (g.mono (start g t) i yes))

theorem finish {base : Seen A} (pool : List A) (cover : ∀ i, reach g base i → ¬ base i → i ∈ pool) :
    ∃ order, Steps g base order (reach g base) := by
  classical
  by_cases endNow : ∀ i, ¬ Can g base i
  · rw [← (maximal g (.nil base)).mp endNow]
    exact ⟨[],.nil _⟩
  obtain ⟨i,h⟩ := Classical.not_forall.mp endNow
  have go := Classical.byContradiction h
  obtain ⟨l,path⟩ := finish (base:=RippleCut.insert base i) (pool.erase i) (by
    intro a m no
    rw [fire g go] at m
    exact (List.mem_erase_of_ne (fun eq => no (.inl eq))).mpr (cover _ m (fun b => no (.inr b))))
  rw [fire g go] at path
  exact ⟨i::l,.cons go path⟩
termination_by pool.length
decreasing_by
  classical
  have m := cover i (stable g base i (g.mono (start g base) _ go.2)) go.1
  rw [List.length_erase_of_mem m]
  have := List.length_pos_of_mem m
  omega

end Koto.MastNet
