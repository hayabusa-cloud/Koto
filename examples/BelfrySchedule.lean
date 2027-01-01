import BelfryOrder

namespace Koto.Belfry
open Braid
variable {E : Type}

inductive Fires (prior : E → List E) (a : E → Prop) : (E → Prop) → Prop where
  | idle : Fires prior a a
  | next {d} (u : Fires prior a d) (e : E) (fresh : ¬d e)
      (ready : ∀ x ∈ prior e, d x) : Fires prior a (fun x => d x ∨ x = e)

variable {prior : E → List E} {a d t : E → Prop}

theorem Fires.join (u : Fires prior a d) (v : Fires prior d t) :
    Fires prior a t := by
  induction v with
  | idle => exact u
  | next _ e h p ih => exact .next ih e h p

theorem Fires.legal (u : Fires prior a d) (h : Ideal prior a) :
    Ideal prior d := by
  induction u with
  | idle => exact h
  | next _ e _ ready ih =>
    rintro _ (p|rfl) x m
    · exact .inl (ih _ p x m)
    exact .inl (ready _ m)

def Ranked (prior : E → List E) :=
  ∃ rank : E → Nat, ∀ y x, x ∈ prior y → rank x < rank y

theorem schedule (ce : Cover E) (ranked : Ranked prior)
    (h : Ideal prior t) (sub : ∀ i, a i → t i) : Fires prior a t := by
  classical
  obtain ⟨rank,lt⟩ := ranked
  suffices ∀ n (l : List E) (d : E → Prop), l.length ≤ n →
      (∀ i, d i → t i) → (∀ i, t i → ¬d i → i ∈ l) → Fires prior d t from
    this ce.items.length ce.items a (Nat.le_refl _) sub (fun i _ _ => ce.full i)
  intro n
  induction n with
  | zero =>
    intro l d len small left
    have no : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    have eq : d = t := by
      funext i
      exact propext ⟨small i,fun e => Classical.byContradiction
        (fun u => by have m := left i e u; simp [no] at m)⟩
    rw [eq]
    exact .idle
  | succ n ih =>
    intro l d len small left
    by_cases done : ∀ i, t i → d i
    · have eq : d = t := funext (fun i => propext ⟨small i,done i⟩)
      rw [eq]
      exact .idle
    obtain ⟨x,m⟩ := Classical.not_forall.mp done
    obtain ⟨i,g,k⟩ := Orders.progress prior rank lt (fun j => d j ∨ ¬t j) x
      (fun r => m (fun u => r.resolve_right (fun v => v u)))
    have u : t i := Classical.byContradiction (fun z => g (.inr z))
    have v : ¬d i := fun z => g (.inl z)
    have step := Fires.next (prior := prior) (a := d) .idle i v
      (fun j b => (k j b).resolve_right (fun z => z (h _ u j b)))
    apply step.join
    apply ih (l.erase i)
    · rw [List.length_erase_of_mem (left i u v)]
      omega
    · rintro j (e|rfl)
      · exact small _ e
      exact u
    intro j e z
    exact (List.mem_erase_of_ne (show j ≠ i from fun eq => z (.inr eq))).mpr
      (left j e (fun q => z (.inl q)))

def Occurs (prior : E → List E) (w : Window E) :=
  ∃ d, Fires prior (fun _ => False) d ∧ Fires prior d (fun _ => True) ∧
    (∀ i ∈ w.seen, d i) ∧ ∀ j ∈ w.future, ¬d j

theorem prefixExact [DecidableEq E] (ce : Cover E) (ranked : Ranked prior) (w : Window E) :
    enabled ce prior w = true ↔ Occurs prior w := by
  rw [decideCut]
  constructor
  · rintro ⟨d,h,v⟩
    exact ⟨d,schedule ce ranked h (fun _ e => e.elim),
      schedule ce ranked (fun _ _ _ _ => trivial) (fun _ _ => trivial),v⟩
  rintro ⟨d,h,_,v⟩
  exact ⟨d,h.legal (fun _ e => e.elim),v⟩

end Koto.Belfry
