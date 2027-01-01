import SextantCount

namespace Koto.Sextant.Trade
open Sounding

/-! Two different ways to recover one debt. A common sensor requires a
different projection per district. A separate sensor for each household
always uses the same projection. Their two readings agree on the debt. -/

abbrev Home (K : Type) := K × Bool
abbrev Query (K : Type) := Option (Home K)
abbrev Reply (K : Type) := Option K → Bool

variable {K I M : Type}

def cut (x : Home K) (w : Bool × Response (Query K) (Reply K)) :=
  w.2 [] none (some x.1) = w.1 ∧ w.2 [] (some x) none = w.1

structure Route (K I M : Type) where
  report : Home K → I
  request : I → Query K
  send : I → M
  read : M → Reply K → Bool

def ask (p : Route K I M) (x : Home K) := p.request (p.report x)
def settle (p : Route K I M) (x : Home K) := p.read (p.send (p.report x))

def controller (p : Route K I M) (x : Home K) : Code (Query K) (Reply K) :=
  .ask (ask p x) fun r => .give (settle p x r)

def Valid (p : Route K I M) := Handles mirror cut (controller p)

theorem test {p : Route K I M} :
    Valid p ↔ ∀ x (t : Query K → Reply K) b, t none (some x.1) = b → t (some x) none = b →
      settle p x (t (ask p x)) = b := by
  constructor
  · intro h x t b l k
    exact reflected.mp (h x (b,fun _ => t) ⟨l,k⟩)
  rintro h x ⟨b,t⟩ ⟨l,k⟩
  exact reflected.mpr (h x (t []) b l k)

theorem choices {p : Route K I M} (h : Valid p) (x : Home K) :
    (ask p x = none ∧ settle p x = fun r => r (some x.1)) ∨
    (ask p x = some x ∧ settle p x = fun r => r none) := by
  classical
  have live := test.mp h x
  cases e : ask p x with
  | none =>
    refine .inl ⟨rfl,funext fun r => ?_⟩
    let t : Query K → Reply K := fun q => if q = none then r else fun _ => r (some x.1)
    have k := live t (r (some x.1)) (by simp [t]) (by simp [t])
    simpa [e,t] using k
  | some y =>
    by_cases l : y = x
    · subst y
      refine .inr ⟨rfl,funext fun r => ?_⟩
      let t : Query K → Reply K := fun q => if q = some x then r else fun _ => r none
      have k := live t (r none) (by simp [t]) (by simp [t])
      simpa [e,t] using k
    have both (b : Bool) : settle p x (fun _ => false) = b := by
      let t : Query K → Reply K := fun q _ => if q = some y then false else b
      have k := live t b (by simp [t]) (by simp [t,Ne.symm l])
      simpa [e,t] using k
    exact False.elim (Bool.false_ne_true ((both false).symm.trans (both true)))

def localRoute : Route K (Home K) Unit :=
  ⟨id,some,fun _ => (),fun _ r => r none⟩

def shared : Route K K K :=
  ⟨Prod.fst,fun _ => none,id,fun k r => r (some k)⟩

theorem localWorks : Valid (localRoute (K:=K)) := test.mpr fun _ _ _ _ h => h

theorem sharedWorks : Valid (shared (K:=K)) := test.mpr fun _ _ _ h _ => h

theorem projection {a b : Option K}
    (e : (fun r : Reply K => r a) = fun r => r b) : a = b := by
  classical
  have k := congrFun e (fun i => decide (i = b))
  simpa using k

/-- A singleton carry forces a distinct report for each household.
This holds without a finiteness assumption on the district type. -/
theorem single {a b : K} (ne : a ≠ b) {p : Route K I M} (h : Valid p)
    (one : ∀ i j : M, i = j) : Embeds (Home K) I := by
  have eq (x y : Home K) : settle p x = settle p y := congrArg p.read (one _ _)
  have required (x : Home K) : ask p x = some x := by
    rcases choices h x with ⟨_,v⟩|k
    · have same (y : K) : x.1 = y := by
        have z := v.symm.trans (eq x (y,false))
        rcases choices h (y,false) with ⟨_,u⟩|⟨_,u⟩
        · exact Option.some.inj (projection (z.trans u))
        have bad : some x.1 = none := projection (z.trans u)
        contradiction
      exact False.elim (ne ((same a).symm.trans (same b)))
    exact k.1
  exact ⟨p.report,fun x y e =>
    Option.some.inj ((required x).symm.trans ((congrArg p.request e).trans (required y)))⟩

theorem noLeast {a b : K} (ne : a ≠ b) {n : Nat} (d : Size K n)
    {p : Route K I M} (h : Valid p) (small : Embeds I K) (tiny : Embeds M Unit) : False := by
  obtain ⟨f,i⟩ := tiny
  obtain ⟨g,j⟩ := single ne h (fun x y => i _ _ (Subsingleton.elim _ _))
  obtain ⟨k,l⟩ := small
  have bad := (embeds (d.times boolSize) d).mp
    ⟨k ∘ g,fun x y e => j x y (l _ _ e)⟩
  obtain ⟨xs,_,full,rfl⟩ := d
  have pos := List.length_pos_of_mem (full a)
  omega

end Koto.Sextant.Trade
