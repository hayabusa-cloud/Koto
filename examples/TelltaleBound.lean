import TelltaleAccess

namespace Koto.Telltale

variable {S W V : Type} {g : Net S W} {K P : State S W}

/-- No sequence of n subnetwork steps can learn more than n full waves. -/
theorem speed {xs : List (Slot S W)} (u : Play K xs P)
    (v : ∀ a ∈ xs, allowed g a) : refines (iterate g K xs.length) P := by
  suffices ∀ (n : Nat) (L : State S W), refines (iterate g L n) K →
      refines (iterate g L (n + xs.length)) P by
    simpa using this 0 K (refl K)
  induction u with
  | done => exact fun _ _ e => e
  | @send K L a as T m legal _ _ ih =>
    intro n M k
    obtain ⟨h,b,e⟩ := v a List.mem_cons_self
    rw [List.length_cons,show n + (as.length + 1) = n + 1 + as.length by omega]
    apply ih (fun x p => v x (List.mem_cons_of_mem a p))
    refine compose ?_ (finest legal)
    rw [e,iterate]
    refine compose (monotone _ k) ?_
    exact fun _ _ _ t => ⟨t.1,t.2.1,fun j r => t.2.2 j (b j r)⟩

def Solves (g : Net S W) (K L : State S W) (n : Nat) :=
  ∃ xs P, List.length xs = n ∧ (∀ a ∈ xs, allowed g a) ∧ Play K xs P ∧ refines P L

theorem budget (n : Nat) (L : State S W) :
    Solves g K L n ↔ refines (iterate g K n) L := by
  constructor
  · rintro ⟨xs,P,rfl,v,u,h⟩
    exact compose (speed u v) h
  intro t
  refine ⟨_,_,List.length_replicate,?_,realize g K n,t⟩
  intro a m
  have e := (List.mem_replicate.mp m).2
  subst a
  exact ⟨g,fun _ h => h,rfl⟩

/-- An n-edge walk, allowing repeated vertices. -/
def Walk (child : Rel V) : Nat → V → Prop
  | 0, _ => True
  | n+1, x => ∃ y, child x y ∧ Walk child n y

theorem finiteLive (child : Rel V) (n : Nat) (v : V) :
    live child (time (I:=Nat) n) v ↔ Walk child n v := by
  induction n generalizing v with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [time,live,Walk]
    constructor
    · rintro ⟨_,y,k,h⟩
      exact ⟨y,k,(ih y).mp h⟩
    rintro ⟨y,k,h⟩
    exact ⟨parentLive k _ ((ih y).mpr h),y,k,(ih y).mpr h⟩

theorem duration (child : Rel V) (v : V) (n : Nat) :
    Solves (game child) (start V) (demand v) n ↔ ¬ Walk child n v := by
  rw [budget,← atTime (I:=Nat),pruning,test (live child (time (I:=Nat) n)),finiteLive]

/-- A countable obstruction. At the root choose an arbitrary finite
countdown, then follow its unique decreasing chain. -/
def countdown : Rel (Option Nat)
  | none, y => ∃ n, y = some n
  | some 0, _ => False
  | some (n+1), y => y = some n

theorem stops : Falls countdown none := by
  apply Acc.intro
  rintro y ⟨n,rfl⟩
  induction n with
  | zero => exact .intro _ fun _ e => False.elim e
  | succ n ih =>
    apply Acc.intro
    intro x e
    change x = some n at e
    exact e.symm ▸ ih

theorem arbitrarilyLong (n : Nat) : Walk countdown n none := by
  have tower (k : Nat) : Walk countdown k (some k) := by
    induction k with
    | zero => trivial
    | succ k h => exact ⟨_,rfl,h⟩
  cases n with
  | zero => trivial
  | succ n => exact ⟨_,⟨n,rfl⟩,tower n⟩

theorem gap :
    refines (core (game countdown) (start _)) (demand none) ∧
    ∀ n, ¬ Solves (game countdown) (start _) (demand none) n :=
  ⟨(wellFounded _ _).mpr stops,
    fun n h => (duration _ _ _).mp h (arbitrarilyLong n)⟩

end Koto.Telltale
