import BelfryCompile

namespace Koto.Belfry

/-! If a single collision has infinitely many ways to split it, one
channel can work on each finite sample with no finite global choice.
The common signal is an already published zero in both histories. -/
namespace Limit

def observes (p : List Nat) (n : Nat) := ∃ i ∈ p, n ≤ i

noncomputable def key (p : List Nat) (n : Nat) (b : Bool) : Nat × Bool := by
  classical
  exact (n, if observes p n then b else false)

def solves (p : List Nat) (ns : Nat → Prop) :=
  ∃ d : Nat × Bool → Bool → Bool, ∀ n, ns n → ∀ b, d (key p n b) false = b

theorem sumBound (ns : List Nat) (n : Nat) (m : n ∈ ns) : n ≤ ns.sum := by
  induction ns with
  | nil => simp at m
  | cons i l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp m with eq|e
    · omega
    have a := ih e
    omega

theorem each (ns : List Nat) : solves [ns.sum] (· ∈ ns) := by
  refine ⟨fun x _ => x.2,?_⟩
  intro n m b
  have u : observes [ns.sum] n := ⟨_,List.mem_cons_self,sumBound ns n m⟩
  simp [key,u]

theorem impossible (p : List Nat) : ¬solves p (fun _ => True) := by
  rintro ⟨d,h⟩
  have no : ¬observes p (p.sum + 1) := by
    rintro ⟨i,m,g⟩
    have u := sumBound _ _ m
    omega
  have same : key p (p.sum+1) false = key p (p.sum+1) true := by simp [key,no]
  have eq := (h _ trivial false).symm.trans ((congrArg (fun x => d x false) same).trans
    (h _ trivial true))
  contradiction

def single : Clauses Nat := fun l => ∃ a, l = [a]

theorem everyFinite (ss : List (List Nat)) : meets (· ∈ ss.flatten) (sample single ss) := by
  rintro _ ⟨⟨a,rfl⟩,u⟩
  exact ⟨a,List.mem_cons_self,List.mem_flatten.mpr ⟨_,u,List.mem_cons_self⟩⟩

theorem unbounded (p : List Nat) : ¬meets (· ∈ p) single := by
  intro h
  obtain ⟨i,m,e⟩ := h [p.sum+1] ⟨_,rfl⟩
  have v := List.mem_singleton.mp m
  have u := sumBound _ _ e
  omega

end Limit
end Koto.Belfry
