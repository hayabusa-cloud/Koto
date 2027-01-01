import ConvoyLink

/-! Deposit functions have a finite observation interface. Local
syntax computes that interface, including cancellation in signed sums. -/
namespace Koto.ConvoyField
open MovingNeeds MovingScan ConvoyOrder
variable {A V W : Type}

structure Field (A V W : Type) where
  run : (A → V) → W
  read : List A
  finite : Local run
  exactRead : ∀ a, a ∈ read ↔ Need run a

def term {v w : V} (d : v ≠ w) (t : MovingTerm.Term A V W) : Field A V W :=
  ⟨MovingTerm.eval t,MovingTerm.inputs t,⟨_,MovingTerm.supported t⟩,MovingTerm.sharp d t⟩

inductive Expr (A : Type) where
  | const (n : Int)
  | get (x : A)
  | plus (l r : Expr A)
  | minus (l r : Expr A)

def denote : Expr A → (A → Int) → Int
  | .const n, _ => n
  | .get x, u => u x
  | .plus l r, u => denote l u + denote r u
  | .minus l r, u => denote l u - denote r u

def syntaxInputs : Expr A → List A
  | .const _ => []
  | .get x => [x]
  | .plus l r | .minus l r => syntaxInputs l ++ syntaxInputs r

theorem bounded (e : Expr A) : Reads (denote e) (· ∈ syntaxInputs e) := by
  induction e with
  | const n => exact fun _ _ _ => rfl
  | get x => exact fun _ _ h => h _ (.head _)
  | plus l r ih jh | minus l r ih jh =>
    intro u v h
    have a := ih u v fun i m => h i (List.mem_append_left _ m)
    have b := jh u v fun i m => h i (List.mem_append_right _ m)
    simp only [denote,a,b]

variable [DecidableEq A]

def coeff (a : A) : Expr A → Int
  | .const _ => 0
  | .get x => if x = a then 1 else 0
  | .plus l r => coeff a l + coeff a r
  | .minus l r => coeff a l - coeff a r

theorem delta (a : A) (e : Expr A) (u v : A → Int) (same : Agree (· ≠ a) u v) :
    denote e u - denote e v = coeff a e * (u a - v a) := by
  induction e with
  | const n => simp [denote,coeff]
  | get x =>
    by_cases eq : x = a
    · simp [eq,denote,coeff]
    simp [denote,coeff,eq,same x eq]
  | plus l r ih jh =>
    simp only [denote,coeff,Int.add_mul,← ih,← jh]
    omega
  | minus l r ih jh =>
    simp only [denote,coeff,Int.sub_mul,← ih,← jh]
    omega

theorem sensitive (a : A) (e : Expr A) : Need (denote e) a ↔ coeff a e ≠ 0 := by
  constructor
  · rintro ⟨u,v,off,diff⟩ eq
    have h := delta a e u v off
    rw [eq,Int.zero_mul] at h
    omega
  intro nz
  let u := fun i => if i = a then (1 : Int) else 0
  have off : Agree (· ≠ a) u (fun _ => 0) := fun i h => ite_eq_right h
  refine ⟨_,_,off,?_⟩
  have h := delta _ e _ _ off
  intro eq
  rw [eq] at h
  simp [u] at h
  exact nz h.symm

def field (e : Expr A) : Field A Int Int where
  run := denote e
  read := (syntaxInputs e).filter fun a => decide (coeff a e ≠ 0)
  finite := ⟨_,bounded e⟩
  exactRead := by
    intro a
    simp only [List.mem_filter,decide_eq_true_eq,← sensitive]
    exact ⟨And.right,fun h => ⟨necessary (bounded e) a h,h⟩⟩

theorem realization (t : A → Field A V W) (d : V) (x : A) (xs : List A) :
    Fits (fun i => (t i).read) [x] x xs ↔
      ∃ code, Realizes (fun i => (t i).run) (sites x xs) [] code := by
  rw [visits,(synthesize _ d (fun i => (t i).finite) x xs []).1]
  simp only [sites,due,List.not_mem_nil,exists_imp,and_imp]
  constructor
  · exact fun h a s m i miss => miss (h s m ((t s.field).exactRead a |>.mpr i))
  exact fun h s m a i => Classical.byContradiction
    (h a s m ((t s.field).exactRead a |>.mp i))

end Koto.ConvoyField
