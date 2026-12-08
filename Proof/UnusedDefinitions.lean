import Proof.SharedReceive
import Proof.SurfaceTyping

/-! An unused scalar definition can be dropped after checking the authored
    endpoint. Both replies to every Boolean receive remain in its semantics. -/
namespace Koto.UnusedDefinitions

open Surface (Env EnvModels Program Typed)

def prune : Program → Program
  | .pure e => .pure e
  | .action a p => .action a (prune p)
  | .send e p => .send e (prune p)
  | .receive ty name p => .receive ty name (prune p)
  | .branch e y n => .branch e (prune y) (prune n)
  | .define name e p =>
    let rest := prune p
    if SharedReceive.reads rest name then .define name e rest else rest

/-- The original strict evaluation and the pruned endpoint have the same
    entire decision tree in every environment satisfying the original typing. -/
theorem specialize_eq (typed : Typed forbidden ctx p s out) (models : EnvModels env ctx) :
    Surface.specialize p env = Surface.specialize (prune p) env := by
  induction typed generalizing env with
  | pure => rfl
  | action _ _ ih => simp only [prune, Surface.specialize, ih models]
  | send _ _ _ ih => simp only [prune, Surface.specialize, ih models]
  | branch _ _ _ iy ino => simp only [prune, Surface.specialize, iy models, ino models]
  | @receive ctx name ty s mid p out _ _ _ ih =>
    cases ty with
    | unit => simp only [prune, Surface.specialize, ih (models.extend name .unit)]
    | bool => simp only [prune, Surface.specialize, ih (models.extend name (.bool true)),
        ih (models.extend name (.bool false))]
  | @define ctx name ty p s out e _ expr _ ih =>
    obtain ⟨v, he, ht⟩ := Surface.Expr.eval_typed expr models
    have tail := ih (ht ▸ models.extend name v)
    cases used : SharedReceive.reads (prune p) name with
    | true => simp [prune, used, Surface.specialize, he, tail]
    | false =>
      simp only [prune, used, Bool.false_eq_true, ↓reduceIte, Surface.specialize, he,
        Option.bind_some, tail]
      apply SharedReceive.specialize_congr
      intro key live
      have ne : key ≠ name := by rintro rfl; rw [used] at live; cases live
      simp [Surface.lookup, ne]

theorem source (admitted : Surface.check p forbidden s = some out)
    (checked : SharedReceive.specialize (prune p) [] = some r) :
    Surface.specialize p [] = some (SharedReceive.expand r) :=
  (specialize_eq (Surface.check_iff.mp admitted).2 EnvModels.empty).trans (SharedReceive.source checked)

/-- The indexed checker can read the shared residual without enumerating
    valuations of bindings that have disappeared. -/
def closed (p : Program) : Branch.Program :=
  SharedReceive.expand ((SharedReceive.specialize (prune p) []).getD (.pure .unit))

theorem specialized (admitted : Surface.check p forbidden s = some out) :
    Surface.specialize p [] = some (closed p) := by
  have typed := (Surface.check_iff.mp admitted).2
  obtain ⟨b, hb⟩ := typed.specializable EnvModels.empty
  have total := (SharedReceive.specialize_exact (prune p) []).trans
    ((specialize_eq typed EnvModels.empty).symm.trans (Surface.specialize_complete hb))
  cases compact : SharedReceive.specialize (prune p) [] with
  | none => simp [compact] at total
  | some r => simpa [closed, compact] using source admitted compact

end Koto.UnusedDefinitions
