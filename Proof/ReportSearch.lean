import Proof.ReportKernel

/-! An executable synthesis test for finite, possibly correlated histories.
A negative answer rules out a least protocol, not all protocols. -/
namespace Koto.ReportKernel

structure Domain (α : Type) where
  elems : List α
  covers : ∀ a, a ∈ elems

private theorem every {α : Type} (d : Domain α) (f : α → Bool) :
    d.elems.all f = true ↔ ∀ a, f a = true := by
  rw [List.all_eq_true]
  exact ⟨fun h a => h a (d.covers a),fun h a _ => h a⟩

private theorem someMember {α : Type} (d : Domain α) (f : α → Bool) :
    d.elems.any f = true ↔ ∃ a, f a = true := by
  rw [List.any_eq_true]
  exact ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,d.covers a,h⟩⟩

variable {I X W C D Y : Type} (p : Task I X W C D)
    (sites : Domain I) (inputs : Domain X) (worlds : Domain W) (actions : Domain D)
    [DecidableEq C] [ok : ∀ w d, Decidable (p.accepts w d)]

private def check (r : I → X → X → Bool) :=
  worlds.elems.all fun w => actions.elems.any fun d => worlds.elems.all fun v =>
    decide (p.context w = p.context v →
      (sites.elems.all fun i => r i (p.read w i) (p.read v i)) = true → p.accepts v d)

private theorem check_iff (r : I → X → X → Bool) :
    check p sites worlds actions r = true ↔ Works p (fun i a b => r i a b = true) := by
  simp only [check,every,someMember,decide_eq_true_eq,Works]

variable [DecidableEq I] [DecidableEq X] [DecidableEq Y] (old : I → X → Y)

/-- Compute the admissible local merges one pair at a time. -/
def trial (i : I) (a b : X) :=
  decide (old i a = old i b) && check p sites worlds actions (fun j x y =>
    decide (x = y ∨ (j = i ∧ (x = a ∨ x = b) ∧ (y = a ∨ y = b))))

theorem trial_iff (i : I) (a b : X) :
    trial p sites worlds actions old i a b = true ↔ possible p (ker old) i a b := by
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq,check_iff,possible,ker]
  rfl

private def equivalences (r : I → X → X → Bool) :=
  sites.elems.all fun i => inputs.elems.all fun a => inputs.elems.all fun b =>
    inputs.elems.all fun c => decide (r i a a = true ∧ (r i a b = true → r i b a = true) ∧
      (r i a b = true → r i b c = true → r i a c = true))

omit [DecidableEq I] [DecidableEq X] in
private theorem valid_iff (r : I → X → X → Bool) :
    equivalences sites inputs r = true ↔ Valid (fun i a b => r i a b = true) := by
  simp only [equivalences,every,decide_eq_true_eq]
  exact ⟨fun h i => ⟨fun a => (h i a a a).1,fun {a b} => (h i a b b).2.1,
    fun {a b c} => (h i a b c).2.2⟩,
    fun v i a b c => ⟨(v i).refl _,(v i).symm,(v i).trans⟩⟩

def admitsLeast :=
  let r := trial p sites worlds actions old
  equivalences sites inputs r && check p sites worlds actions r

theorem admitsLeast_iff :
    admitsLeast p sites inputs worlds actions old = true ↔ ∃ r, Least p (ker old) r := by
  rw [least_iff _ (valid_ker old)]
  simp only [admitsLeast,Bool.and_eq_true,valid_iff,check_iff,trial_iff]

namespace Examples

private def bits : Domain Bool := ⟨[false,true], by decide⟩
private def three : Domain (Fin 3) := ⟨[0,1,2], by decide⟩
private def single : Domain Unit := ⟨[()], by rintro ⟨⟩; decide⟩

/-- Both publishers see the same hidden bit. Either one alone suffices,
but omitting both loses it. All local merges are individually possible. -/
def diagonal : Task Bool Bool Bool Unit Bool :=
  ⟨fun w _ => w, fun _ => (), fun w d => d = w⟩

private instance (w d) : Decidable (diagonal.accepts w d) :=
  inferInstanceAs (Decidable (d = w))

theorem correlated :
    (∀ i x y, trial diagonal bits bits bits (fun _ _ => ()) i x y = true) ∧
    ¬ ∃ r, Least diagonal (ker fun _ _ => ()) r := by
  rw [← admitsLeast_iff diagonal bits bits bits bits]
  decide

/-- The decoder knows whether the input was 2. A supplemental symbol
for 2 can reuse the symbol of either 0 or 1. These choices are incomparable
alone, but retaining the known bit makes the least combined report unique. -/
def supplemental : Task Unit (Fin 3) (Fin 3) Bool Bool :=
  ⟨fun w _ => w, fun w => w == 2, fun w d => d = (w == 0)⟩

private instance (w d) : Decidable (supplemental.accepts w d) :=
  inferInstanceAs (Decidable (d = (w == 0)))

theorem retaining :
    let can := trial supplemental single three bits (fun _ _ => ()) ()
    (can 0 2 ∧ can 2 1 ∧ ¬ can 0 1) ∧
      (¬ ∃ r, Least supplemental (ker fun _ _ => ()) r) ∧
        ∃ r, Least supplemental (ker fun _ x => x == 2) r := by
  dsimp only
  rw [← admitsLeast_iff supplemental single three three bits,
    ← admitsLeast_iff supplemental single three three bits]
  decide

/-- Three possible sites for a service. The history excludes one. All pairs
admit a common placement, even with a single publisher. The triple does not. -/
def placement : Task Unit (Fin 3) (Fin 3) Unit (Fin 3) :=
  ⟨fun w _ => w, fun _ => (), fun w d => d ≠ w⟩

private instance (w d) : Decidable (placement.accepts w d) :=
  inferInstanceAs (Decidable (d ≠ w))

theorem pairwise :
    (∀ x y, trial placement single three three (fun _ _ => ()) () x y = true) ∧
    ¬ ∃ r, Least placement (ker fun _ _ => ()) r := by
  rw [← admitsLeast_iff placement single three three three]
  decide

end Examples
end Koto.ReportKernel
