import Proof.GraphAdmission

namespace Koto.GraphAdmission
open OwnedSurface (Line Source Inputs)

def wordOK (ds : Inputs) (lines : List Line) : Bool :=
  match OwnedSurface.runWord (OwnedSurface.inputEnv ds) lines with
  | none => false
  | some (term,rs) => ((OwnershipPlan.compile term (OwnedSurface.schema ds)).map (·.releases)) == some rs

private theorem wordOK_sound (h : wordOK ds w = true) :
    ∃ term rs plan, OwnedSurface.runWord (OwnedSurface.inputEnv ds) w = some (term,rs) ∧
      OwnershipPlan.compile term (OwnedSurface.schema ds) = some plan ∧ plan.releases = rs := by
  cases hw : OwnedSurface.runWord (OwnedSurface.inputEnv ds) w with
  | none => simp [wordOK,hw] at h
  | some pair =>
    obtain ⟨term,rs⟩ := pair
    obtain ⟨plan,hp,eq⟩ := Option.map_eq_some_iff.mp (by simpa [wordOK,hw] using h)
    exact ⟨_,_,plan,rfl,hp,eq⟩

/-- A supplied prefix chooses syntactic arms. After its end both alternatives
    are checked, including branches impossible under the scalar environment. -/
def walk (ds : Inputs) (rev : List Line) : Source → List Bool → Bool
  | .ret _, _ => wordOK ds rev.reverse
  | .seq l p, bs => walk ds (l.ownershipLine::rev) p bs
  | .branch _ y n, [] => walk ds rev y [] && walk ds rev n []
  | .branch _ y _, true::bs => walk ds rev y bs
  | .branch _ _ n, false::bs => walk ds rev n bs

private theorem split_prefix (p : Source) (rev : List Line) (bits : List Bool) :
    walk ds rev p bits = (walk ds rev p (bits++[true]) && walk ds rev p (bits++[false])) := by
  induction p generalizing rev bits with
  | ret => simp [walk]
  | seq l p ih => exact ih _ _
  | branch t y n iy ino =>
    cases bits with
    | nil => rfl
    | cons b bs => cases b with
      | false => exact ino _ _
      | true => exact iy _ _

private theorem checked_word (p : Source) (rev : List Line) (ok : walk ds rev p [] = true)
    (chosen : OwnedSurface.word p route = some w) : wordOK ds (rev.reverse ++ w) = true := by
  induction p generalizing rev route w with
  | ret e =>
    cases route with
    | nil => cases Option.some.inj chosen; simpa [walk] using ok
    | cons => cases chosen
  | seq l p ih =>
    obtain ⟨rest,hr,rfl⟩ := Option.map_eq_some_iff.mp chosen
    simpa [List.reverse_cons,List.append_assoc] using ih (l.ownershipLine::rev) ok hr
  | branch t y n iy ino =>
    have both := Bool.and_eq_true_iff.mp ok
    cases route with
    | nil => cases chosen
    | cons b bs => cases b with
      | false => exact ino rev both.2 chosen
      | true => exact iy rev both.1 chosen

def paths (ds : Inputs) (raw : JoinArguments.Source) (bits : List Bool) : Bool :=
  match JoinSelection.compact ⟨[],ds⟩ raw with
  | none => false
  | some p => walk ds [] p bits

theorem merge_paths (yes : paths ds raw (bits++[true]) = true)
    (no : paths ds raw (bits++[false]) = true) : paths ds raw bits = true := by
  cases h : JoinSelection.compact ⟨[],ds⟩ raw with
  | none => simp [paths,h] at yes
  | some p =>
    simp only [paths,h] at yes no ⊢
    rw [split_prefix p [] bits,yes,no]
    rfl

theorem lexical_from_paths (fresh : (ds.map Prod.fst).Nodup)
    (ordinary : (projected ds raw).isSome = true) (all : paths ds raw [] = true) :
    (JoinSelection.elaborate ds raw).isSome = true := by
  cases h : JoinSelection.compact ⟨[],ds⟩ raw with
  | none => simp [paths,h] at all
  | some p =>
    simp [paths,h] at all
    cases proj : project (OwnedSurface.inputEnv ds) p with
    | none => simp [projected,h,proj] at ordinary
    | some core =>
      have admitted := OwnedSurface.elaborate_of_words (p := p) fresh (project_exact p _ ▸ proj)
        (fun route w path => wordOK_sound (by simpa using checked_word p [] all path))
      simp [JoinSelection.elaborate,h,admitted]

end Koto.GraphAdmission
