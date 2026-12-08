import Proof.JoinSoundness
import Proof.EndpointImage

/-! Check a finite endpoint through an indexed view of its instruction table.
    The authored ownership proof and the physical operands remain observable. -/
namespace Koto.GraphAdmission

open Branch (Program Code Instruction Represents)

-- A projection can read the ordinary program without constructing its
-- lexical proof tree at every later use of the admitted source.
def project (env : OwnedSurface.Env) : OwnedSurface.Source → Option Surface.Program
  | .ret e => some (.pure e)
  | .seq line body => (OwnedSurface.openLine env line).bind fun f =>
    (project f.env body).map f.surface
  | .branch e y n => do return .branch e (← project env y) (← project env n)

theorem project_exact (p : OwnedSurface.Source) (env : OwnedSurface.Env) :
    project env p = OwnedSurface.programAt env p := by
  induction p generalizing env with
  | ret => rfl
  | seq line body ih =>
    rw [OwnedSurface.program_seq]
    simp only [project,ih]
  | branch e y n iy ino => simp [project,OwnedSurface.program_branch,iy,ino]

def projected (ds : OwnedSurface.Inputs) (raw : JoinArguments.Source) : Option Surface.Program :=
  (JoinSelection.compact ⟨[],ds⟩ raw).bind (project (OwnedSurface.inputEnv ds))

theorem admitted_projection {ds raw p} (h : JoinSelection.elaborate ds raw = some p) :
    projected ds raw = some p := by
  obtain ⟨expanded,expandedOK,valid⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,resolved,_⟩ := OwnedSurface.elaborated_paths valid
  simp [projected,expandedOK,project_exact,OwnedSurface.programAt,resolved]

def source (ds : OwnedSurface.Inputs) (raw : JoinArguments.Source)
    (_ : (JoinSelection.elaborate ds raw).isSome = true) : Surface.Program :=
  (projected ds raw).getD (.pure (.literal .unit))

theorem source_exact {ds raw} (ok : (JoinSelection.elaborate ds raw).isSome = true) :
    JoinSelection.elaborate ds raw = some (source ds raw ok) := by
  cases h : JoinSelection.elaborate ds raw with
  | none => simp [h] at ok
  | some p => simp [source,admitted_projection h]

def closed (p : Surface.Program) : Program := (Surface.specialize p []).getD (.pure .unit)

theorem specialized {p s out} (h : Surface.check p reserved s = some out) :
    Surface.specialize p [] = some (closed p) := by
  obtain ⟨b,hb⟩ := (Surface.check_iff.mp h).2.specializable Surface.EnvModels.empty
  simp [closed,Surface.specialize_complete hb]

def checkAt (fetch : Nat → Option Instruction) (pc : Nat) : Program → Bool
  | .pure v => fetch pc == some (.ret v)
  | .seq a p => match fetch pc with
    | some (.action b dst) => b == a && checkAt fetch dst p
    | _ => false
  | .receive y n => match fetch pc with
    | some (.receive l r) => checkAt fetch l y && checkAt fetch r n
    | _ => false

theorem checkAt_eq (g : Code) (p : Program) (same : ∀ i, f i = g[i]?) (i : Nat) :
    checkAt f i p = Branch.matchCode g i p := by
  induction p generalizing i with
  | pure => simp [checkAt, Branch.matchCode, same]
  | seq a p ih =>
    simp only [checkAt, Branch.matchCode, same]
    cases h : g[i]? with
    | none => rfl
    | some row => cases row <;> simp [ih]
  | receive y n iy ino =>
    simp only [checkAt, Branch.matchCode, same]
    cases h : g[i]? with
    | none => rfl
    | some row => cases row <;> simp [iy,ino]

def edge (fetch : Nat → Option Instruction) (i j : Nat) : Bool :=
  match fetch i with
  | some (.action _ k) => k == j
  | some (.receive y n) => y == j || n == j
  | _ => false

private theorem root (g : Code) (i : Nat) (p : Program) : i ∈ EndpointImage.addresses g i p := by
  cases p <;> exact List.mem_cons_self

private theorem next_address {g : Code} (rep : Represents g pc p)
    (hit : i ∈ EndpointImage.addresses g pc p) (step : edge (fun n => g[n]?) i j = true) :
    j ∈ EndpointImage.addresses g pc p := by
  induction rep with
  | pure fetch =>
    obtain rfl := List.mem_singleton.mp hit
    simp [edge,fetch] at step
  | @seq pc dst body act fetch tail ih =>
    simp only [EndpointImage.addresses,fetch,List.mem_cons] at hit ⊢
    rcases hit with rfl | sub
    · have eq : dst = j := by simpa [edge,fetch] using step
      exact .inr (eq ▸ root g dst body)
    · exact .inr (ih sub)
  | @receive pc y left n right fetch yes no iy ino =>
    simp only [EndpointImage.addresses,fetch,List.mem_cons,List.mem_append] at hit ⊢
    rcases hit with rfl | ly | ln
    · have choices : y = j ∨ n = j := by simpa [edge,fetch] using step
      rcases choices with rfl | rfl
      · exact .inr (.inl (root g y left))
      · exact .inr (.inr (root g n right))
    · exact .inr (.inl (iy ly))
    · exact .inr (.inr (ino ln))

def parents (count : Nat) (fetch : Nat → Option Instruction) (parent rank : Nat → Nat) :=
  (List.range count).all fun i => i == 0 ||
    (decide (parent i < count) && decide (rank (parent i) < rank i) && edge fetch (parent i) i)

/-- Earlier ranks justify every nonentry instruction, even when its numeric
    address precedes its parent in the submitted layout. -/
theorem coverage {g : Code} (rep : Represents g 0 p) (lookup : ∀ i, fetch i = g[i]?)
    (ok : parents g.length fetch parent rank = true) : EndpointImage.covers g p = true := by
  have eligible := List.all_eq_true.mp ok
  have every (depth i : Nat) (hi : i < g.length) (hd : rank i = depth) :
      i ∈ EndpointImage.addresses g 0 p := by
    induction depth using Nat.strongRecOn generalizing i with
    | ind depth ih =>
      by_cases zero : i = 0
      · exact zero ▸ root g 0 p
      · have ready := eligible i (List.mem_range.mpr hi)
        simp only [beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ready
        obtain ⟨⟨bound,smaller⟩,step⟩ := ready.resolve_left zero
        apply next_address rep (ih _ (hd ▸ smaller) _ bound rfl)
        simpa only [funext lookup] using step
  exact EndpointImage.covers_iff.mpr (fun i hi => every _ i hi rfl)

end Koto.GraphAdmission
