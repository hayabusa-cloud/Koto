import Proof.KernelMigration

/-! At a cut with no intervening command, remove the intermediate
    layout altogether. Equality holds on the cached code itself, not
    just its observable results. -/
namespace Koto.Kernel.Layout
open Sites

variable {V U X Y W : Type} (L : Layout V U) (M : Layout V X) (N : Layout V Y)

theorem convert_twice (v : U) : M.convert N (L.convert M v) = L.convert N v := by
  simp [convert,M.roundtrip]

theorem atom_twice (a : Atom U) : M.atom N (L.atom M a) = L.atom N a := by
  induction a with
  | var => rfl
  | lit => exact congrArg Atom.lit (convert_twice ..)
  | map | pair => simp_all only [atom,Conversion.atom,between,convert_twice]

theorem arguments_twice (xs : Arguments U) :
    (M.between N).arguments ((L.between M).arguments xs) = (L.between N).arguments xs := by
  have atoms := L.atom_twice M N
  induction xs <;> simp_all only [Conversion.arguments,atom,between,Function.comp_def,convert_twice]

theorem term_twice (p : Term U) : M.term N (L.term M p) = L.term N p := by
  have atoms := L.atom_twice M N
  have args := L.arguments_twice M N
  induction p <;> simp_all only [term,atom,Conversion.term,between,Function.comp_def,convert_twice]

theorem stack_twice (ks : Stack U) : M.stack N (L.stack M ks) = L.stack N ks := by
  induction ks with
  | nil => rfl
  | cons k _ ih =>
    have terms := L.term_twice M N
    cases k <;> simp_all only [stack,Conversion.stack,term,List.map_cons]

theorem migrate_twice (x : Worker U W) :
    M.migrate N (L.migrate M x) = L.migrate N x := by
  rcases x with ⟨i,t⟩
  cases i with
  | parked => simp only [migrate,convert_twice,stack_twice]
  | ready a => cases a <;> simp only [migrate,decision,convert_twice,stack_twice,term_twice]

namespace Schedule

/-- The next command sees only the last layout installed at its cut. -/
def install {U X Y : Type} (m : Layout V X) : Schedule V W X Y → Schedule V W U Y
  | .move n rest => .move n rest
  | .issue a rest => .move m (.issue a rest)
  | .done => .move m .done

def fuse {U Y : Type} : Schedule V W U Y → Schedule V W U Y
  | .done => .done
  | .issue a rest => .issue a rest.fuse
  | .move m rest => install m rest.fuse

def moves {U Y : Type} : Schedule V W U Y → Nat
  | .done => 0
  | .issue _ rest => rest.moves
  | .move _ rest => rest.moves + 1

variable (P : Program V) (g : Gate V W)

theorem playWith_fused (tables : Nat → Program V) (s : Schedule V W U Y) (x : Worker U W) :
    s.fuse.playWith g L tables x = s.playWith g L tables x := by
  induction s generalizing tables with
  | done => rfl
  | issue a rest ih => simp only [fuse,playWith,funext (ih L (fun i => tables (i+1)))]
  | move m rest ih =>
    simp only [fuse,playWith]
    rw [← ih]
    cases rest.fuse <;> simp only [install,playWith,migrate_twice]

theorem play_fused (s : Schedule V W U Y) (x : Worker U W) :
    s.fuse.play P g L x = s.play P g L x :=
  playWith_fused L g (fun _ => P) s x

theorem commands_fused (s : Schedule V W U Y) : s.fuse.commands L = s.commands L := by
  induction s with
  | done => rfl
  | issue _ _ ih => simp only [fuse,commands,ih]
  | move m rest ih =>
    simp only [fuse,commands]
    rw [← ih]
    cases rest.fuse <;> rfl

theorem last_fused (s : Schedule V W U Y) : s.fuse.last L = s.last L := by
  induction s with
  | done => rfl
  | issue _ _ ih => exact ih L
  | move m rest ih =>
    simp only [fuse,last]
    rw [← ih]
    cases rest.fuse <;> rfl

theorem releases_fused (s : Schedule V W U Y) : s.fuse.releases = s.releases := by
  induction s with
  | done => rfl
  | issue _ _ ih => simp only [fuse,releases,ih]
  | move m rest ih =>
    simp only [fuse,releases]
    rw [← ih]
    cases rest.fuse <;> rfl

private def leading {U Y : Type} : Schedule V W U Y → Nat
  | .move .. => 1
  | _ => 0

private theorem bound (s : Schedule V W U Y) :
    s.fuse.moves ≤ s.moves ∧ s.fuse.moves ≤ (s.commands L).length + s.fuse.leading := by
  induction s with
  | done => exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | issue _ rest ih =>
    simp only [fuse,moves,commands,List.length_cons,leading]
    have h := ih L
    have le : rest.fuse.leading ≤ 1 := by cases rest.fuse <;> simp [leading]
    omega
  | move m rest ih =>
    simp only [fuse,commands,moves]
    have h := ih m
    rw [← commands_fused m rest] at h ⊢
    generalize rest.fuse = tail at *
    cases tail <;> simp only [install,moves,commands,leading,List.length_cons,List.length_nil] at * <;> omega

theorem cost (s : Schedule V W U Y) :
    s.fuse.moves ≤ s.moves ∧ s.fuse.moves ≤ (s.commands L).length + 1 := by
  have h := s.bound L
  have le : s.fuse.leading ≤ 1 := by cases s.fuse <;> simp [leading]
  omega

end Schedule
end Koto.Kernel.Layout
