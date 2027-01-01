import KeelSwitch

/-! Direct word arithmetic, placement, and the write phase.
The read phase uses the very same physical addresses. -/
namespace Koto.KeelStore
open KeelCode KeelCut KeelRead KeelTrace

variable {X : Type} {n w i j k : Nat}

def ring (w : Nat) : Steps (BitVec w) where
  delta _ a b := b - a
  advance _ a x := x + a
  retreat _ b x := b - x
  go _ := fun _ _ => BitVec.sub_add_cancel _ _
  back _ a b := by
    conv => lhs; lhs; rw [← BitVec.sub_add_cancel b a,BitVec.add_comm]
    exact BitVec.add_sub_cancel _ _

theorem finite (w : Nat) : FiniteWords (BitVec w) := by
  apply finiteWords ((List.range (2^w)).map (BitVec.ofNat w))
  · intro x
    exact List.mem_map.mpr ⟨x.toNat,List.mem_range.mpr x.isLt,by simp⟩
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  suffices ∀ xs : List Nat, xs.Nodup → (∀ x ∈ xs, x < 2^w) →
      xs.Pairwise (fun a b => BitVec.ofNat w a ≠ BitVec.ofNat w b) from
    this _ List.nodup_range fun _ e => List.mem_range.mp e
  intro xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro nd small
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    refine List.pairwise_cons.mpr ⟨?_,ih rest (fun _ m => small _ (List.mem_cons_of_mem _ m))⟩
    intro b m eq
    have e := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (small a (by simp)),
      Nat.mod_eq_of_lt (small b (by simp [m]))] at e
    exact out (e ▸ m)

theorem varies (w : Nat) : Varies (BitVec (w+1)) := by
  intro x
  by_cases e : x = 0
  · exact ⟨1,by simp [e]⟩
  exact ⟨0,e⟩

def home (n shift k : Nat) := (shift % n + (k-1)) % n

theorem inverse (shift : Nat) (lo : 0 < k) (hi : k ≤ n) :
    (n-shift%n + home n shift k)%n = k-1 := by
  have u := Nat.mod_lt shift (show 0 < n by omega)
  unfold home
  rw [Nat.add_mod_mod,← Nat.add_assoc,Nat.sub_add_cancel (by omega),Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega)]

theorem separate (shift : Nat) (a : 0 < j) (b : j ≤ n) (c : 0 < k) (e : k ≤ n)
    (eq : home n shift j = home n shift k) : j = k := by
  have r := inverse shift a b
  rw [eq,inverse shift c e] at r
  omega

/-- Installation may follow any writer order, over any prior image. -/
def write (loc : Nat → Nat) (data : World X) : List Nat → World X → World X
  | [], old => old
  | j::js, old => write loc data js (fun q => if q = loc j then data j else old q)

def Schedule (n : Nat) (xs : List Nat) :=
  xs.Nodup ∧ ∀ j, j ∈ xs ↔ 0 < j ∧ j ≤ n

theorem stored (shift : Nat) (data old : World X) (xs : List Nat)
    (range : ∀ l, l ∈ xs → 0 < l ∧ l ≤ n) (a : 0 < k) (b : k ≤ n) :
    write (home n shift) data xs old (home n shift k) =
      if k ∈ xs then data k else old (home n shift k) := by
  induction xs generalizing old with
  | nil => simp [write]
  | cons j xs ih =>
    rw [write,ih _ (fun _ m => range _ (List.mem_cons_of_mem _ m))]
    obtain ⟨l,r⟩ := range j (by simp)
    by_cases e : k = j
    · subst k; simp
    simp [e,show home n shift k ≠ home n shift j from fun h => e (separate shift a b l r h)]

theorem execute (p : Steps X) (q : Ask X) (s old : World X)
    (shift : Nat) (xs : List Nat) (sc : Schedule n xs) (le : i ≤ n) :
    let mem := write (home n shift) (word (publish p n) s) xs old
    let a := run (fun j => mem (home n shift j)) (build p n i q (s (i-1)) (s i))
    a.1 = probes n i (q (s n)) ∧ Answers n p.delta q s a.2 := by
  let mem := write (home n shift) (word (publish p n) s) xs old
  have e := replay (build p n i q (s (i-1)) (s i)) (word (publish p n) s)
      (fun j => mem (home n shift j)) (by
    intro j m
    obtain ⟨a,b⟩ := (implements p le q s).1 j m
    exact ((stored shift _ _ _ (fun l => (sc.2 l).mp) a b).trans
      (ite_eq_left ((sc.2 _).mpr ⟨a,b⟩))).symm)
  have h := derives p le q s
  unfold visits at h
  rw [e] at h
  exact h

theorem writes {xs : List Nat} (sc : Schedule n xs) : xs.length = n := by
  have q : (0::xs).Perm (List.range (n+1)) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨by simp [sc.2],sc.1⟩)
      List.nodup_range).mpr
    intro j
    simp only [List.mem_cons,sc.2,List.mem_range]
    omega
  simpa using q.length_eq

end Koto.KeelStore
