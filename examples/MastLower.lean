import MastFold

/-! Compile a binary expression to point-to-point instructions. Each
fork lives on its leftmost leaf. An instruction stores only two sites.
The reverse scan can reuse the child register after the upward scan. -/
namespace Koto.MastLower
open MastFold

variable {A W : Type}

def edges : Shape A → List (A × A)
  | .leaf _ => []
  | .pair l r => edges l ++ edges r ++ [(host r,host l)]

def Unique : Shape A → Prop
  | .leaf _ => True
  | .pair l r => Unique l ∧ Unique r ∧ ∀ i, part i l → ¬ part i r

theorem inTree (t : Shape A) (i j) (mem : (i,j) ∈ edges t) :
    part i t ∧ part j t := by
  induction t with
  | leaf => simp [edges] at mem
  | pair l r il ir =>
    simp only [edges,List.mem_append,List.mem_singleton,Prod.mk.injEq] at mem
    rcases mem with (m|m)|⟨rfl,rfl⟩
    · exact ⟨.inl (il m).1,.inl (il m).2⟩
    · exact ⟨.inr (ir m).1,.inr (ir m).2⟩
    exact ⟨.inr (inside _),.inl (inside _)⟩

def nodes : Shape A → Nat
  | .leaf _ => 1
  | .pair l r => nodes l + nodes r

theorem size (t : Shape A) : (edges t).length + 1 = nodes t := by
  induction t with
  | leaf => rfl
  | pair _ _ il ir =>
    simp only [edges,nodes,List.length_append,List.length_cons,List.length_nil]
    omega

variable [DecidableEq A] [DecidableEq W] (want : W → Bool) (x : A → W)

def combine (c : A → Option W) (e : A × A) (i : A) :=
  if i = e.2 then merge (c e.2) (c e.1) else c i

def gather (t : Shape A) (c : A → Option W) := (edges t).foldl combine c

theorem untouched (t : Shape A) (c : A → Option W) (i) (no : ¬ part i t) :
    gather t c i = c i := by
  induction t generalizing c with
  | leaf => rfl
  | pair l r il ir =>
    have n : i ≠ host l := fun eq => no (.inl (eq.symm ▸ inside _))
    simp only [gather,edges,List.foldl_append,List.foldl_cons,List.foldl_nil,combine,n,ite_false]
    exact (ir _ (fun h => no (.inr h))).trans (il _ (fun h => no (.inl h)))

def At (t : Shape A) (c : A → Option W) := ∀ i, part i t → c i = tag want (x i)

theorem parent (t : Shape A) (u : Unique t) (c : A → Option W) (init : At want x t c) :
    gather t c (host t) = key want t x := by
  induction t generalizing c with
  | leaf i => exact init i rfl
  | pair l r il ir =>
    obtain ⟨ul,ur,sep⟩ := u
    have a := il ul c (fun i m => init i (.inl m))
    have b := ir ur (gather l c) (fun i m =>
      (untouched l _ i (fun h => sep i h m)).trans (init i (.inr m)))
    have e : gather (.pair l r) c (host l) =
        merge (gather r (gather l c) (host l)) (gather r (gather l c) (host r)) := by
      simp only [gather,edges,List.foldl_append,List.foldl_cons,List.foldl_nil,combine,ite_true]
    rw [host,e,untouched r _ _ (sep _ (inside l)),a,b]
    rfl


inductive Region : Shape A → A → A → Shape A → Prop where
  | root (l r) : Region (.pair l r) (host r) (host l) r
  | left {l r i j s} : Region l i j s → Region (.pair l r) i j s
  | right {l r i j s} : Region r i j s → Region (.pair l r) i j s

/-- Each child retains its complete subtree report in its original
register. Left children are co-located and need no return channel. -/
def Saved (t : Shape A) (c : A → Option W) :=
  ∀ i j, (i,j) ∈ edges t → ∃ r, Region t i j r ∧ part i r ∧ (∀ k, part k r → part k t) ∧ c i = key want r x

omit [DecidableEq A] [DecidableEq W] in
theorem away (t : Shape A) (u : Unique t) (i j) (m : (i,j) ∈ edges t) :
    i ≠ host t := by
  induction t with
  | leaf => simp [edges] at m
  | pair l r il _ =>
    simp only [edges,List.mem_append,List.mem_singleton,Prod.mk.injEq] at m
    obtain ⟨ul,_,sep⟩ := u
    rcases m with (m|m)|⟨rfl,rfl⟩
    · exact il ul m
    · exact fun eq => sep _ (inside l) (eq ▸ (inTree r _ _ m).1)
    exact fun eq => sep _ (inside l) (eq ▸ inside r)

theorem saved (t : Shape A) (u : Unique t) (c : A → Option W) (init : At want x t c) :
    Saved want x t (gather t c) := by
  induction t generalizing c with
  | leaf => simp [Saved,edges]
  | pair l r il ir =>
    intro i j m
    have n := away _ u i j m
    have e : gather (.pair l r) c i = gather r (gather l c) i := by
      rw [host] at n
      simp only [gather,edges,List.foldl_append,List.foldl_cons,List.foldl_nil,combine,n,ite_false]
    rw [e]
    obtain ⟨ul,ur,sep⟩ := u
    have b : At want x r (gather l c) := fun a mr =>
      (untouched l _ a (fun h => sep a h mr)).trans (init a (.inr mr))
    simp only [edges,List.mem_append,List.mem_singleton,Prod.mk.injEq] at m
    rcases m with (m|m)|⟨rfl,rfl⟩
    · obtain ⟨s,z,h,p,k⟩ := il ul c (fun a ma => init a (.inl ma)) i j m
      exact ⟨s,.left z,h,fun a ma => .inl (p a ma),(untouched r _ _ (sep i (p _ h))).trans k⟩
    · obtain ⟨s,z,h,p,k⟩ := ir ur _ b i j m
      exact ⟨s,.right z,h,fun a ma => .inr (p a ma),k⟩
    exact ⟨r,.root _ _,inside _,fun _ h => .inr h,parent want x r ur _ b⟩

end Koto.MastLower
