import BraidDecoder

/-! A finite search with a certificate of coverage. Search until no edge
leaves the visited set. The number of listed vertices bounds strict growth. -/
namespace Koto.Braid
variable {X Y : Type}

structure Cover (X : Type) where
  items : List X
  full : ∀ x, x ∈ items

def indices (n : Nat) : Cover (Fin n) := ⟨List.finRange n,List.mem_finRange⟩

def cross (d : Cover X) (e : Cover Y) : Cover (X × Y) :=
  ⟨d.items.flatMap fun x => e.items.map fun y => (x,y),
    fun p => List.mem_flatMap.mpr ⟨p.1,d.full _,List.mem_map.mpr ⟨p.2,e.full _,rfl⟩⟩⟩

inductive Arrives (adj : X → List X) (s : X) : X → Prop
  | start : Arrives adj s s
  | more {q r : X} : Arrives adj s q → r ∈ adj q → Arrives adj s r

variable [BEq X] [LawfulBEq X] {adj : X → List X} {s q : X}

def flood (adj : X → List X) : Nat → List X → List X
  | 0,xs => xs
  | n+1,xs =>
    match (xs.flatMap adj).find? (fun y => !(xs.contains y)) with
    | none => xs
    | some y => flood adj n (y::xs)

def search (d : Cover X) (adj : X → List X) (s : X) :=
  flood adj d.items.length [s]

theorem floodExact (d : Cover X) (n : Nat) (xs : List X) (seed : s ∈ xs)
    (valid : ∀ x, x ∈ xs → Arrives adj s x) (nd : xs.Nodup)
    (room : d.items.length < xs.length+n) :
    ∀ q, q ∈ flood adj n xs ↔ Arrives adj s q := by
  induction n generalizing xs with
  | zero =>
    have bound := nd.length_le_of_subset (fun x _ => d.full x)
    omega
  | succ n ih =>
    rw [flood]
    split
    next eq =>
      intro q
      refine ⟨valid q,?_⟩
      intro a
      induction a with
      | start => exact seed
      | @more x y _ e m =>
        have z := List.find?_eq_none.mp eq y (List.mem_flatMap.mpr ⟨x,m,e⟩)
        simpa using z
    next y eq =>
      have u : y ∉ xs := by simpa using List.find?_some eq
      obtain ⟨x,h,e⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some eq)
      apply ih (y::xs) (List.mem_cons_of_mem y seed) _
        (List.nodup_cons.mpr ⟨u,nd⟩) (by simp only [List.length_cons]; omega)
      intro r w
      rcases List.mem_cons.mp w with rfl|a
      · exact .more (valid _ h) e
      exact valid _ a

theorem searched {d : Cover X} :
    q ∈ search d adj s ↔ Arrives adj s q := by
  apply floodExact d _ _ List.mem_cons_self _ (by simp) (by simp)
  intro x h
  rw [List.mem_singleton.mp h]
  exact .start

end Koto.Braid
