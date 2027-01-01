import PilotBranch

/-! Backward induction over public information sets. Empty branches do
not contribute. The candidate is a whole prescription, chosen before the
private state selects its destination or the next request arrives. -/
namespace Koto.Pilot
open Mosaic
variable {S H : Type} {n k : Nat}

abbrev Price (k : Nat) := Nat → Fin k → Mark k → Nat

def Rising (fee : Price k) :=
  ∀ t s d v x y, x ≤ y → fee t s ⟨d,v,x⟩ ≤ fee t s ⟨d,v,y⟩

def bill (fee : Price k) : Nat → Fin k → List (Mark k) → Nat
  | _,_,[] => 0
  | t,s,m::ms => fee t s m + bill fee (t+1) m.dst ms

def within (fee : Price k) (t : Nat) (s : Fin k) (credit : Nat) : Goal k :=
  fun ms => bill fee t s ms ≤ credit

inductive Tree (k : Nat) where
  | halt
  | node (pick : Pick k) (group : Fin k → List Nat) (next : Fin k → Bool → Tree k)

structure Result (k : Nat) where
  cost : Nat
  tree : Tree k

def peak (score : S → Nat) : List S → Nat
  | [] => 0
  | x::xs => max (score x) (peak score xs)

theorem peak_le {score : S → Nat} {xs : List S} {r : Nat} :
    peak score xs ≤ r ↔ ∀ a, a ∈ xs → score a ≤ r := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih => simp [peak,Nat.max_le,ih]

def outcomes (k : Nat) :=
  (List.finRange k).flatMap fun d => [(d,false),(d,true)]

theorem outcome (d : Fin k) (v : Bool) : (d,v) ∈ outcomes k := by
  apply List.mem_flatMap.mpr
  exact ⟨d,List.mem_finRange _,by cases v <;> simp⟩

abbrev Tail (k : Nat) := Fin k → List Nat → Result k

def quote (fee : Price k) (t : Nat) (home : Fin k) (f : Move Nat n)
    (xs : List Nat) (tail : Tail k) (pick : Pick k) (e : Fin k × Bool) :=
  let ys := after f xs pick e.1 e.2
  if ys.isEmpty then 0 else
    fee t home (mark home e.1 e.2 (pool xs pick e.1).length) + (tail e.1 ys).cost

def propose (fee : Price k) (t : Nat) (home : Fin k) (f : Move Nat n)
    (xs : List Nat) (tail : Tail k) (pick : Pick k) : Result k :=
  ⟨peak (quote fee t home f xs tail pick) (outcomes k),
    .node pick (pool xs pick) (fun d v => (tail d (after f xs pick d v)).tree)⟩

def best (home : Fin k) (xs : List Nat) (p : Pick k → Result k) :=
  let stay := fun _ => home
  Lookout.chooseSite Result.cost (p stay) ((assignments home (List.finRange k) xs).map p)

def solve (fee : Price k) : Block Nat n → Nat → Tail k
  | [],_,_,_ => ⟨0,.halt⟩
  | f::b,t,home,xs => best home xs (propose fee t home f xs (solve fee b (t+1)))

theorem witness (home : Fin k) (xs : List Nat) (p : Pick k → Result k) :
    ∃ pick, best home xs p = p pick := by
  have h := (Lookout.choice Result.cost (p (fun _ => home))
    ((assignments home (List.finRange k) xs).map p)).1
  rcases List.mem_cons.mp h with a|m
  · exact ⟨_,a⟩
  obtain ⟨q,_,e⟩ := List.mem_map.mp m
  exact ⟨q,e.symm⟩

variable {xs : List Nat} {home d : Fin k} {pick : Pick k}
  {f : Move Nat n} {b : Block Nat n} {v : Bool} {fee : Price k} {t : Nat} {tail : Tail k}

theorem option (pick : Pick k) :
    (solve fee (f::b) t home xs).cost ≤
      (propose fee t home f xs (solve fee b (t+1)) pick).cost := by
  obtain ⟨g,h,same⟩ := lists home pick (values:=List.finRange k) (xs:=xs)
    (fun i _ => List.mem_finRange _)
  let p := propose fee t home f xs (solve fee b (t+1))
  have eq : (p g).cost = (p pick).cost := by
    apply congrArg (fun score => peak score (outcomes k))
    funext e
    simp only [quote,sameAfter same,samePool same]
  apply Nat.le_trans _ (Nat.le_of_eq eq)
  exact (Lookout.choice Result.cost (p (fun _ => home))
    ((assignments home (List.finRange k) xs).map p)).2 (p g)
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g,h,rfl⟩))

theorem charged (h : after f xs pick d v ≠ []) :
    fee t home (mark home d v (pool xs pick d).length) +
      (tail d (after f xs pick d v)).cost ≤ (propose fee t home f xs tail pick).cost := by
  have a : peak (quote fee t home f xs tail pick) (outcomes k) ≤
      (propose fee t home f xs tail pick).cost := Nat.le_refl _
  simpa [quote,h] using peak_le.mp a _ (outcome d v)

end Koto.Pilot
