import PilotBudget

/-! The director learns the destination before the next private input.
The old row is erased on migration. Install by decoding the private rank
or by inferring the sole row from the destination. -/
namespace Koto.Pilot
open Mosaic
variable {S H : Type} {n k : Nat}

inductive Packet where
  | keep
  | inferOne
  | label (rank : Nat)
deriving DecidableEq

def pack (home dst : Fin k) (group : List Nat) (q : Nat) :=
  if home = dst then Packet.keep else
    if group.length ≤ 1 then .inferOne else .label (number q group)

def unpack (old : Nat) (group : List Nat) : Packet → Nat
  | .keep => old
  | .inferOne => group[0]?.getD 0
  | .label i => group[i]?.getD 0

theorem recover {group : List Nat} {q : Nat} (m : q ∈ group) (home d : Fin k) :
    unpack q group (pack home d group q) = q := by
  unfold pack
  split
  · rfl
  have h := readNumber m
  split
  next a =>
    have i := (List.getElem?_eq_some_iff.mp h).choose
    have e : number q group = 0 := by omega
    rw [e] at h
    simp only [unpack,h,Option.getD_some]
  simp only [unpack,h,Option.getD_some]

abbrev Record (k : Nat) := Mark k × Packet

def travel : Block Nat n → Tree k → Fin k → Nat → List (Fin n) → List (Record k)
  | [],_,_,_,_ => []
  | _::_,.halt,_,_,_ => []
  | _::_,.node _ _ _,_,_,[] => []
  | f::b,.node pick group more,home,q,a::w =>
    let d := pick q
    let p := pack home d (group d) q
    let cell := f (unpack q (group d) p) a
    (mark home d cell.1 (group d).length,p) ::
      travel b (more d cell.1) d cell.2 w

def results (log : List (Record k)) := log.map fun r => r.1.bit

def cost (fee : Price k) (t : Nat) (home : Fin k) (log : List (Record k)) :=
  bill fee t home (log.map Prod.fst)

def run (fee : Price k) (b : Block Nat n) (t : Nat) (home : Fin k)
    (xs : List Nat) (q : Nat) (w : List (Fin n)) :=
  travel b (solve fee b t home xs).tree home q w

variable {xs : List Nat} {home d : Fin k} {pick : Pick k}
  {f : Move Nat n} {b : Block Nat n} {v : Bool} {fee : Price k} {t : Nat}
  {q : Nat} {a : Fin n} {w : List (Fin n)}

def chosen (fee : Price k) (f : Move Nat n) (b : Block Nat n) (t : Nat)
    (home : Fin k) (xs : List Nat) (pick : Pick k) :=
  solve fee (f::b) t home xs = propose fee t home f xs (solve fee b (t+1)) pick

theorem selection (fee : Price k) (f : Move Nat n) (b : Block Nat n)
    (t : Nat) (home : Fin k) (xs : List Nat) :
    ∃ pick, chosen fee f b t home xs pick :=
  witness home xs (propose fee t home f xs (solve fee b (t+1)))

theorem headStep (h : chosen fee f b t home xs pick) (m : q ∈ xs) :
    run fee (f::b) t home xs q (a::w) =
      (mark home (pick q) (f q a).1 (pool xs pick (pick q)).length,
        pack home (pick q) (pool xs pick (pick q)) q) ::
      run fee b (t+1) (pick q) (after f xs pick (pick q) (f q a).1) (f q a).2 w := by
  unfold chosen at h
  have e : q ∈ pool xs pick (pick q) := inside.mpr ⟨m,rfl⟩
  rw [run,h]
  simp only [propose,travel,recover e,run]

theorem arrive (m : q ∈ xs) :
    (f q a).2 ∈ after f xs pick (pick q) (f q a).1 :=
  arrival.mpr ⟨q,m,rfl,a,rfl⟩

theorem executes (m : q ∈ xs) (w : List (Fin n)) :
    let out := run fee b t home xs q w
    results out = play b q w ∧ out.length = min b.length w.length ∧
      cost fee t home out ≤ (solve fee b t home xs).cost := by
  induction b generalizing q xs t home w with
  | nil => exact ⟨rfl,rfl,Nat.zero_le _⟩
  | cons f b ih =>
    obtain ⟨pick,h⟩ := selection fee f b t home xs
    cases w with
    | nil =>
      simp [run,show solve fee (f::b) t home xs = _ from h,propose,travel,
        results,cost,bill,play]
    | cons a w =>
      have mem := arrive (a:=a) (f:=f) (pick:=pick) m
      obtain ⟨eq,l,p⟩ := ih (t:=t+1) (home:=pick q) mem w
      have bound := charged (fee:=fee) (t:=t) (home:=home) (tail:=solve fee b (t+1))
        (List.ne_nil_of_mem mem)
      dsimp only
      rw [headStep h m]
      refine ⟨congrArg (List.cons (f q a).1) eq,?_,?_⟩
      · simp only [List.length_cons,l]
        omega
      rw [show solve fee (f::b) t home xs = _ from h]
      exact Nat.le_trans (Nat.add_le_add_left p _) bound

end Koto.Pilot
