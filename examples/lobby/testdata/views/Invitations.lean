import Producers
import Notices

/-! Table three publishes before the revision is chosen. It may know
that the fourth invitation was used, but cannot inspect the fourth vote. -/
namespace Koto.Regions.Invitations
open Producers Notice
set_option maxHeartbeats 6000000

abbrev Policy := Fin 16
abbrev World := Bool × Pairing
abbrev Letter := Fin 4

def invited (p : Pairing) := p != 0
def input (x : World) := pairVote x.1 (invited x.2)
def eastVotes (x : World) := pairVote x.1 (vote 4 x.2)
def receipt (x : World) := if invited x.2 then some (vote 4 x.2) else none

def feed (m : Policy) : Feed World (Option Bool) where
  worlds := (choices m).flatMap fun p => [(false,p),(true,p)]
  final := receipt
  below a b := a.isNone || a == b
  refl a := by simp
  trans := by
    intro a b c left right
    simp only [Bool.or_eq_true,beq_iff_eq] at *
    rcases left with h|rfl
    · exact .inl h
    · exact right

theorem member (m : Policy) (x : World) : x ∈ (feed m).worlds ↔ x.2 ∈ choices m := by
  rcases x with ⟨_|_,p⟩ <;> simp [feed]

/-- The three east summaries are empty, mixed and full. -/
def rank (b : Votes) : Nat := if b == 3 then 2 else if b == 0 then 0 else 1

/-- One complete delivery can occur as a prefix of the other.
Two different delivered votes are incomparable. -/
def comparable (x y : World) :=
  (receipt x).isNone || (receipt y).isNone || receipt x == receipt y

private def third (i : Letter) : Letter := if i.val ≥ 2 then 1 else 0

private def count (i : Letter) : Letter :=
  if i = 3 then 2 else if i = 0 then 0 else 1

def needsRegistration (m : Policy) := m.val.testBit 0 && m.val.testBit 3

/-- Report only the third vote, the number of full tables, or both
local bits. The choice is fixed before either vote is known. -/
def encode (m : Policy) (i : Letter) : Letter :=
  if needsRegistration m then (if m = 9 then count i else i) else third i

def tag (m : Policy) (x : World) := encode m (input x)

private theorem fourth : ∀ p : Pairing, vote 4 p = (p == 3) := by decide

/-- Try the third vote, then combine it with the registration bit.
A collision only matters if one delivery can imitate the other and
some later request can distinguish their east summaries. -/
private def fits (m : Policy) (send : Letter → Letter) :=
  let xs := (feed m).worlds
  xs.all fun x => xs.all fun y =>
    !comparable x y || send (input x) != send (input y) || rank (eastVotes x) == rank (eastVotes y)

def synthesize (m : Policy) : Letter → Letter :=
  if fits m third then third else if fits m count then count else id

/-- The finite search specializes to two tests on the public rule.
Policy 1001 admits only an empty table or a full one. -/
theorem specialization :
    ∀ m : Policy, needsRegistration m = (!(fits m third)) ∧
      ∀ i, encode m i = synthesize m i := by
  simp only [synthesize,fits,feed,comparable,receipt,eastVotes,fourth]
  decide

#koto_audit specialization

private theorem consistent :
    ∀ (m : Policy) (t : Bool) (p : Pairing) (u : Bool) (q : Pairing),
      p ∈ choices m → q ∈ choices m → comparable (t,p) (u,q) = true →
      tag m (t,p) = tag m (u,q) → rank (eastVotes (t,p)) = rank (eastVotes (u,q)) := by
  simp only [comparable,receipt,eastVotes,fourth]
  decide

set_option synthInstance.maxSize 2048 in
/-- Every retained distinction has witnesses at indistinguishable
delivery prefixes. They can be different rosters from the original two. -/
private theorem conflict :
    ∀ (m : Policy) (t : Bool) (p : Pairing) (u : Bool) (q : Pairing),
      p ∈ choices m → q ∈ choices m → tag m (t,p) ≠ tag m (u,q) →
      ∃ i ∈ choices m, ∃ j ∈ choices m,
        invited i = invited p ∧ invited j = invited q ∧ comparable (t,i) (u,j) = true ∧
        rank (eastVotes (t,i)) ≠ rank (eastVotes (u,j)) := by
  simp only [comparable,receipt,eastVotes,fourth]
  decide

theorem separates (m : Policy) {f : Votes → Bool}
    (resp : ∀ a b, rank a = rank b → f a = f b) :
    Separates (feed m) (fun x => f (eastVotes x)) (tag m) := by
  rintro ⟨t,p⟩ hp ⟨u,q⟩ hq le eq
  apply resp
  apply consistent m t p u q ((member ..).mp hp) ((member ..).mp hq) _ eq
  change ((receipt (t,p)).isNone || receipt (t,p) == receipt (u,q)) = true at le
  simp only [comparable,Bool.or_eq_true] at *
  exact le.imp_left Or.inl

/-- One mandatory symbol must support every later question in a family.
Together the questions distinguish the three east summaries. -/
def Supports {T C : Type} (m : Policy) (query : C → Votes → Bool) (send : Letter → T) :=
  ∀ c, ∃ run, Safe (feed m) (fun x => query c (eastVotes x)) (fun x => send (input x)) run ∧
    Live (feed m) (fun x => query c (eastVotes x)) (fun x => send (input x)) run

theorem principal {T C : Type} [DecidableEq T] (m : Policy) (query : C → Votes → Bool)
    (complete : ∀ a b, (∀ c, query c a = query c b) ↔ rank a = rank b)
    (send : Letter → T) :
    Supports m query send ↔
      ∀ x ∈ (feed m).worlds, ∀ y ∈ (feed m).worlds,
        send (input x) = send (input y) → tag m x = tag m y := by
  simp only [Supports,solvable_iff]
  constructor
  · rintro works ⟨t,p⟩ hp ⟨u,q⟩ hq eq
    apply Decidable.byContradiction
    intro ne
    obtain ⟨i,hi,j,hj,ai,aj,ord,diff⟩ :=
      conflict m t p u q ((member ..).mp hp) ((member ..).mp hq) ne
    have same : send (input (t,i)) = send (input (u,j)) := by
      simpa only [input,ai,aj] using eq
    have left := (member m (t,i)).mpr hi
    have right := (member m (u,j)).mpr hj
    apply diff
    apply (complete ..).mp
    intro c
    simp only [comparable,Bool.or_eq_true] at ord
    rcases ord with (l|r)|pair
    · exact works c _ left _ right (by simp [feed,l]) same
    · exact (works c _ right _ left (by simp [feed,r]) same.symm).symm
    · exact works c _ left _ right (by simp [feed,pair]) same
  · rintro refines c ⟨t,p⟩ hp ⟨u,q⟩ hq le eq
    exact separates m (f := query c) (fun a b e => (complete a b).mpr e c)
      _ hp _ hq le (refines _ hp _ hq eq)

/-- Count only symbols with a legal producer. -/
theorem sizes : ∀ m : Policy, m ≠ 0 →
    ((feed m).worlds.map (tag m)).eraseDups.length =
      if needsRegistration m then (if m = 9 then 3 else 4) else 2 := by decide

theorem registration_iff {C : Type} (m : Policy) (query : C → Votes → Bool)
    (complete : ∀ a b, (∀ c, query c a = query c b) ↔ rank a = rank b) :
    Supports m query (fun i => decide (i.val ≥ 2)) ↔ needsRegistration m = false := by
  rw [principal m query complete]
  have witness : ∀ k : Policy, needsRegistration k = true →
      0 ∈ choices k ∧ 3 ∈ choices k ∧ tag k (false,0) ≠ tag k (false,3) := by decide
  constructor
  · intro h
    cases e : needsRegistration m with
    | false => rfl
    | true =>
      obtain ⟨a,b,ne⟩ := witness m e
      exact (ne (h _ ((member m (false,0)).mpr a) _ ((member m (false,3)).mpr b) rfl)).elim
  · intro no x _ y _ eq
    simp only [tag,encode,no,Bool.false_eq_true,ite_false,third]
    split <;> split <;> first | rfl | simp_all

#koto_audit principal
#koto_audit sizes
#koto_audit registration_iff

section
variable (m : Policy) (f : World → Bool)

/-- Two answers, indexed by the fourth vote. A known answer fills
both entries. The default only fills unreachable branches. -/
def plan (letter : Letter) (b : Bool) :=
  let observe := read (feed m) f (tag m) letter
  (observe none).getD ((observe (some b)).getD false)

variable (split : Separates (feed m) f (tag m)) {x : World} (hx : x ∈ (feed m).worlds)
include split hx

private theorem completed :
    read (feed m) f (tag m) (tag m x) (receipt x) = some (f x) := by
  apply (read_iff (feed m) f (tag m) hx ((feed m).refl _) _).mpr
  exact fun y hy eq le => (split _ hx _ hy le eq).symm

/-- A missing sender makes either index safe. Only a committed
reply can select between two different answers. -/
theorem branch (b : Bool) (valid : receipt x = none ∨ receipt x = some b) :
    plan m f (tag m x) b = f x := by
  have final := completed m f split hx
  unfold plan
  rcases valid with silent|active
  · rw [silent] at final
    simp [final]
  · rw [active] at final
    simp only [final,Option.getD_some]
    cases e : read (feed m) f (tag m) (tag m x) none with
    | none => rfl
    | some d => exact ((read_iff (feed m) f (tag m) hx (e := none) rfl d).mp e x hx rfl rfl).symm

theorem consult_iff :
    plan m f (tag m x) false = plan m f (tag m x) true ↔
      read (feed m) f (tag m) (tag m x) none = some (f x) := by
  constructor
  · intro same
    have value (y) (hy : y ∈ (feed m).worlds) (eq : tag m x = tag m y) :
        f y = plan m f (tag m x) false := by
      cases e : receipt y with
      | none => rw [eq,branch m f split hy false (.inl e)]
      | some b =>
        cases b
        · rw [eq,branch m f split hy false (.inr e)]
        · rw [same,eq,branch m f split hy true (.inr e)]
    apply (read_iff (feed m) f (tag m) hx (e := none) rfl _).mpr
    exact fun y hy eq _ => (value y hy eq).trans (value x hx rfl).symm
  · intro known
    simp [plan,known]

theorem wait_invited (wait : plan m f (tag m x) false ≠ plan m f (tag m x) true) :
    invited x.2 = true := by
  cases e : invited x.2 with
  | true => rfl
  | false =>
    have h : receipt x = none := by simp [receipt,e]
    exact (wait ((branch m f split hx false (.inl h)).trans
      (branch m f split hx true (.inl h)).symm)).elim
end

#koto_audit branch
#koto_audit consult_iff
#koto_audit wait_invited

private def bits {A : Type} (f : Bool → A) := #[f false, f true]

private theorem read_bit {A : Type} (f : Bool → A) (b : Bool) :
    (bits f)[b.toNat]? = some (f b) := by cases b <;> rfl

structure Table where
  registration : Bool
  letters : Array Nat
  rows : Array (Array (Array (Array Bool)))
  deriving Lean.ToJson

/-- The runtime receives two symbols and a request. No roster scan
or comparison of endpoint programs runs in a room. -/
def tables (ask : Bool → Fin 3 → World → Bool) : Array Table :=
  Array.ofFn fun m : Policy =>
    { registration := needsRegistration m
      letters := Array.ofFn fun i => (encode m i).val
      rows := bits fun c => Array.ofFn fun a : Fin 3 =>
        Array.ofFn fun t => bits (plan m (ask c a) t) }

def Table.emit (r : Table) (t used : Bool) : Option Nat :=
  r.letters[(pairVote t (r.registration && used)).val]?

def Table.lookup (r : Table) (c : Bool) (west letter : Nat) (b : Bool) : Option Bool := do
  let area ← r.rows[c.toNat]?
  let row ← area[west]?
  let cell ← row[letter]?
  cell[b.toNat]?

theorem compiled (ask : Bool → Fin 3 → World → Bool) (m : Policy) (x : World)
    (c : Bool) (a : Fin 3) :
    ∃ r, (tables ask)[m.val]? = some r ∧ r.registration = needsRegistration m ∧
      r.emit x.1 (invited x.2) = some (tag m x).val ∧
      ∀ b, r.lookup c a.val (tag m x).val b = some (plan m (ask c a) (tag m x) b) := by
  have ignore : ∀ (k : Policy) t i,
      encode k (pairVote t (needsRegistration k && i)) = encode k (pairVote t i) := by decide
  simp [tables,Table.emit,ignore,tag,input,Table.lookup,read_bit]
  exact ⟨rfl,rfl⟩

#koto_audit compiled

end Koto.Regions.Invitations
