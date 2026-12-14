import Proof.PortDirect
import Lean.Data.Json

namespace Koto.Port
open Sequence (Resource)

namespace Manifest

structure Input where
  name : String
  source : String
  bytes : ByteArray

/-- Resolve peers in manifest order, independently of the schedule. -/
def resolve (data : ByteArray) (inputs : List Input) : Except String (List (List Nat)) := do
  let some text := String.fromUTF8? data | throw "invalid UTF-8 in protocol manifest"
  let root ← Lean.Json.parse text
  unless (← root.getObjValAs? String "format") = "koto/link/1" do throw "expected koto/link/1"
  let rows := (← (← root.getObjVal? "roles").getArr?).toList
  let names := inputs.map Input.name
  unless rows.length = inputs.length ∧ names.Nodup do throw "protocol roster differs"
  (rows.zip inputs).mapM fun (row, input) => do
    unless (← row.getObjValAs? String "name") = input.name ∧
        (← row.getObjValAs? String "source") = input.source do
      throw s!"protocol participant differs at {input.name}"
    match row.getObjValD "peers" with
    | .null => return []
    | peers => (← peers.getArr?).toList.mapM fun peer => do
      let name ← peer.getStr?
      let some i := names.idxOf? name | throw s!"unknown protocol peer {name}"
      return i

def replay (expected : ByteArray) (inputs : List Input) (declared : List (List Nat))
    (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected a protocol manifest"
  let path := System.FilePath.mk file
  let actual ← IO.FS.readBinFile path
  unless actual == expected do throw <| IO.userError "protocol manifest bytes differ"
  unless (← IO.ofExcept (resolve actual inputs)) = declared do
    throw <| IO.userError "declared peers differ from the manifest"
  for input in inputs do
    let source := System.FilePath.mk input.source
    let source := if source.isAbsolute then source else (path.parent.getD ".") / source
    unless (← IO.FS.readBinFile source) == input.bytes do
      throw <| IO.userError s!"protocol input bytes differ at {source}"

end Manifest

/-- Slots are local to a participant. Token numbers survive all renamings. -/
structure Holding where
  site : Nat × Resource
  token : Nat
  deriving DecidableEq, Repr

structure Inventory where
  issued : Nat := 0
  held : List Holding := []
  deriving DecidableEq, Repr

def Inventory.unique (s : Inventory) : Bool :=
  decide (s.held.map Holding.token).Nodup && decide (s.held.map Holding.site).Nodup

def Inventory.add (s : Inventory) (site : Nat × Resource) : Inventory :=
  ⟨s.issued+1, ⟨site, s.issued+1⟩ :: s.held⟩

def inventory (ps : List Interface) : Inventory :=
  ps.zipIdx.foldl (fun s (p,i) => p.inputs.foldl (fun t r => t.add (i,r)) s) {}

def Inventory.read (s : Inventory) (i : Nat) : Option Resource → Option Nat
  | none => some 0
  | some r => (s.held.find? (·.site == (i,r))).map Holding.token

def Inventory.take (s : Inventory) (i : Nat) (r : Resource) : Inventory :=
  {s with held := s.held.filter (·.site != (i,r))}

/-- A beat records the token seen by each participant. Zero means that the
    action uses no slot. Transfer changes one location without allocating. -/
def record (s : Inventory) (b : Beat) : Option (Inventory × (Nat × Nat)) := do
  match b with
  | .localStep i (.acquire r) => return (s.add (i,r), s.issued+1, 0)
  | .localStep i (.release r) =>
    let x ← s.read i r
    return (s.take i r,x,0)
  | .localStep _ .close | .localStep _ (.ret ..) => return (s,0,0)
  | .exchange i j (.send _ _ a _) (.recv _ _ b) =>
    let x ← s.read i a
    let y ← s.read j b
    return (s,x,y)
  | .exchange i j (.delegate r) (.accept t) =>
    let x ← s.read i r
    let rest := s.take i r
    return ({rest with held := ⟨(j,t),x⟩ :: rest.held},x,x)
  | _ => none

def account (s : Inventory) : List Beat → Option (Inventory × List (Nat × Nat))
  | [] => if s.unique then some (s,[]) else none
  | b::bs => do
    guard s.unique
    let (next, a) ← record s b
    let (last, as) ← account next bs
    return (last,a::as)

theorem cut {s last pairs} (xs ys : List Beat)
    (h : account s (xs ++ ys) = some (last,pairs)) :
    ∃ mid left right, pairs = left ++ right ∧ account s xs = some (mid,left) ∧
      mid.unique ∧ account mid ys = some (last,right) := by
  induction xs generalizing s pairs with
  | nil =>
    have hu : s.unique := by
      cases ys <;> cases hs : s.unique <;> simp [account,hs,guard, failure] at h ⊢
    exact ⟨s,[],pairs,rfl,by simp [account,hu],hu,h⟩
  | cons b bs ih =>
    cases hs : s.unique with
    | false => simp [account,guard,hs,failure] at h
    | true =>
      cases hr : record s b with
      | none => simp [account,guard,hs,hr] at h
      | some val =>
        obtain ⟨next,a⟩ := val
        cases ht : account next (bs ++ ys) with
        | none => simp [account,guard,hs,hr,ht] at h
        | some val =>
          obtain ⟨final,tags⟩ := val
          simp [account,guard,hs,hr,ht] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨mid,left,right,eq,front,ok,back⟩ := ih ht
          exact ⟨mid,a::left,right,by simp [eq],by simp [account,hs,guard,hr,front],ok,back⟩

def settled (ps : List Interface) (bs : List Beat) (tokens : List (Nat × Nat)) : Bool :=
  match account (inventory ps) bs with
  | some (last,seen) => last.held.isEmpty && seen == tokens
  | none => false

theorem unique_prefix {ps xs ys tokens} (ok : settled ps (xs ++ ys) tokens) :
    ∃ mid left, account (inventory ps) xs = some (mid,left) ∧ mid.unique := by
  unfold settled at ok
  cases h : account (inventory ps) (xs ++ ys) with
  | none => simp [h] at ok
  | some value =>
    obtain ⟨_,_⟩ := value
    obtain ⟨mid,left,_,_,front,once,_⟩ := cut _ _ h
    exact ⟨mid,left,front,once⟩

/-- Partition a serial poll budget across independently serviced endpoints. -/
structure Service where
  loans : Lifetime.Loans
  initial : Cursor
  final : Cursor
  log : List Event
  budget : List Nat
  residual : List Nat
  aligned : remaining (erase initial) = budget.length
  observed : run loans initial log = some final
  paid : meter budget ((attempts log).map Prod.fst) = some residual

def spent (s : Service) := (attempts s.log).length
def allowance (s : Service) := charge s.budget

theorem joint_deadline (xs : List Service) :
    (xs.map spent).sum ≤ (xs.map allowance).sum ∧
    ((xs.map allowance).sum ≤ (xs.map spent).sum →
      ∀ s ∈ xs, remaining (erase s.final) = 0) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := deadline a.observed a.paid a.aligned
    have le : spent a ≤ allowance a := Nat.le_trans (Nat.le_add_right _ _) h.1
    simp only [List.map_cons,List.sum_cons]
    refine ⟨Nat.add_le_add le ih.1, fun reached s member => ?_⟩
    have := ih.1
    rcases List.mem_cons.mp member with rfl | sub
    · apply h.2
      change allowance s ≤ spent s
      omega
    · exact ih.2 (by omega) s sub

end Koto.Port
