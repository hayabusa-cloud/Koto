import Proof.PortCut

/-! Local ownership intervals and addressed transfers at asynchronous cuts. -/
namespace Koto.Port.Cut
open Lifetime.Causal

inductive Place where
  | held (role : Nat) (slot : Sequence.Resource)
  | transit (fromRole fromIndex toRole toIndex : Nat)
  deriving DecidableEq, Repr

structure Change where
  point : Occurrence Nat
  next : Option Place

/-- A token changes place only on acquisition, delegation, acceptance and
    release. A message can use it without changing its place. -/
def journey (ticket : Nat) (x : Counts Nat) : List (Beat × Nat × Nat) → List Change
  | [] => []
  | (.localStep i op,t,_)::rest =>
    let tail := journey ticket (if calls op = 1 then nextCount x i else x) rest
    if t != ticket then tail else
      match op with
      | .acquire r => ⟨⟨i,x i⟩,some (.held i r)⟩ :: tail
      | .release .. => ⟨⟨i,x i⟩,none⟩ :: tail
      | _ => tail
  | (.exchange i j a b,t,_)::rest =>
    let y := nextCount x i
    let tail := journey ticket (nextCount y j) rest
    match a,b with
    | .delegate _,.accept r =>
      if t = ticket then
        ⟨⟨i,x i⟩,some (.transit i (x i) j (y j))⟩ :: ⟨⟨j,y j⟩,some (.held j r)⟩ :: tail
      else tail
    | _,_ => tail

def before (g : Graph) (u v : Occurrence Nat) : Bool :=
  decide (u.lane = v.lane ∧ u.index < v.index ∨ (⟨v,u⟩ : Dependency Nat) ∈ g.edges)

def ordered (g : Graph) : List Change → Bool
  | a::b::xs => before g a.point b.point && ordered g (b::xs)
  | _ => true

/-- Inspect each interval independently. An interval contributes its
    location if its opening is visible and its closing is still absent.
    An out-of-order cut can therefore expose more than one claim. -/
def active (x : Counts Nat) : Option Place → List Change → List Place
  | loc, [] => loc.toList
  | loc, a::as =>
    if a.point.index < x a.point.lane then active x a.next as
    else loc.toList ++ active x none as

private theorem missed {g : Graph} {x : Counts Nat} (ok : Consistent g.edges x)
    {a : Change} {xs : List Change} (chain : ordered g (a::xs))
    (absent : ¬ a.point.index < x a.point.lane) : active x none (a::xs) = [] := by
  induction xs generalizing a with
  | nil => simp [active,absent]
  | cons b bs ih =>
    simp only [ordered, Bool.and_eq_true_iff, before, decide_eq_true_eq] at chain
    have late : ¬ b.point.index < x b.point.lane := by
      intro h
      apply absent
      rcases chain.1 with ⟨role,idx⟩ | edge
      · rw [role]
        exact Nat.lt_trans idx h
      · exact ok _ edge h
    rw [active, ite_eq_right absent, ih chain.2 late]
    rfl

/-- A path check on adjacent changes suffices for all independent cuts,
    including arbitrarily many changes of local slot name. -/
theorem exclusive {g : Graph} {x : Counts Nat} (ok : Consistent g.edges x)
    (initial : Option Place) {xs} (chain : ordered g xs) :
    (active x initial xs).length ≤ 1 := by
  induction xs generalizing initial with
  | nil => cases initial <;> simp [active]
  | cons a xs ih =>
    by_cases done : a.point.index < x a.point.lane
    · rw [active, ite_eq_left done]
      apply ih
      cases xs with
      | nil => rfl
      | cons b bs => exact (Bool.and_eq_true_iff.mp chain).2
    · have empty := missed ok chain done
      rw [active, ite_eq_right done] at empty ⊢
      simp at empty
      cases initial <;> simp [empty]

def issued (ps : List Interface) (bs : List Beat) : List Nat :=
  List.range' 1 ((inventory ps).issued + (bs.countP fun
    | .localStep _ (.acquire _) => true
    | _ => false))

def path (bs : List Beat) (ts : List (Nat × Nat)) (t : Nat) :=
  journey t (fun _ => 0) (bs.zip ts)

def initialPlace (ps : List Interface) (t : Nat) : Option Place :=
  ((inventory ps).held.find? (·.token == t)).map fun h => .held h.site.1 h.site.2

def orderedPaths (ps : List Interface) (bs : List Beat) (ts : List (Nat × Nat)) :=
  (issued ps bs).all fun t => ordered (graph bs) (path bs ts t)

def locations (ps : List Interface) (bs : List Beat) (ts : List (Nat × Nat))
    (xs : List Nat) (t : Nat) :=
  active (counts xs) (initialPlace ps t) (path bs ts t)

theorem exclusive_at_cut {ps bs ts} (paths : orderedPaths ps bs ts)
    {xs} (valid : closed (graph bs) xs) {t} (mem : t ∈ issued ps bs) :
    (locations ps bs ts xs t).length ≤ 1 :=
  exclusive ((closed_iff ..).mp valid).2 _ (List.all_eq_true.mp paths t mem)

def custody (ps : List Interface) (bs : List Beat) (ts : List (Nat × Nat)) (xs : List Nat) :=
  (issued ps bs).flatMap fun t => (locations ps bs ts xs t).map fun loc => (t,loc)

/-- A data send leaves its slot at the sender. Only delegation puts a
    ticket in the transport. Read the payload from the producer's log. -/
structure Delivery where
  edge : Dependency Nat
  rank : Option Nat
  ticket : Nat
  deriving DecidableEq, Repr

def deliveries (bs : List Beat) (rows : List Row) : Option (List Delivery) :=
  (outstanding bs (positions rows)).mapM fun d => do
    let sender ← rows[d.requires.lane]?
    let (m,v) ← sender.entries[d.requires.index]?
    return ⟨d,v,if m.op = "delegate" then m.ticket else 0⟩

def reported (rows : List Row) (flight : List Delivery) (held : List Holding) : Prop :=
  (held.map Holding.site).Perm (rows.zipIdx.flatMap fun (r,i) =>
    r.service.final.held.map fun slot => (i,slot)) ∧
  (held.map Holding.token ++ ((flight.map Delivery.ticket).filter (· != 0))).Nodup

def places (held : List Holding) (flight : List Delivery) : List (Nat × Place) :=
  (held.map fun h => (h.token,.held h.site.1 h.site.2)) ++
    (flight.filterMap fun d => if d.ticket = 0 then none else
      some (d.ticket,.transit d.edge.requires.lane d.edge.requires.index d.edge.event.lane d.edge.event.index))

end Koto.Port.Cut
