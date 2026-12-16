import Proof.PortMessage

/- One decoder for two sources of messages. A fresh turn must derive a
   symbol locally. An earlier send has already chosen its wire number. -/
namespace Koto.Port.Cut.Handoff

structure Mixed (X : Type) where
  views : Views X
  pending : X → Option Nat

namespace Mixed
variable {X : Type} (p : Mixed X)

/-- Keep the domains of old symbols and new sender records disjoint, even
    if the two turns describe the very same protocol inputs. -/
def joint : Views X where
  stored x := match p.pending x with
    | some c => [0,c]
    | none => 1 :: p.views.stored x
  known := p.views.known
  target := p.views.target

def Fits (k : Nat) (f : X → Nat) := p.joint.Fits k f ∧ Column.Keeps p.pending f

theorem fits_iff (k : Nat) (f : X → Nat) :
    p.Fits k f ↔
      (∀ x, f x < k) ∧ Column.Keeps p.pending f ∧
      (∀ x y, p.pending x = none → p.pending y = none →
        p.views.stored x = p.views.stored y → f x = f y) ∧
      ∀ x y, p.views.known x = p.views.known y → f x = f y →
        p.views.target x = p.views.target y := by
  constructor
  · rintro ⟨⟨lim,locality,read⟩,keep⟩
    exact ⟨lim,keep,fun x y a b e => locality x y (by simp [joint,a,b,e]),read⟩
  · rintro ⟨lim,keep,send,read⟩
    refine ⟨⟨lim,?_,read⟩,keep⟩
    intro x y same
    cases a : p.pending x <;> cases b : p.pending y <;> simp [joint,a,b] at same
    · exact send x y a b same
    · exact (keep x _ a).trans (same.trans (keep y _ b).symm)

def Clash (x y : X) :=
  p.views.known x = p.views.known y ∧ p.views.target x ≠ p.views.target y ∧
    ((p.pending x = none ∧ p.pending y = none ∧ p.views.stored x = p.views.stored y) ∨
      ∃ c, p.pending x = some c ∧ p.pending y = some c)

theorem clash_iff (x y : X) : p.joint.Clash x y ↔ p.Clash x y := by
  cases a : p.pending x <;> cases b : p.pending y <;>
    simp [Views.Clash,joint,Clash,a,b] <;> grind

def extent : List X → Nat
  | [] => 0
  | x :: xs => max ((p.pending x).map (·+1) |>.getD 0) (extent xs)

theorem extent_iff (xs : List X) (k : Nat) :
    p.extent xs ≤ k ↔ ∀ x ∈ xs, ∀ c, p.pending x = some c → c < k := by
  induction xs with
  | nil => simp [extent]
  | cons x xs ih =>
    rw [extent,Nat.max_le,ih]
    cases e : p.pending x <;> simp [e,Nat.succ_le_iff]

def lower (xs : List X) := max (p.extent xs) (p.joint.lower xs)

theorem bound {xs : List X} {k f} (fit : p.Fits k f) : p.lower xs ≤ k := by
  apply Nat.max_le.mpr
  refine ⟨(p.extent_iff xs k).mpr ?_,p.joint.bound fit.1⟩
  intro x _ c hit
  rw [← fit.2 x c hit]
  exact fit.1.1 x

variable {xs : List X} (all : ∀ x, x ∈ xs)

/- Only fresh turns can require new information from the sender. -/
abbrev Fresh := {x : X // p.pending x = none}

def fresh (xs : List X) : List p.Fresh :=
  xs.filterMap fun x => if h : p.pending x = none then some ⟨x,h⟩ else none

include all in
theorem fresh_all (x : p.Fresh) : x ∈ p.fresh xs :=
  List.mem_filterMap.mpr ⟨x.val,all _,by simp [x.property]⟩

def current : Views p.Fresh where
  stored x := p.views.stored x.val
  known x := p.views.known x.val
  target x := p.views.target x.val

theorem current_works {k f} (fit : p.Fits k f) : p.current.Works (fun x => f x.val) :=
  let ok := (p.fits_iff k f).mp fit
  ⟨fun x y => ok.2.2.1 x y x.property y.property,fun x y => ok.2.2.2 x y⟩

/- Every pending row can consume at most one of the first xs.length
   numbers. The remaining numbers can name every fresh turn separately. -/
def free (xs : List X) :=
  let used := xs.filterMap p.pending
  (List.range xs.length).filter fun c => !(used.contains c)

private theorem room (xs : List X) : (p.fresh xs).length ≤ (p.free xs).length := by
  let used := xs.filterMap p.pending
  have sum : (p.fresh xs).length + used.length = xs.length := by
    unfold used fresh
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases e : p.pending x <;> simp [e] <;> omega
  let taken := fun c => used.contains c
  have count (ys : List Nat) :
      (ys.filter taken).length + (ys.filter fun c => !(taken c)).length = ys.length := by
    induction ys with
    | nil => rfl
    | cons y ys ih => cases e : taken y <;> simp [e] <;> omega
  have small : ((List.range xs.length).filter taken).length ≤ used.length := by
    apply List.Nodup.length_le_of_subset (List.nodup_range.filter taken)
    intro c hit
    simpa [taken] using (List.mem_filter.mp hit).2
  have h := count (List.range xs.length)
  rw [List.length_range] at h
  change (p.fresh xs).length ≤ ((List.range xs.length).filter fun c => !(taken c)).length
  omega

def assign (xs : List X) {Y : Type} [DecidableEq Y] (g : p.Fresh → Y) :=
  let labels := (p.fresh xs).map g
  let names := p.free xs
  fun x => if h : p.pending x = none then
      names[labels.idxOf (g ⟨x,h⟩)]?.getD 0
    else (p.pending x).getD 0

/- Any sufficient fresh code can retain its partition in the presence
   of old messages, provided the wire range can fit all rows. -/
include all in
theorem assign_spec (ok : p.joint.Works p.joint.stored)
    {k : Nat} (space : xs.length ≤ k) (old : p.extent xs ≤ k)
    {Y : Type} [DecidableEq Y] {g : p.Fresh → Y} (works : p.current.Works g) :
    p.Fits k (p.assign xs g) ∧
      ∀ x y : p.Fresh, p.assign xs g x = p.assign xs g y ↔ g x = g y := by
  let f := p.assign xs g
  let labels := (p.fresh xs).map g
  have hit (x : p.Fresh) : labels.idxOf (g x) < labels.length :=
    List.idxOf_lt_length_of_mem (List.mem_map_of_mem (p.fresh_all all x))
  have inRange (x : p.Fresh) : labels.idxOf (g x) < (p.free xs).length :=
    Nat.lt_of_lt_of_le (hit x) (by simpa [labels] using p.room xs)
  have fixed (x c) (e : p.pending x = some c) : f x = c := by simp [f,assign,e]
  have new (x : p.Fresh) : f x = (p.free xs)[labels.idxOf (g x)]'(inRange x) := by
    simp only [f,assign,dite_eq_left x.property]
    rw [List.getElem?_eq_getElem (inRange x)]
    rfl
  have available (x : p.Fresh) : f x < xs.length ∧ f x ∉ xs.filterMap p.pending := by
    have mem : f x ∈ p.free xs := new x ▸ List.getElem_mem _
    simpa [free] using mem
  have separate (x : p.Fresh) (y c) (e : p.pending y = some c) : f x ≠ f y := by
    rw [fixed y c e]
    intro same
    exact (available x).2 (List.mem_filterMap.mpr ⟨y,all y,same.symm ▸ e⟩)
  have exactCode (x y : p.Fresh) : f x = f y ↔ g x = g y := by
    have nd : (p.free xs).Nodup := List.nodup_range.filter _
    rw [new,new,nd.getElem_inj]
    constructor
    · intro eq
      have read (z : p.Fresh) : labels[labels.idxOf (g z)]? = some (g z) := by
        rw [List.getElem?_eq_getElem (hit z),List.getElem_idxOf]
      have h := read x
      rw [eq,read y] at h
      exact (Option.some.inj h).symm
    · exact congrArg labels.idxOf
  refine ⟨(p.fits_iff k f).mpr ⟨?_,fixed,?_,?_⟩,exactCode⟩
  · intro x
    cases e : p.pending x with
    | none => exact Nat.lt_of_lt_of_le (available ⟨x,e⟩).1 space
    | some c =>
      rw [fixed x c e]
      exact (p.extent_iff xs _).mp old x (all x) c e
  · intro x y a b same
    exact (exactCode ⟨x,a⟩ ⟨y,b⟩).mpr (works.1 _ _ same)
  · intro x y known same
    cases a : p.pending x <;> cases b : p.pending y
    · exact works.2 ⟨x,a⟩ ⟨y,b⟩ known ((exactCode _ _).mp same)
    · exact False.elim (separate ⟨x,a⟩ y _ b same)
    · exact False.elim (separate ⟨y,b⟩ x _ a same.symm)
    · have eq := (fixed x _ a).symm.trans (same.trans (fixed y _ b))
      exact ok.2 x y known (by simp [joint,a,b,eq])

include all in
theorem upper (ok : p.joint.Works p.joint.stored) {k : Nat}
    (space : xs.length ≤ k) (old : p.extent xs ≤ k) :
    p.Fits k (p.assign xs p.current.stored) := by
  apply (p.assign_spec all ok space old (g := p.current.stored) ?_).1
  refine ⟨fun _ _ => id,fun x y known same => ok.2 x y known ?_⟩
  change p.views.stored x = p.views.stored y at same
  simp [joint,x.property,y.property,same]

section Solver
variable [DecidableEq X]

def atSize (xs : List X) (k : Nat) :=
  Column.extend k p.joint.pair (fun _ => true) p.pending xs

include all in
theorem found {k f} (hit : p.atSize xs k = some f) : p.Fits k f := by
  obtain ⟨⟨lim,sep,_⟩,kept⟩ := Column.extend_sound _ _ _ all hit
  exact ⟨⟨lim,fun x y => (of_decide_eq_true (sep x y)).1,
    fun x y => (of_decide_eq_true (sep x y)).2⟩,kept⟩

include all in
theorem complete {k f} (fit : p.Fits k f) : (p.atSize xs k).isSome := by
  obtain ⟨⟨lim,locality,read⟩,kept⟩ := fit
  exact Column.extend_complete _ _ _ all
    ⟨lim,fun x y => decide_eq_true ⟨locality x y,read x y⟩,rfl⟩ kept

def solve (xs : List X) :=
  if (p.joint.collision xs).isSome then none
  else
    let lo := p.lower xs
    if xs.length ≤ lo then some (lo,p.assign xs p.current.stored)
    else Column.first (p.atSize xs) lo (xs.length + 1 - lo)

include all in
theorem minimum {k f} (yes : p.solve xs = some (k,f)) :
    p.Fits k f ∧ ∀ m g, p.Fits m g → k ≤ m := by
  simp only [solve] at yes
  split at yes
  · contradiction
  · rename_i clear
    have ok := (p.joint.collision_free all).mp (Option.not_isSome_iff_eq_none.mp clear)
    split at yes
    · rename_i room
      cases yes
      exact ⟨p.upper all ok room (Nat.le_max_left _ _),fun _ _ fit => p.bound fit⟩
    · have spec := Column.first_spec (p.atSize xs) p.Fits (p.found all) (p.complete all)
        (xs.length + 1 - p.lower xs) (p.lower xs)
      rw [yes] at spec
      exact ⟨spec.1,fun m g good => spec.2 m g (p.bound good) good⟩

include all in
theorem refusal : p.solve xs = none ↔ ∃ x y, p.Clash x y := by
  simp only [← p.clash_iff]
  constructor
  · intro no
    cases hit : p.joint.collision xs with
    | some pair => exact ⟨_,_,p.joint.collision_sound hit⟩
    | none =>
      have ok := (p.joint.collision_free all).mp hit
      have le : p.extent xs ≤ p.lower xs := Nat.le_max_left _ _
      simp [solve,hit] at no
      split at no
      · contradiction
      have fit := p.upper all ok (Nat.le_refl _) (by omega)
      have spec := Column.first_spec (p.atSize xs) p.Fits (p.found all) (p.complete all)
        (xs.length + 1 - p.lower xs) (p.lower xs)
      rw [no] at spec
      exact False.elim (spec _ _ (p.bound fit) (by omega) fit)
  · rintro ⟨x,y,h⟩
    cases e : p.solve xs with
    | none => rfl
    | some pair => exact False.elim (p.joint.impossible h _ (p.minimum all e).1.1.2)

end Solver
def least (xs : List X) (f : X → Nat) :=
  p.current.least (p.fresh xs) fun x => f x.val

include all in
theorem least_iff {k f} (fit : p.Fits k f) :
    p.least xs f ↔ p.current.Coarsest (fun x => f x.val) :=
  p.current.least_iff (p.fresh_all all) (p.current_works fit)

include all in
theorem least_on_wire {k f} (fit : p.Fits k f) :
    p.least xs f ↔ ∀ m h, p.Fits m h →
      ∀ x y : p.Fresh, h x = h y → f x = f y := by
  rw [p.least_iff all fit]
  constructor
  · exact fun small _ _ good => small Nat _ (p.current_works good)
  · intro minimal Y g works x y same
    have ok : p.joint.Works p.joint.stored :=
      ⟨fun _ _ => id,fun a b known eq => fit.1.2.2 a b known (fit.1.2.1 a b eq)⟩
    classical
    obtain ⟨valid,e⟩ := p.assign_spec all ok (Nat.le_max_left _ _) (Nat.le_max_right _ _) works
    exact minimal _ _ valid x y ((e x y).mpr same)

def sender (xs : List X) (f : X → Nat) :=
  p.current.sender (p.fresh xs) fun x => f x.val

def message (xs : List X) (f : X → Nat) (x : X) (stored : List Nat) :=
  match p.pending x with
  | some c => some c
  | none => (p.sender xs f).lookup stored

include all in
theorem message_eq {k f} (fit : p.Fits k f) (x : X) :
    p.message xs f x (p.views.stored x) = some (f x) := by
  unfold message
  cases h : p.pending x with
  | some c => rw [fit.2 x c h]
  | none =>
    exact (p.current.send_iff (p.fresh_all all) (p.current_works fit) ..).mpr
      ⟨⟨x,h⟩,rfl,rfl⟩

include all in
theorem pending_lookup {k f} (fit : p.Fits k f) (x c) (hit : p.pending x = some c) :
    (p.views.receiver xs f).lookup (p.views.known x,c) = some (p.views.target x) :=
  (p.joint.receive_iff all fit.1.2 ..).mpr ⟨x,rfl,fit.2 x c hit,rfl⟩

include all in
theorem deliver {k f} (fit : p.Fits k f) (x : X) :
    ((p.message xs f x (p.views.stored x)).bind fun c =>
      (p.views.receiver xs f).lookup (p.views.known x,c)) = some (p.views.target x) := by
  rw [p.message_eq all fit]
  exact (p.joint.receive_iff all fit.1.2 ..).mpr ⟨x,rfl,rfl,rfl⟩

end Mixed
end Koto.Port.Cut.Handoff
