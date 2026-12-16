import Proof.PortSearch
import Proof.PortUpdates

/-! One intact message between workers with different retained views.
    The sender cannot consult the original inputs. The receiver knows
    its own view, the codebook and the message. -/

namespace Koto.Port.Cut.Handoff

structure Views (X : Type) where
  stored : X → List Nat
  known : X → List Nat
  target : X → List Nat

namespace Views

variable {X R : Type} (v : Views X)

/-- A function on turns represents an actual message only if it factors
    through the sender's surviving record. -/
def Works (f : X → R) :=
  (∀ x y, v.stored x = v.stored y → f x = f y) ∧
  ∀ x y, v.known x = v.known y → f x = f y → v.target x = v.target y

def Fits (n : Nat) (f : X → Nat) := (∀ x, f x < n) ∧ v.Works f

def Clash (x y : X) := v.stored x = v.stored y ∧ v.known x = v.known y ∧
  v.target x ≠ v.target y

def pairs (xs : List X) := xs.flatMap fun x => xs.map (x,·)

def collision (xs : List X) :=
  (pairs xs).find? fun (x,y) =>
    v.stored x == v.stored y && v.known x == v.known y && v.target x != v.target y

theorem impossible {x y} (h : v.Clash x y) (f : X → R) : ¬ v.Works f :=
  fun ok => h.2.2 (ok.2 x y h.2.1 (ok.1 x y h.1))

theorem collision_sound {xs : List X} {x y} (hit : v.collision xs = some (x,y)) :
    v.Clash x y := by
  have yes := List.find?_some hit
  simpa [Clash,and_assoc] using yes

variable {xs : List X} (all : ∀ x, x ∈ xs)

include all in
theorem collision_free :
    v.collision xs = none ↔ v.Works v.stored := by
  constructor
  · intro no
    refine ⟨fun _ _ => id,fun x y known stored => ?_⟩
    have mem : (x,y) ∈ pairs xs := by simp [pairs,all]
    have bad := List.find?_eq_none.mp no (x,y) mem
    simpa [known,stored] using bad
  · intro ok
    cases h : v.collision xs with
    | none => rfl
    | some p => exact False.elim (v.impossible (v.collision_sound h) _ ok)

def lower (xs : List X) := Update.width v.known v.target xs

theorem bound {n f} (ok : v.Fits n f) : v.lower xs ≤ n :=
  Update.lower v.known v.target (fun x => ⟨f x,ok.1 x⟩)
    (fun x y eq same => ok.2.2 x y eq (congrArg Fin.val same))

def pair (x y : X) (a b : Nat) :=
  decide ((v.stored x = v.stored y → a = b) ∧
    (v.known x = v.known y → a = b → v.target x = v.target y))

section Solver
variable [DecidableEq X]

def atSize (xs : List X) (size : Nat) :=
  Column.search size v.pair (fun _ => true) xs

include all in
theorem found {n f} (yes : v.atSize xs n = some f) : v.Fits n f := by
  obtain ⟨limit,sep,_⟩ := Column.sound _ _ _ all yes
  exact ⟨limit,fun x y => (of_decide_eq_true (sep x y)).1,
    fun x y => (of_decide_eq_true (sep x y)).2⟩

include all in
theorem complete {n f} (ok : v.Fits n f) : (v.atSize xs n).isSome := by
  exact Column.complete _ _ _ all (f := f)
    ⟨ok.1,fun x y => decide_eq_true ⟨ok.2.1 x y,ok.2.2 x y⟩,rfl⟩

def solve (xs : List X) :=
  if (v.collision xs).isSome then none
  else Column.first (v.atSize xs) (v.lower xs) (xs.length + 1 - v.lower xs)

include all in
theorem minimum {k f} (yes : v.solve xs = some (k,f)) :
    v.Fits k f ∧ ∀ m g, v.Fits m g → k ≤ m := by
  unfold solve at yes
  split at yes
  · contradiction
  · have h := Column.first_spec (v.atSize xs) v.Fits (v.found all) (v.complete all)
        (xs.length + 1 - v.lower xs) (v.lower xs)
    rw [yes] at h
    exact ⟨h.1,fun m g ok => h.2 m g (v.bound ok) ok⟩

/- Sending the sender's own class always suffices in the absence of a
    collision. This bounds the exact search without an external budget. -/
omit [DecidableEq X] in
include all in
private theorem upper (ok : v.Works v.stored) :
    ∃ f, v.Fits xs.length f := by
  let labels := xs.map v.stored
  let f (x : X) := labels.idxOf (v.stored x)
  have hit (x) : f x < labels.length :=
    List.idxOf_lt_length_of_mem (List.mem_map_of_mem (all x))
  have get (x) : labels[f x]? = some (v.stored x) := by
    rw [List.getElem?_eq_getElem (hit x)]
    exact congrArg some (List.getElem_idxOf _)
  refine ⟨f,fun x => by simpa [labels] using hit x,
    fun x y eq => by simp [f,eq],fun x y known eq => ok.2 x y known ?_⟩
  have same := get x
  rw [eq,get y] at same
  exact (Option.some.inj same).symm

include all in
theorem refusal : v.solve xs = none ↔ ∃ x y, v.Clash x y := by
  constructor
  · intro no
    cases h : v.collision xs with
    | some pair => exact ⟨_,_,v.collision_sound h⟩
    | none =>
      obtain ⟨f,good⟩ := v.upper all ((v.collision_free all).mp h)
      have le : v.lower xs ≤ xs.length := v.bound good
      simp [solve,h] at no
      have bad := Column.first_spec (v.atSize xs) v.Fits (v.found all) (v.complete all)
        (xs.length + 1 - v.lower xs) (v.lower xs)
      rw [no] at bad
      exact False.elim (bad _ f le (by omega) good)
  · rintro ⟨x,y,h⟩
    cases e : v.solve xs with
    | none => rfl
    | some pair => exact False.elim (v.impossible h _ (v.minimum all e).1.2)

end Solver

/-- Must any correct code distinguish these two sender records?
    The turns witnessing the conflict may be different representatives. -/
def edge (xs : List X) (x y : X) := xs.any fun a =>
  v.stored a == v.stored x && xs.any fun b =>
    v.stored b == v.stored y && v.known a == v.known b && v.target a != v.target b

def least (xs : List X) (f : X → Nat) :=
  xs.all fun x => xs.all fun y => f x == f y || v.edge xs x y

def Coarsest (f : X → R) :=
  ∀ (Y : Type) (g : X → Y), v.Works g → ∀ x y, g x = g y → f x = f y

include all in
private theorem edge_iff (x y) :
    v.edge xs x y ↔ ∃ a b, v.stored a = v.stored x ∧ v.stored b = v.stored y ∧
      v.known a = v.known b ∧ v.target a ≠ v.target b := by
  simp [edge,all]
  grind

/- Without an edge a code may identify the two records and keep
    every other record distinct. No alphabet bound is assumed here. -/
include all in
theorem least_iff {f} (works : v.Works f) : v.least xs f ↔ v.Coarsest f := by
  simp only [least,List.all_eq_true,all,true_implies,Bool.or_eq_true,beq_iff_eq,
    v.edge_iff all]
  constructor
  · intro necessary Y g ok x y same
    rcases necessary x y with hit | ⟨a,b,ax,by',known,diff⟩
    · exact hit
    · exact False.elim (diff (ok.2 a b known
        ((ok.1 a x ax).trans (same.trans (ok.1 b y by').symm))))
  · intro small x y
    by_cases miss : ∃ a b, v.stored a = v.stored x ∧ v.stored b = v.stored y ∧
        v.known a = v.known b ∧ v.target a ≠ v.target b
    · exact Or.inr miss
    left
    let join (u : X) := if v.stored u = v.stored x then v.stored y else v.stored u
    have ok : v.Works join := by
      refine ⟨fun a b eq => by simp [join,eq],?_⟩
      intro a b known same
      have det (a b) (h : v.known a = v.known b) (eq : v.stored a = v.stored b) :=
        works.2 a b h (works.1 a b eq)
      have cross (a b) (ax : v.stored a = v.stored x) (b_y : v.stored b = v.stored y)
          (h : v.known a = v.known b) : v.target a = v.target b :=
        Classical.byContradiction fun ne => miss ⟨a,b,ax,b_y,h,ne⟩
      unfold join at same
      split at same <;> split at same <;> grind
    exact small _ join ok x y (by simp [join])

section Delivery

/-- Each sender or receiver key occurs at most once in the output. -/
def sender (xs : List X) (f : X → Nat) :=
  (xs.map fun x => (v.stored x,f x)).eraseDups

def receiver (xs : List X) (f : X → Nat) :=
  (xs.map fun x => ((v.known x,f x),v.target x)).eraseDups

theorem lookup_iff {A B : Type} [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B]
    (key : X → A) (val : X → B)
    (unique : ∀ x y, key x = key y → val x = val y) (xs : List X) (a b) :
    (xs.map fun x => (key x,val x)).eraseDups.lookup a = some b ↔
      ∃ x ∈ xs, key x = a ∧ val x = b := by
  let rows := (xs.map fun x => (key x,val x)).eraseDups
  have mem (a b) : (a,b) ∈ rows ↔ ∃ x ∈ xs, key x = a ∧ val x = b := by simp [rows]
  rw [← mem]
  change rows.lookup a = some b ↔ _
  constructor
  · intro h
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp h
    simp [eq]
  · intro h
    have someRow : ∀ l : List (A × B), (a,b) ∈ l →
        ∃ c, (a,c) ∈ l ∧ l.lookup a = some c := by
      intro l
      induction l with
      | nil => simp
      | cons head tail ih =>
        rcases head with ⟨a',b'⟩
        classical
        by_cases eq : a = a'
        · subst a'
          exact fun _ => ⟨b',by simp,by simp [List.lookup]⟩
        · intro hit
          obtain ⟨c,m,yes⟩ := ih (by simpa [eq] using hit)
          exact ⟨c,List.mem_cons_of_mem _ m,by simp [List.lookup,show (a == a') = false by simpa using eq,yes]⟩
    obtain ⟨c,m,yes⟩ := someRow rows h
    obtain ⟨x,_,e,rfl⟩ := (mem _ _).mp m
    obtain ⟨y,_,e',rfl⟩ := (mem _ _).mp h
    rw [yes,unique x y (e.trans e'.symm)]

include all in
theorem send_iff {f : X → Nat} (ok : v.Works f) (s symbol) :
    (v.sender xs f).lookup s = some symbol ↔ ∃ x, v.stored x = s ∧ f x = symbol := by
  simpa only [sender,all,true_and] using lookup_iff v.stored f ok.1 xs s symbol

include all in
theorem receive_iff {f : X → Nat} (ok : v.Works f) (a symbol answer) :
    (v.receiver xs f).lookup (a,symbol) = some answer ↔
      ∃ x, v.known x = a ∧ f x = symbol ∧ v.target x = answer := by
  simpa only [receiver,all,true_and,Prod.mk.injEq,and_assoc] using
    lookup_iff (fun x => (v.known x,f x)) v.target
      (fun x y eq => ok.2 x y (congrArg Prod.fst eq) (congrArg Prod.snd eq)) xs (a,symbol) answer

include all in
theorem deliver {f : X → Nat} (ok : v.Works f) (x) :
    ((v.sender xs f).lookup (v.stored x)).bind
      (fun msg => (v.receiver xs f).lookup (v.known x,msg)) = some (v.target x) := by
  rw [(v.send_iff all ok _ _).mpr ⟨x,rfl,rfl⟩, Option.bind_some]
  exact (v.receive_iff all ok ..).mpr ⟨x,rfl,rfl,rfl⟩

end Delivery

/- If a least informative message exists at all, every minimum-size
    solution induces that same partition of turns. Otherwise no choice
    of alphabet, even an infinite one, gives a least message. -/
include all in
theorem exists_least [DecidableEq X] {k f} (found : v.solve xs = some (k,f)) :
    v.least xs f ↔ ∃ (Y : Type) (g : X → Y), v.Works g ∧ v.Coarsest g := by
  obtain ⟨⟨limit,ok⟩,minimal⟩ := v.minimum all found
  rw [v.least_iff all ok]
  refine ⟨fun h => ⟨Nat,f,ok,h⟩,?_⟩
  rintro ⟨Y,g,good,small⟩ Z h valid x y eq
  have factors := small Nat f ok
  have merge (a b) (same : g a = g b) (lt : f a < f b) : False := by
    let drop (i : Nat) := if i = f b then f a else if i < f b then i else i-1
    have fits : v.Fits (k-1) (fun t => drop (f t)) := by
      refine ⟨?_,fun u w hit => congrArg drop (ok.1 u w hit),?_⟩
      · intro t
        have := limit t
        have := limit b
        unfold drop
        grind
      · intro u w known tied
        apply good.2 u w known
        have e : f u = f w ∨ f u = f a ∧ f w = f b ∨ f u = f b ∧ f w = f a := by
          dsimp [drop] at tied
          grind
        rcases e with direct | ⟨ua,wb⟩ | ⟨ub,wa⟩
        · exact factors u w direct
        · exact (factors u a ua).trans (same.trans (factors w b wb).symm)
        · exact (factors u b ub).trans (same.symm.trans (factors w a wa).symm)
    have := minimal _ _ fits
    have := limit b
    omega
  have same := small Z h valid x y eq
  exact Nat.le_antisymm (Nat.le_of_not_lt (merge y x same.symm)) (Nat.le_of_not_lt (merge x y same))

end Views
end Koto.Port.Cut.Handoff
