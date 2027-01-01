import Proof.ObserverSearch

/-! A shared item can be taken once each round. Which observation
    patterns implement the rule without additional communication? -/
namespace Koto.Observation.Round
variable {I P : Type}

/-- none ends the round. A successful claim identifies the player.
    In a strict round a claim must precede the end. -/
def play (strict : Bool) : Machine (Option P) (Option P) where
  silent _ _ := False
  act x e y := y = e ∧ match e with
    | none => strict = false ∨ x ≠ none
    | some _ => x = none

/-- Every site sees the end. A site sees a claim only if it watches
    that player. It learns no other site's state or the player's name. -/
def read (watch : I → P → Bool) : Views (Option P) (fun _ : I => Bool)
  | _, none => some false
  | i, some p => if watch i p then some true else none

def Intersect (watch : I → P → Bool) :=
  ∀ p q, ∃ i, watch i p = true ∧ watch i q = true

def Common (watch : I → P → Bool) := ∃ i, ∀ p, watch i p = true

def Condition (strict : Bool) (watch : I → P → Bool) :=
  Intersect watch ∧ (strict = true → Common watch)

variable {watch : I → P → Bool} {strict : Bool} {Y : I → Type} {k : Nat}

private theorem ends {es : List (Option P)}
    (run : Cut (play strict) none es x) :
    x = es.getLast?.join := by
  induction run with
  | start => rfl
  | silent _ step => exact False.elim step
  | event _ step => simpa using step.1

private theorem first (p : P) : Admits (play strict) none [some p] :=
  ⟨some p,Cut.event .start ⟨rfl,rfl⟩⟩

private theorem stop (p : P) : Admits (play strict) none [some p,none] := by
  have one : Cut (play strict) none [some p] (some p) := .event .start ⟨rfl,rfl⟩
  exact ⟨none,one.event (e := none) ⟨rfl,.inr (by simp)⟩⟩

/-- Any correct local tables must provide a site that can refuse a
    second claim. Refusing an empty round requires a stronger test. -/
theorem necessary (impl : Distributed (play strict) none (read watch) Y k) :
    Condition strict watch := by
  obtain ⟨_,name,plan⟩ := distributed_iff.mp impl
  constructor
  · intro p q
    apply Classical.byContradiction
    intro apart
    have bad : Admits (play strict) none ([some p] ++ [some q]) := by
      apply plan.exclude (first p)
      intro i
      cases hq : watch i q with
      | false =>
        rw [show read watch i (some q) = none by simp [read,hq]]
        exact ⟨_,rfl⟩
      | true =>
        have hp : watch i p = false := by
          cases test : watch i p
          · rfl
          · exact False.elim (apart ⟨i,test,hq⟩)
        have eq := plan.hidden (es := []) (e := some p) (i := i) (first p) (by simp [read,hp])
        rw [← show name [] i = name [some p] i from eq]
        exact ⟨_,plan.coding.follow (es := []) (e := some q) (first q) i⟩
    obtain ⟨_,cut⟩ := bad
    obtain ⟨_,_,pre,act⟩ := cut.last
    exact (show some p ≠ (none : Option P) by simp)
      ((show _ = some p from ends pre).symm.trans act.2)
  · intro must
    apply Classical.byContradiction
    intro no
    have bad : Admits (play (P := P) strict) none ([] ++ [none]) := by
      apply plan.exclude ⟨_,.start⟩
      intro i
      have absent : ∃ p, watch i p = false := by
        apply Classical.byContradiction
        intro all
        apply no
        refine ⟨i,?_⟩
        intro p
        cases test : watch i p
        · exact False.elim (all ⟨p,test⟩)
        · rfl
      obtain ⟨p,hp⟩ := absent
      have eq := plan.hidden (es := []) (e := some p) (i := i) (first p) (by simp [read,hp])
      rw [eq]
      exact ⟨_,plan.coding.follow (es := [some p]) (e := none) (stop p) i⟩
    obtain ⟨_,cut⟩ := bad
    obtain ⟨_,_,pre,act⟩ := cut.last
    exact act.2.elim (by simp [must]) (fun ne => ne (ends pre))

def bits (watch : I → P → Bool) (x : Option P) (i : I) :=
  match x with
  | none => false
  | some p => watch i p

/-- A bit records whether this site observed a claim this round. -/
def monitor (strict : Bool) (watch : I → P → Bool) :
    Family (fun _ : I => Bool) (fun _ => Bool) :=
  fun i x e y => y = e ∧ if e then x = false
    else strict = true → (∀ p, watch i p = true) → x = true

private theorem emit (step : (play strict).act x e y) :
    together (read watch) (monitor strict watch) (bits watch x) e (bits watch y) := by
  obtain ⟨rfl,ok⟩ := step
  intro i
  cases y with
  | none =>
    refine ⟨rfl,?_⟩
    change strict = true → (∀ p, watch i p = true) → bits watch x i = true
    intro required all
    cases x with
    | none => simp [required] at ok
    | some p => exact all p
  | some p =>
    cases (show x = none from ok)
    cases h : watch i p <;> simp [read,Optional,bits,monitor,h]

private theorem reflect (allowed : Condition strict watch)
    (step : together (read watch) (monitor strict watch) (bits watch x) e v) :
    (play strict).act x e e := by
  refine ⟨rfl,?_⟩
  cases e with
  | none =>
    by_cases need : strict = true
    · right
      intro eq
      subst x
      obtain ⟨i,all⟩ := allowed.2 need
      have seen := step i
      simp [read,Optional,monitor,bits,need,all] at seen
    · left
      exact Bool.eq_false_iff.mpr need
  | some q =>
    cases x with
    | none => rfl
    | some p =>
      obtain ⟨i,hp,hq⟩ := allowed.1 p q
      have seen := step i
      simp [read,Optional,monitor,bits,hp,hq] at seen

theorem ranked (allowed : Condition strict watch) (k : Nat) :
    Ranked (play strict) (together (read watch) (monitor strict watch))
      (fun x y n => y = bits watch x ∧ n = 0) k := by
  have det (i) : Deterministic (monitor strict watch i) := fun _ _ _ _ a b => a.1.trans b.1.symm
  constructor
  · rintro _ _ _ ⟨_,rfl⟩; exact Nat.zero_le _
  · intro _ _ _ _ _ step; exact False.elim step
  · rintro _ _ _ ⟨_,impossible⟩; contradiction
  · rintro _ _ _ _ _ ⟨rfl,rfl⟩ step
    exact ⟨_,0,emit step,rfl,rfl⟩
  · rintro _ _ e _ ⟨rfl,_⟩ step
    have move := reflect allowed step
    exact ⟨e,0,move,together_deterministic det step (emit move),rfl⟩

theorem sufficient (allowed : Condition strict watch) (k : Nat) :
    Distributed (play strict) none (read watch) (fun _ => Bool) k :=
  ⟨_,bits watch none,_,0,fun _ _ _ _ _ a b => a.1.trans b.1.symm,ranked allowed k,rfl,rfl⟩

theorem skippable :
    (∃ Y k, Distributed (play false) none (read watch) Y k) ↔ Intersect watch :=
  ⟨fun ⟨_,_,impl⟩ => (necessary impl).1,
   fun overlap => ⟨_,0,sufficient ⟨overlap,by simp⟩ 0⟩⟩

theorem mandatory :
    (∃ Y k, Distributed (play true) none (read watch) Y k) ↔ Common watch := by
  refine ⟨fun ⟨_,_,impl⟩ => (necessary impl).2 rfl,?_⟩
  rintro ⟨i,all⟩
  exact ⟨_,0,sufficient ⟨fun p q => ⟨i,all p,all q⟩,fun _ => ⟨i,all⟩⟩ 0⟩

/-! The specialized compiler tests the observation pattern directly.
    It emits one bit of state per site, initially false. -/
open Koto.OpenHandler.Discard.Recursive (Domain)
open Search (LocalTables edges)

def compile (sites : Domain I) (players : Domain P) (strict : Bool) (watch : I → P → Bool) :
    Option (LocalTables (fun _ : I => Bool) (fun _ => Bool)) :=
  let ps := players.enumerate ()
  let is := sites.enumerate ()
  let common := fun i => ps.all (watch i)
  let ok := if strict then is.any common
    else ps.all fun p => ps.all fun q => is.any fun i => watch i p && watch i q
  if ok then
    some fun i =>
      let required := strict && common i
      fun used take =>
        if take then (if used then none else some true)
        else if required && !used then none else some false
  else none

theorem compile_iff (sites : Domain I) (players : Domain P) :
    (compile sites players strict watch).isSome = true ↔
      ∃ Y k, Distributed (play strict) none (read watch) Y k := by
  cases strict with
  | true =>
    rw [mandatory]
    simp [compile,Common,List.any_eq_true,List.all_eq_true,sites.mem,players.mem]
  | false =>
    rw [skippable]
    simp [compile,Intersect,List.any_eq_true,List.all_eq_true,sites.mem,players.mem]

theorem compiles {sites : Domain I} {players : Domain P}
    (ok : compile sites players strict watch = some ops) :
    edges ops = monitor strict watch := by
  unfold compile at ok
  dsimp only at ok
  split at ok <;> split at ok <;> try contradiction
  all_goals
    cases ok
    funext i used take next
    have all : ((players.enumerate ()).all (watch i)) = true ↔ ∀ p, watch i p = true := by
      simp [List.all_eq_true,players.mem]
    cases strict <;> cases used <;> cases take <;> cases next <;>
      simp [edges,monitor,← all]

theorem implements {sites : Domain I} {players : Domain P}
    (ok : compile sites players strict watch = some ops) :
    Ranked (play strict) (together (read watch) (edges ops))
      (fun x y n => y = bits watch x ∧ n = 0) 0 := by
  rw [compiles ok]
  obtain ⟨_,_,impl⟩ := (compile_iff (watch := watch) (strict := strict) sites players).mp (by rw [ok]; rfl)
  exact ranked (necessary impl) 0

end Koto.Observation.Round
