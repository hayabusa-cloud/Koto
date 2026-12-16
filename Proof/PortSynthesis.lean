import Proof.PortBarrier
import Proof.PortSearch

/-! Jointly choose what an owner must save before reusing its bank and
    what it can send later. Each request has its own packet alphabet.
    Fixing the saved tags makes the packet searches independent. -/
namespace Koto.Port.Cut.Handoff

open Lifetime (Key)

structure Menu (X : Type) where
  keys : List Key
  tags : Nat
  symbols : Key → Nat
  kept : X → Nat
  full : X → Nat
  before : Key → X → Nat

structure Encoding (X : Type) where
  tag : X → Nat
  packet : Key → X → Nat

namespace Menu

variable {X : Type} (p : Menu X)

/-- Equal sender records must produce equal symbols. Together with the
    previous label those symbols must separate all newly visible pairs. -/
def Valid (e : Encoding X) : Prop :=
  (∀ x, e.tag x < p.tags) ∧ ∀ q ∈ p.keys,
    (∀ x, e.packet q x < p.symbols q) ∧
    (∀ x y, p.kept x = p.kept y → e.tag x = e.tag y → e.packet q x = e.packet q y) ∧
    ∀ x y, p.before q x = p.before q y → e.packet q x = e.packet q y → p.full x = p.full y

private def tagsAgree (x y : X) (a b : Nat) :=
  p.kept x != p.kept y || a != b || p.full x == p.full y ||
    p.keys.all fun q => p.before q x != p.before q y

private def fits (tag : X → Nat) (q : Key) (x y : X) (a b : Nat) :=
  decide ((p.kept x = p.kept y → tag x = tag y → a = b) ∧
    (p.before q x = p.before q y → a = b → p.full x = p.full y))

/-- Materialize each requested column once. -/
private def cache {A : Type} (keys : List Key) (f : Key → A) :=
  let rows := keys.map fun q => (q,f q)
  fun q => match rows.lookup q with
    | some a => a
    | none => f q

private theorem cache_eq {A : Type} (keys : List Key) (f : Key → A) :
    cache keys f = f := by
  funext q
  unfold cache
  induction keys with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : q = r
    · simp [h]
    · have miss : (q == r) = false := by simp [h]
      simpa [List.lookup,miss] using ih

section Search
variable [DecidableEq X] (xs : List X)

private def send (tag : X → Nat) (q : Key) :=
  Column.search (p.symbols q) (p.fits tag q) (fun _ => true) xs

private def possible (tag : X → Nat) :=
  p.keys.all fun q => (p.send xs tag q).isSome

def solve : Option (Encoding X) := do
  let tag ← Column.search p.tags p.tagsAgree (p.possible xs) xs
  return ⟨tag,cache p.keys (fun q => (p.send xs tag q).getD (fun _ => 0))⟩

variable {xs} (all : ∀ x, x ∈ xs)
include all

theorem sound {e : Encoding X} (ok : p.solve xs = some e) : p.Valid e := by
  unfold solve at ok
  cases saved : Column.search p.tags p.tagsAgree (p.possible xs) xs with
  | none => simp [saved] at ok
  | some tag =>
    simp [saved,cache_eq] at ok
    subst e
    have good := Column.sound _ _ _ all saved
    refine ⟨good.1,?_⟩
    intro q mem
    have existsPacket := (List.all_eq_true.mp good.2.2) q mem
    cases h : p.send xs tag q with
    | none => simp [h] at existsPacket
    | some packet =>
      have valid := Column.sound _ _ _ all h
      simp only [h,Option.getD_some]
      refine ⟨valid.1,fun x y => ?_,fun x y => ?_⟩
      · exact (of_decide_eq_true (valid.2.1 x y)).1
      · exact (of_decide_eq_true (valid.2.1 x y)).2

theorem complete {e : Encoding X} (ok : p.Valid e) : (p.solve xs).isSome := by
  have tag : Column.Valid p.tags p.tagsAgree (p.possible xs) e.tag := by
    refine ⟨ok.1,?_,List.all_eq_true.mpr ?_⟩
    · intro x y
      simp only [tagsAgree,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,List.all_eq_true]
      by_cases h : p.kept x = p.kept y
      · by_cases t : e.tag x = e.tag y
        · by_cases v : p.full x = p.full y
          · exact .inl (.inr v)
          · exact .inr fun q m a => v ((ok.2 q m).2.2 x y a ((ok.2 q m).2.1 x y h t))
        · exact .inl (.inl (.inr t))
      · exact .inl (.inl (.inl h))
    · intro q mem
      obtain ⟨bounds,same,dist⟩ := ok.2 q mem
      exact Column.complete _ _ _ all (f := e.packet q)
        ⟨bounds,fun x y => decide_eq_true ⟨same x y,dist x y⟩,rfl⟩
  have saved := Column.complete _ _ _ all tag
  unfold solve
  cases h : Column.search p.tags p.tagsAgree (p.possible xs) xs with
  | none => simp [h] at saved
  | some => rfl

theorem refusal : p.solve xs = none ↔ ¬ ∃ e, p.Valid e := by
  constructor
  · rintro h ⟨e,ok⟩
    have := p.complete all ok
    simp [h] at this
  · intro no
    cases h : p.solve xs with
    | none => rfl
    | some e => exact False.elim (no ⟨e,p.sound all h⟩)

end Search

section Protocol

variable {n : Nat} (s : CutData (Fin n)) (l : Lifetime.Loans)
  (tags : Nat) (symbols : Key → Nat) (kept : Fin n → Nat)

/-- Share the pair depths across columns, then use array indexing in the
    inner search. No subset enumeration is hidden in this construction. -/
def compile : Menu (Fin n) :=
  let keys := s.base.ledger.live
  let matrix := depths s (List.finRange n)
  let column := fun done =>
    let values := (classify matrix s.base.rest l s.base done).toArray
    fun x : Fin n => values[x.val]?.getD 0
  ⟨keys,tags,symbols,kept,column keys,cache keys fun q => column (Update.outside keys [q])⟩

def report (done : List Key) :=
  Barrier.index s (xs := List.finRange n) List.mem_finRange l s.base done

theorem compiled :
    compile s l tags symbols kept =
    ⟨s.base.ledger.live,tags,symbols,kept,report s l s.base.ledger.live,
      fun q => report s l (Update.outside s.base.ledger.live [q])⟩ := by
  have col (done) (x : Fin n) :
      ((classify (depths s (List.finRange n)) s.base.rest l s.base done).toArray[x.val]?).getD 0 =
        report s l done x := by
    rw [classify_eq s List.mem_finRange]
    simp [report,Barrier.index]
  unfold compile
  simp only [cache_eq,col]

/-- Admissibility is expressed against every permitted execution. The
    packet may see only the surviving projection and tag at send time. -/
def Admits (e : Encoding (Fin n)) :=
  (∀ x, e.tag x < tags) ∧ ∀ q ∈ s.base.ledger.live,
    (∀ x, e.packet q x < symbols q) ∧
    (∀ x y, kept x = kept y → e.tag x = e.tag y → e.packet q x = e.packet q y) ∧
    Update.Works s (xs := List.finRange n) List.mem_finRange l s.base
      s.base.ledger.live [q] (e.packet q)

theorem valid_iff (e) :
    (compile s l tags symbols kept).Valid e ↔ Admits s l tags symbols kept e := by
  rw [compiled]
  simp only [Valid,Admits,Barrier.conflicts,report]

theorem rejected :
    (compile s l tags symbols kept).solve (List.finRange n) = none ↔
      ¬ ∃ e, Admits s l tags symbols kept e := by
  rw [refusal _ List.mem_finRange]
  simp only [valid_iff]

end Protocol
end Menu

end Koto.Port.Cut.Handoff
