import SextantSolve

namespace Koto.Sextant

/-- One publisher and any fixed positive or zero number of inquiries. -/
structure Image (Q V : Type) (r s n : Nat) where
  slots : Nat
  report : Fin s → Fin slots
  table : Table Q V r slots n

namespace Image

variable {X Q V : Type} {r s n : Nat}

def program (a : Image Q V r s n) (x : Fin s) := a.table.tree (a.report x)

def costs (a : Image Q V r s n) := a.slots :: a.table.widths

def Valid (d : Law X Q V r) (localStates : Fin s → List X) (a : Image Q V r s n) :=
  ∀ x, d.Meets (localStates x) (a.program x)

variable [NeZero r] [DecidableEq Q] [DecidableEq V]

def reports (p : Fin s → Tree Q V r n) : Comparison (fun i => (p i).run) where
  test x y := Tree.agrees (p x) (p y)
  correct _ _ := Tree.agreesIff _ _

def build (p : Fin s → Tree Q V r n) : Image Q V r s n :=
  let c := (reports p).classes
  ⟨c.count,c.send,(Table.emit (p ∘ c.rep)).table⟩

theorem correct (p : Fin s → Tree Q V r n) (x : Fin s) :
    ((build p).program x).run = (p x).run := by
  let c := (reports p).classes
  exact ((Table.emit (p ∘ c.rep)).exactAt (c.send x)).trans (c.recover x)

theorem minimal (p : Fin s → Tree Q V r n) (b : Image Q V r s n)
    (e : ∀ x, (p x).run = (b.program x).run) : Table.AtMost (build p).costs b.costs := by
  let c := (reports p).classes
  let k := Table.emit (p ∘ c.rep)
  refine .cons ((embeds (finSize c.count) (finSize b.slots)).mp ?_)
    (Table.minimum k.minimal ?_)
  · refine ⟨b.report ∘ c.rep,?_⟩
    intro i j h
    have l := (e (c.rep i)).trans ((congrArg (fun y => (b.table.tree y).run) h).trans
      (e (c.rep j)).symm)
    exact (c.onto i).symm.trans ((c.separate _ _ l).trans (c.onto j))
  exact fun i => ⟨b.report (c.rep i),(k.exactAt _).trans (e _)⟩

variable [Inhabited Q] [Inhabited V] (d : Law X Q V r) (input : Fin s → List X)

def derive (n : Nat) : Option (Image Q V r s n) :=
  let chosen := fun x => d.solve n (input x)
  if (List.finRange s).all (fun x => (chosen x).isSome)
    then some (build (fun x => (chosen x).getD (Law.blank n)))
    else none

variable {d input}

theorem synthesis {a : Image Q V r s n} (h : derive d input n = some a) :
    Valid d input a ∧
    ((∀ x, d.Rich (input x)) → ∀ b : Image Q V r s n, Valid d input b → Table.AtMost a.costs b.costs) := by
  simp only [derive] at h
  split at h
  · rename_i checks
    cases h
    let p := fun x => (d.solve n (input x)).getD (Law.blank n)
    have ok (x) : d.Meets (input x) (p x) := by
      have e := List.all_eq_true.mp checks x (List.mem_finRange x)
      unfold p
      cases k : d.solve n (input x) with
      | none => rw [k] at e; contradiction
      | some v => exact Law.sound k
    refine ⟨fun x y l t u => ?_,fun rich b v =>
      minimal p b (fun x => Law.determinate (rich x) (ok x) (v x))⟩
    exact (congrFun (correct p x) t).trans (ok x y l t u)
  contradiction

theorem complete :
    (derive d input n).isSome = true ↔ ∃ b : Image Q V r s n, Valid d input b := by
  constructor
  · intro h
    cases e : derive d input n with
    | none => rw [e] at h; contradiction
    | some b => exact ⟨b,(synthesis e).1⟩
  rintro ⟨b,k⟩
  have all := fun x => (Law.complete (d:=d) (xs:=input x)).mpr ⟨b.program x,k x⟩
  simp [derive,all]

end Image
end Koto.Sextant
