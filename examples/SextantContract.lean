import SextantCount
import SextantImage

namespace Koto.Sextant

variable {X Q V : Type} {s r n : Nat} [NeZero r] [Inhabited Q] [Inhabited V]
  [DecidableEq Q] [DecidableEq V]

/-- The statement quantifies over projections of the output, the
private state, the full run and every change of layout in that run. -/
theorem contract {d : Law X Q V r} {input : Fin s → List X} {a : Image Q V r s n}
    (made : Image.derive d input n = some a)
    {x : X} {i : Fin s} (h : x ∈ input i)
    {w : List (Q × Fin r)} {y : X} {v : V} {cost : Nat} (view : V → Bool)
    (e : Table.Exec (d.game view) a.table (a.report i) x w y v cost) :
    v = d.due x ∧ w.length = n ∧ cost = n+1 := by
  obtain ⟨t,p,l⟩ := Table.realization e
  exact ⟨l.symm.trans ((Image.synthesis made).1 i x h t p),Table.exactCost e⟩

end Koto.Sextant
