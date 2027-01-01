import Proof.Audit
import PageDecision

namespace Koto.Examples.Page

open Gybe (Page slots)
open PageGuard

/-- A single hit certifies nonemptiness. Over an infinite address type,
a finite test deciding both answers would certify emptiness as well. -/
theorem nonempty {A : Type} {w : Nat} (fresh : ∀ xs : List A, ∃ a, a ∉ xs) :
    Robust (fun p : Page A (w+1) => ∃ a, slots (w+1) p a) ∧
    ¬ ∃ f : Formula A, ∀ p : Page A (w+1), (∃ a, slots (w+1) p a) ↔ holds f p := by
  constructor
  · apply PageDecision.sufficient
    rintro p ⟨a,h⟩
    exact ⟨[a],fun q eq => ⟨a,(eq a (.head _)).mp h⟩⟩
  intro test
  have neg := (PageDecision.formula.mpr test).2
  apply emptyFails (w := w) fresh
  apply PageDecision.sufficient
  simpa only [not_exists] using neg

end Koto.Examples.Page

#koto_audit Koto.PageGuard.both
#koto_audit Koto.PageGuard.any
#koto_audit Koto.PageGuard.transfer
#koto_audit Koto.PageGuard.normal
#koto_audit Koto.PageGuard.unchanged
#koto_audit Koto.PageGuard.finite
#koto_audit Koto.PageGuard.necessary
#koto_audit Koto.PageGuard.emptyFails
#koto_audit Koto.PageGuard.previous
#koto_audit Koto.PageGuard.credit
#koto_audit Koto.PageGuard.unchangedLive
#koto_audit Koto.PageGuard.implement
#koto_audit Koto.PageGuard.conservative
#koto_audit Koto.PageDecision.cover
#koto_audit Koto.PageDecision.sufficient
#koto_audit Koto.PageDecision.robust
#koto_audit Koto.PageDecision.formula
#koto_audit Koto.PageDecision.branch
#koto_audit Koto.Examples.Page.nonempty
