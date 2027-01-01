import ShuttleViews

namespace Koto.Shuttle
open Braid
variable {S A V : Type} {M : World S A V} {s q x y t : S} {a b : A}
variable {L N K H : Language A} {u v w z : List A}

variable {G D : Type}

/-- A receiver's old actions use keep. A sender not yet committed
uses freeMove. An open transfer chooses renew from the public demand
and its own isolated row. It never reads the receiver's row. -/
structure Engine (M : World S A V) (G D : Type) where
  lang : S → G → Language A
  want : D → Language A
  keep : G → S → A → Bool
  freeMove : S → G → S → A → Bool
  renew : S → G → S → D → G
  install : S → G → S → S → S
  closed : ∀ s g, Prefixes (lang s g)
  empty : ∀ s g, lang s g []
  future : ∀ d, Prefixes (want d)
  wait : ∀ d, want d []
  extend : ∀ s g u, lang s g u → ∀ a, keep g (reach M s u) a = true ↔ lang s g (u ++ [a])
  guard : ∀ s g y b, freeMove s g y b = true ↔ Permit M (lang s g) y b
  precise : ∀ s g y d, lang y (renew s g y d) = reserve M (lang s g) (want d) y
  correct : ∀ s g, Decoder M s (lang s g) (install s g)

variable (E : Engine M G D) {g : G} {d : D}

theorem Engine.launch (h : Together M s (E.lang s g) x y t) :
    Flight M s (E.lang s g) x y (E.lang y (E.renew s g y d)) y t := by
  apply depart h (E.empty _ _)
  rw [E.precise]
  exact ((residualLaw (E.closed s g) (E.future d) (E.wait d)
    (closedDual _ _ _)).mp (tight (E.closed s g) (E.future d))).1

theorem Engine.maximal (ok : Local M (E.lang s g) s v) (e : Same M (reach M s v) y)
    (ck : Prefixes K) :
    Across M s (E.lang s g) (E.want d) v K ↔ Below K (E.lang y (E.renew s g y d)) := by
  rw [E.precise,principal (E.closed _ _) (E.future _) ck ok]
  exact ⟨fun h w p => Local.change (h w p) e,fun h w p => Local.change (h w p) e.symm⟩

/-- Every promised post-delivery word is accepted even after an
unknown old history and with a representative chosen by the decoder. -/
theorem Engine.promised (h : View M s (E.lang s g) y) (l : E.lang s g u) (n : E.want d z) :
    Local M (E.lang y (E.renew s g y d)) (E.install s g (reach M s u) y) z := by
  rw [E.precise]
  have k := afterInstall (M:=M) (y:=y) (E.closed s g) (E.future d) l n
  exact (localAppend.mp k).2.change (E.correct s g _ _ h _ l rfl)

/-- A refused action would violate some compatible obligation even
if the candidate were allowed unbounded private memory. -/
theorem Engine.frontier (ok : Local M (E.lang s g) s v)
    (e : Same M (reach M s v) y) (ck : Prefixes K) (k : K (w ++ [b]))
    (m : E.lang y (E.renew s g y d) w)
    (no : E.keep (E.renew s g y d) (reach M y w) b = false) :
    ¬ Across M s (E.lang s g) (E.want d) v K := by
  intro h
  have p := (E.maximal ok e ck).mp h _ k
  exact Bool.false_ne_true (no.symm.trans ((E.extend _ _ _ m b).mpr p))

theorem Engine.nextOld (yes : E.keep g x a = true) :
    ∀ u, E.lang s g u → reach M s u = x → E.lang s g (u ++ [a]) := by
  rintro u m rfl
  exact (E.extend _ _ _ m _).mp yes

end Koto.Shuttle
