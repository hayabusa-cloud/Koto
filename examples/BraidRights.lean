import BraidShuffle

namespace Koto.Braid
variable {S A V : Type}
variable {M : World S A V} {s q r t : S} {a b : A} {u v w : List A}
variable {L R : Language A}

def Below (L R : Language A) : Prop := ∀ u, L u → R u

-- Orthogonality reverses inclusion. Both grants refer to the same base.
def dual (M : World S A V) (s : S) (L : Language A) := Local M L s

theorem closedDual (M : World S A V) (s : S) (L : Language A) :
    Prefixes (dual M s L) := localPrefixes M L s

theorem duality (cl : Prefixes L) (cr : Prefixes R) :
    Below R (dual M s L) ↔ Below L (dual M s R) :=
  ⟨fun h => (greatest cr cl).mp ((greatest cl cr).mpr h).flip,
   fun h => (greatest cl cr).mp ((greatest cr cl).mpr h).flip⟩

theorem antitone (sub : Below L R) : Below (dual M s R) (dual M s L) := by
  intro x
  induction x generalizing s with
  | nil => exact fun _ => trivial
  | cons a x ih => exact fun h => ⟨fun y u => h.1 y (sub y u),ih h.2⟩

theorem enlarge (cl : Prefixes L) : Below L (dual M s (dual M s L)) :=
  (duality cl (closedDual _ _ _)).mp (fun _ e => e)

theorem stableGrant (cl : Prefixes L) :
    dual M s (dual M s (dual M s L)) = dual M s L := by
  funext x
  exact propext ⟨antitone (enlarge cl) x,enlarge (closedDual _ _ _) x⟩

theorem maximalPair (cl : Prefixes L) {P Q : Language A} (cp : Prefixes P) (cq : Prefixes Q)
    (l : Below (dual M s (dual M s L)) P) (r : Below (dual M s L) Q)
    (ok : Compatible M s P Q) :
    Below P (dual M s (dual M s L)) ∧ Below Q (dual M s L) := by
  constructor
  · exact fun u m => antitone r _ ((greatest cq cp).mp ok.flip u m)
  intro v z
  have h := antitone l _ ((greatest cp cq).mp ok v z)
  rwa [stableGrant cl] at h

/-- After an isolated prefix, the derivative needs no local history. -/
theorem continuation (h : Local M L s v) (e : Same M (reach M s v) q) :
    Local M L s (v ++ w) ↔ Local M L q w := by
  rw [localAppend]
  exact ⟨fun z => z.2.change e,fun z => ⟨h,z.change e.symm⟩⟩

theorem changeGrant (cl : Prefixes L) (h : Local M L s v) :
    Local M (dual M s (dual M s L)) (reach M s v) w ↔ Local M L (reach M s v) w := by
  have e := congrFun (stableGrant (M:=M) (s:=s) cl) (v ++ w)
  have a : Local M (dual M s (dual M s L)) s v :=
    enlarge (closedDual M s L) _ h
  rw [← continuation a (Same.refl _ _),← continuation h (Same.refl _ _)]
  exact iff_of_eq e

/-- The merger factors through the two local residuals at a given fork. -/
theorem combine {u' v' : List A} (cl : Prefixes L) (l : L u) (l' : L u')
    (r : Local M L s v)
    (le : Same M (reach M s u) (reach M s u'))
    (re : Same M (reach M s v) (reach M s v')) :
    Same M (reach M (reach M s v) u) (reach M (reach M s v') u') :=
  ((r.apart cl).exchange l).symm.trans
    ((le.reach v).trans (((r.apart cl).exchange l').trans (re.reach u')))

-- With arbitrary later questions and a possibly idle peer, any correct
-- two-message merger must distinguish these same residuals.
structure Summary (M : World S A V) (s : S) (L R : Language A) (X Y : Type) where
  left : List A → X
  right : List A → Y
  join : X → Y → S
  valid : ∀ u, L u → ∀ v, R v → Same M (join (left u) (right v)) (reach M (reach M s v) u)

variable {X Y : Type}

theorem leftNecessary (g : Summary M s L R X Y) (idle : R []) (p : L u) (r : L v)
    (e : g.left u = g.left v) : Same M (reach M s u) (reach M s v) := by
  have h := g.valid u p [] idle
  rw [e] at h
  exact h.symm.trans (g.valid _ r _ idle)

theorem rightNecessary (g : Summary M s L R X Y) (idle : L []) (p : R u) (r : R v)
    (e : g.right u = g.right v) : Same M (reach M s u) (reach M s v) := by
  have h := g.valid [] idle u p
  rw [e] at h
  exact h.symm.trans (g.valid _ idle _ r)

end Koto.Braid
