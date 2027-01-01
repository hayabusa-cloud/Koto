import BraidMerge

namespace Koto.Braid
variable {S A V : Type}
variable {M : World S A V} {s q t : S} {a b : A} {u v w : List A}
variable {L R : Language A}

variable {Q : Type} {G : Menu Q A} {i j k : Q}

/-- A sent capsule has no active owner. An installed one awaits release
of the old loan. Only the ready constructor can take client actions. -/
inductive Slot (D S : Type) where
  | ready (owner : D) (row : S)
  | sent (src dst : D) (row : S)
  | installed (src dst : D) (row : S)

variable {D : Type} {l r l' r' : Slot D S} {p d : D} {x y : List V}

def row : Slot D S → S
  | .ready _ x | .sent _ _ x | .installed _ _ x => x

inductive Move (M : World S A V) : Slot D S → Slot D S → Prop
  | send {p d : D} {x y : S} (diff : p ≠ d) (equiv : Same M x y) :
      Move M (.ready p x) (.sent p d y)
  | install (p d : D) (x : S) : Move M (.sent p d x) (.installed p d x)
  | release (p d : D) (x : S) : Move M (.installed p d x) (.ready d x)

theorem Move.keeps (h : Move M l l') : Same M (row l) (row l') := by
  cases h with
  | send _ e => exact e
  | install | release => exact Same.refl _ _

-- The menu continuation j, for a general grant, is part of the
-- protocol state. Neither operation rules nor transfers read the peer.
inductive Fork (M : World S A V) (G : Menu Q A) (i : Q) (s : S) :
    Q → Slot D S → Slot D S → List A → List A → List V → List V → Prop
  | start (p d : D) : Fork M G i s i (.ready p s) (.ready d s) [] [] [] []
  | shiftL {j : Q} {l l' r : Slot D S}
      {u v : List A} {x y : List V} :
      Fork M G i s j l r u v x y → Move M l l' →
      Fork M G i s j l' r u v x y
  | shiftR {j : Q} {l r r' : Slot D S}
      {u v : List A} {x y : List V} :
      Fork M G i s j l r u v x y → Move M r r' →
      Fork M G i s j l r' u v x y
  | takeL {p : D} {d : S} {r : Slot D S} {j k : Q} {a : A}
      {u v : List A} {x y : List V} :
      Fork M G i s j (.ready p d) r u v x y → (a,k) ∈ G j →
      Fork M G i s k (.ready p (M.next d a)) r (u ++ [a]) v (x ++ [M.answer d a]) y
  | takeR {p : D} {d : S} {l : Slot D S} {j : Q} {b : A}
      {u v : List A} {x y : List V} :
      Fork M G i s j l (.ready p d) u v x y → Permit M (words G i) d b →
      Fork M G i s j l (.ready p (M.next d b)) u (v ++ [b]) x (y ++ [M.answer d b])

theorem Fork.invariant (f : Fork M G i s j l r u v x y) :
    Path G i u j ∧ Local M (words G i) s v ∧
    Same M (reach M s u) (row l) ∧ Same M (reach M s v) (row r) ∧
    x = replies M s u ∧ y = replies M s v := by
  induction f with
  | start => exact ⟨.nil _,trivial,.refl _ _,.refl _ _,rfl,rfl⟩
  | shiftL _ m ih =>
    obtain ⟨a,b,c,d,e⟩ := ih
    exact ⟨a,b,c.trans m.keeps,d,e⟩
  | shiftR _ m ih =>
    obtain ⟨a,b,c,d,e⟩ := ih
    exact ⟨a,b,c,d.trans m.keeps,e⟩
  | takeL _ e ih =>
    obtain ⟨p,h,c,d,rfl,rfl⟩ := ih
    rw [reachAppend,repliesAppend]
    exact ⟨p.append (.cons e (.nil _)),h,c.next _,d,
      congrArg (_ ++ ·) (congrArg (fun z => [z]) (c.answer _).symm),rfl⟩
  | takeR _ e ih =>
    obtain ⟨p,h,c,d,rfl,rfl⟩ := ih
    rw [reachAppend,repliesAppend]
    exact ⟨p,localAppend.mpr ⟨h,e.change d.symm,trivial⟩,c,d.next _,rfl,
      congrArg (_ ++ ·) (congrArg (fun z => [z]) (d.answer _).symm)⟩

/-- A failed check separates the proposed extension from every
prefix-closed independent policy allowing this extension. -/
theorem Fork.barrier (f : Fork M G i s j l r u v x y)
    (no : ¬ Permit M (words G i) (row r) b)
    (cr : Prefixes R) (m : R (v ++ [b])) :
    ¬ Compatible M s (words G i) R := by
  intro ok
  exact no ((localAppend.mp (inevitable cr ok m)).2.1.change f.invariant.2.2.2.1)

end Koto.Braid
