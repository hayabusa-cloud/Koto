import BraidAdmission

namespace Koto.Shuttle
open Braid
variable {S A V : Type} {M : World S A V} {s q x y t : S} {a b : A}
variable {L N K H : Language A} {u v w z : List A}

theorem silent (p : Local M L s v) (cl : Prefixes L) (l : L u) :
    replies M (reach M s v) u = replies M s u :=
  (p.apart cl _ l _ _ _ (serial M s v u).reverse).1

/-- p precedes publication, r may run while the snapshot travels. The
recipient observes it before z. The sender's tail w never waits for z. -/
def Across (M : World S A V) (s : S) (L N : Language A) (v : List A) (K : Language A) :=
  ∀ p r, L (p ++ r) → ∀ z, N z → ∀ w, K w →
    ∀ i j d, Mix M s p v i j d →
    ∀ k h t, Mix M d (r ++ z) w k h t →
      let y := reach M s v
      i ++ k = replies M s (p ++ r) ++ replies M (reach M y (p ++ r)) z ∧
      j = replies M s v ∧ h = replies M y w ∧
      Same M t (reach M (reach M y w) ((p ++ r) ++ z))

theorem crossing (cl : Prefixes L) (ok : Local M L s v) :
    Across M s L N v K ↔ Compatible M (reach M s v) (blocks L N) K := by
  constructor
  · rintro h w m _ ⟨u,z,l,n,rfl⟩ i j t d
    obtain ⟨a,_,b,e⟩ := h [] u l z n w m _ _ _ (leftRun M s v).reverse _ _ _ d
    rw [repliesAppend,silent ok cl l]
    exact ⟨a,b,e⟩
  intro h p r l z n w m i j d first k f t second
  have pl := cl p r l
  obtain ⟨rfl,rfl,e⟩ := ok.apart cl _ pl _ _ _ first
  obtain ⟨_,tail,last⟩ := second.move e
  have b := before p tail
  rw [← List.append_assoc] at b
  obtain ⟨c,g,a⟩ := h _ m _ ⟨p++r,z,l,n,rfl⟩ _ _ _ b
  rw [silent ok cl pl,repliesAppend _ _ (p++r),silent ok cl l] at c
  exact ⟨c,rfl,g,last.trans a⟩

def reserve (M : World S A V) (L N : Language A) (y : S) :=
  dual M y (blocks L N)

theorem principal (cl : Prefixes L) (cn : Prefixes N) (ck : Prefixes K)
    (ok : Local M L s v) :
    Across M s L N v K ↔ Below K (reserve M L N (reach M s v)) :=
  (crossing cl ok).trans (greatest (blockClosed cl cn) ck)

theorem residualLaw (cl : Prefixes L) (cn : Prefixes N) (idle : N []) (ck : Prefixes K) :
    Compatible M y (blocks L N) K ↔
      Compatible M y L K ∧ ∀ u, L u → Compatible M (reach M y u) N K := by
  constructor
  · intro h
    have f := (greatest ck (blockClosed cl cn)).mp h.flip
    constructor
    · exact fun w m u l => h _ m u ⟨u,[],l,idle,(List.append_nil _).symm⟩
    intro u l
    apply Compatible.flip
    apply (greatest ck cn).mpr
    exact fun z n => (localAppend.mp (f _ ⟨u,z,l,n,rfl⟩)).2
  rintro ⟨a,b⟩
  apply Compatible.flip
  apply (greatest ck (blockClosed cl cn)).mpr
  rintro _ ⟨u,z,l,n,rfl⟩
  exact localAppend.mpr ⟨inevitable cl a.flip l,inevitable cn (b _ l).flip n⟩

theorem tight (cl : Prefixes L) (cn : Prefixes N) :
    Compatible M y (blocks L N) (reserve M L N y) :=
  (greatest (blockClosed cl cn) (closedDual _ _ _)).mpr (fun _ m => m)

theorem afterInstall (cl : Prefixes L) (cn : Prefixes N) (l : L u) (n : N z) :
    Local M (reserve M L N y) y (u ++ z) :=
  inevitable (blockClosed cl cn) (tight cl cn).flip ⟨u,z,l,n,rfl⟩

end Koto.Shuttle
