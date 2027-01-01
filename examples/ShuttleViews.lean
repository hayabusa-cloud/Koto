import ShuttleCut

namespace Koto.Shuttle
open Braid
variable {S A V : Type} {M : World S A V} {s q x y t : S} {a b : A}
variable {L N K H : Language A} {u v w z : List A}

/-- The older side follows a promise. The other side may store any
representative of a reachable independent view. -/
def Follows (M : World S A V) (s : S) (L : Language A) (x : S) :=
  ∃ u, L u ∧ reach M s u = x

def View (M : World S A V) (s : S) (L : Language A) (y : S) :=
  ∃ v, Local M L s v ∧ Same M (reach M s v) y

def Together (M : World S A V) (s : S) (L : Language A) (x y t : S) :=
  View M s L y ∧ ∃ u, L u ∧ reach M s u = x ∧ Same M t (reach M y u)

theorem View.more (h : View M s L y) (p : Permit M L y b) : View M s L (M.next y b) := by
  obtain ⟨v,r,e⟩ := h
  refine ⟨v ++ [b],localAppend.mpr ⟨r,p.change e.symm,trivial⟩,?_⟩
  rw [reachAppend]
  exact e.next b

theorem Together.start (idle : L []) (M : World S A V) (s : S) : Together M s L s s s :=
  ⟨⟨[],trivial,.refl _ _⟩,[],idle,rfl,.refl _ _⟩

theorem Together.older (h : Together M s L x y t) (cl : Prefixes L)
    (act : ∀ u, L u → reach M s u = x → L (u ++ [a])) :
    M.answer x a = M.answer t a ∧ Together M s L (M.next x a) y (M.next t a) := by
  obtain ⟨view,u,l,rfl,same⟩ := h
  have yes := act u l rfl
  refine ⟨?_,view,u++[a],yes,by rw [reachAppend]; rfl,by rw [reachAppend]; exact same.next _⟩
  obtain ⟨v,d,e⟩ := view
  have eq (w) (p : L w) : replies M y w = replies M s w := (e w).symm.trans (silent d cl p)
  have z := eq _ yes
  rw [repliesAppend,repliesAppend,eq u l] at z
  exact (List.cons.inj (List.append_cancel_left z)).1.symm.trans (same.answer a).symm

theorem Together.newer (h : Together M s L x y t) (p : Permit M L y b) :
    M.answer y b = M.answer t b ∧ Together M s L x (M.next y b) (M.next t b) := by
  obtain ⟨view,u,l,d,e⟩ := h
  obtain ⟨_,ans,last⟩ := p u l
  exact ⟨ans.symm.trans (e.answer b).symm,view.more p,u,l,d,(e.next b).trans last⟩

/-- The join restores the cut including the receiver's still private
actions, even if the representative for the sent row has changed. -/
def Decoder (M : World S A V) (s : S) (L : Language A) (mergeAt : S → S → S) :=
  ∀ x y, View M s L y → ∀ u, L u → reach M s u = x →
    Same M (reach M y u) (mergeAt x y)

theorem Together.readout {f : S → S → S} (h : Together M s L x y t) (dec : Decoder M s L f) :
    Same M t (f x y) := by
  obtain ⟨view,u,l,d,e⟩ := h
  exact e.trans (dec x y view u l d)

variable {r : S}

/-- y is the snapshot. The sender may already be at r. -/
def Flight (M : World S A V) (s : S) (L : Language A) (x y : S) (K : Language A) (r t : S) :=
  Together M s L x r t ∧ View M s L y ∧ Compatible M y L K ∧ Follows M y K r

theorem depart (h : Together M s L x y t) (ck : K []) (ok : Compatible M y L K) :
    Flight M s L x y K y t := ⟨h,h.1,ok,[],ck,rfl⟩

theorem Flight.older (h : Flight M s L x y K r t) (cl : Prefixes L)
    (act : ∀ u, L u → reach M s u = x → L (u ++ [a])) :
    M.answer x a = M.answer t a ∧ Flight M s L (M.next x a) y K r (M.next t a) := by
  have c := h.1.older cl act
  exact ⟨c.1,c.2,h.2⟩

theorem Flight.newer (h : Flight M s L x y K r t) (ck : Prefixes K)
    (act : ∀ w, K w → reach M y w = r → K (w ++ [b])) :
    M.answer r b = M.answer t b ∧ Flight M s L x y K (M.next r b) (M.next t b) := by
  obtain ⟨pair,v,c,w,p,rfl⟩ := h
  have yes := act w p rfl
  have e := pair.newer (b:=b) (localAppend.mp (inevitable ck c yes)).2.1
  exact ⟨e.1,e.2,v,c,w++[b],yes,by rw [reachAppend]; rfl⟩

theorem delivery {f : S → S → S} (h : Flight M s L x y K r t) (cl : Prefixes L)
    (dec : Decoder M s L f) : Together M y K r (f x y) t := by
  obtain ⟨⟨_,u,l,b,e⟩,v,ok,w,k,rfl⟩ := h
  have j := dec x y v _ l b
  exact ⟨⟨u,inevitable cl ok.flip l,j⟩,w,k,rfl,
    e.trans (((ok _ k).exchange l).symm.trans (j.reach w))⟩

end Koto.Shuttle
