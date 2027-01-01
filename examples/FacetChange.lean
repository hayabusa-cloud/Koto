import FacetStatus

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {T I J H X : Type} {F : I → Bag T} {D : J → Bag T} {B : H → Bag T}
  {x y z : Bag T}

def inside (F : I → Bag T) (f : Bag T) (t : T) := ∃ i, F i t ∧ part (F i) f

/-- A new group not yet resolved by local receipts has a hole
at each contributor outside every contained old group. -/
def gap (F : I → Bag T) (D : J → Bag T) (x : Bag T) : Bag T :=
  fun t => ∃ j, ¬ hit (D j) x ∧ D j t ∧ ¬ inside F (D j) t

def save (r y : Bag T) : Bag T := fun t => r t ∧ y t

def infer (F : I → Bag T) (D : J → Bag T) (x : Bag T) (s : Bag I) (raw : Bag T) : Bag J :=
  fun j => hit (D j) x ∨ hit (D j) raw ∨ ∃ i, s i ∧ part (F i) (D j)

def Allows (F : I → Bag T) (D : J → Bag T) (x r : Bag T) :=
  ∃ f : Bag I → Bag T → Bag J, ∀ y, f (status F y) (save r y) = status D (add x y)

variable {r : Bag T} {t : T}

theorem fill (cost : part (gap F D x) r) (y : Bag T) :
    infer F D x (status F y) (save r y) = status D (add x y) := by
  funext j
  apply propext
  change _ ↔ hit (D j) (add x y)
  rw [hitAdd]
  constructor
  · rintro (old|⟨u,a,_,l⟩|⟨i,⟨u,b,l⟩,sub⟩)
    · exact .inl old
    · exact .inr ⟨u,a,l⟩
    · exact .inr ⟨u,sub u b,l⟩
  intro h
  by_cases p : hit (D j) x
  · exact .inl p
  obtain ⟨u,a,l⟩ := h.resolve_left p
  right
  by_cases b : inside F (D j) u
  · obtain ⟨i,e,sub⟩ := b
    exact .inr ⟨i,⟨u,e,l⟩,sub⟩
  exact .inl ⟨u,a,cost u ⟨j,p,a,b⟩,l⟩

/-- All contributors outside the group saturate every old test
which could distinguish the extra contributor. -/
theorem hide {f : Bag T} (p : ¬ inside F f t) :
    let z := fun u => ¬ f u
    status F z = status F (add z (one t)) := by
  intro z
  funext i
  apply propext
  change hit (F i) z ↔ hit (F i) (add z (one t))
  rw [hitAdd]
  refine ⟨Or.inl,?_⟩
  rintro (h|⟨u,a,e⟩)
  · exact h
  change u = t at e
  subst u
  apply Classical.byContradiction
  exact fun no => p ⟨i,a,fun w b => Classical.byContradiction (fun v => no ⟨w,b,v⟩)⟩

theorem necessary (h : Allows F D x r) : part (gap F D x) r := by
  obtain ⟨f,h⟩ := h
  rintro t ⟨j,n,a,p⟩
  apply Classical.byContradiction
  intro no
  let z := fun u => ¬ D j u
  have same : save r z = save r (add z (one t)) := by
    funext u
    apply propext
    refine ⟨fun v => ⟨v.1,.inl v.2⟩,?_⟩
    rintro ⟨w,k|k⟩
    · exact ⟨w,k⟩
    change u = t at k
    exact (no (k ▸ w)).elim
  have e : status D (add x z) = status D (add x (add z (one t))) := by
    rw [← h,← h,same,show status F z = _ from hide p]
  have yes : status D (add x (add z (one t))) j := ⟨t,a,.inr (.inr rfl)⟩
  rw [← e] at yes
  rcases hitAdd.mp yes with w|⟨_,v,k⟩
  · exact n w
  · exact k v

theorem leastRepair : Allows F D x r ↔ part (gap F D x) r :=
  ⟨necessary,fun h => ⟨infer F D x,fill h⟩⟩

theorem coarsening :
    (∃ f : Bag I → Bag J, ∀ y, f (status F y) = status D (add x y)) ↔
      ∀ j, ¬ hit (D j) x → ∀ t, D j t → inside F (D j) t := by
  constructor
  · rintro ⟨f,h⟩ j n t a
    apply Classical.byContradiction
    exact fun p => necessary (r:=empty) ⟨fun i _ => f i, h⟩ t ⟨j,n,a,p⟩
  intro h
  have k : part (gap F D x) empty := by
    rintro i ⟨j,n,a,p⟩
    exact p (h j n i a)
  refine ⟨fun s => infer F D x s empty,fun y => ?_⟩
  have e : save empty y = empty := funext fun _ => propext ⟨And.left,False.elim⟩
  simpa only [e] using fill k y

theorem retire (h : part x y) : part (gap F D y) (gap F D x) := by
  rintro u ⟨j,no,a,p⟩
  exact ⟨j,fun k => no (hitMore h k),a,p⟩

theorem anticipate {K : Type} (plans : K → J → Bag T) :
    (∀ k, Allows F (plans k) x r) ↔ part (fun t => ∃ k, gap F (plans k) x t) r := by
  exact ⟨fun h _ ⟨k,p⟩ => necessary (h k) _ p,
    fun h k => leastRepair.mpr fun t p => h t ⟨k,p⟩⟩

end Koto.Facet
