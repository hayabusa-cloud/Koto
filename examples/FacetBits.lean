import FacetCompile

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {T I J H : Type} {f : I → T → Bool} {d : J → T → Bool}
  {ct : Cover T} {ci : Cover I} {cj : Cover J} {x y : T → Bool}

def groups (f : I → T → Bool) := fun i => meaning (f i)

theorem someBit {test : T → Bool} :
    ct.items.any test = true ↔ ∃ t, test t = true := by
  rw [List.any_eq_true]
  exact ⟨fun ⟨t,_,h⟩ => ⟨t,h⟩,fun ⟨t,h⟩ => ⟨t,ct.full _,h⟩⟩

def collect (ct : Cover T) (f : I → T → Bool) (x : T → Bool) : I → Bool :=
  fun i => ct.items.any fun t => f i t && x t

def ready (ci : Cover I) (q : I → Bool) := ci.items.all q
def joinBits (p q : I → Bool) := fun i => p i || q i

theorem collected : meaning (collect ct f x) = status (groups f) (meaning x) := by
  funext i
  apply propext
  simp only [collect,meaning,groups,status,hit,someBit,Bool.and_eq_true]

theorem joined {p q : I → Bool} :
    meaning (joinBits p q) = add (meaning p) (meaning q) :=
  funext fun _ => Bool.or_eq_true _ _

theorem decided :
    ready ci (collect ct f x) = true ↔ wins (groups f) (meaning x) := by
  rw [ready,every]
  change (∀ i, meaning (collect ct f x) i) ↔ _
  rw [collected]
  exact Iff.rfl

def subsetBit (ct : Cover T) (a b : T → Bool) :=
  ct.items.all fun t => !(a t) || b t

theorem subsetOK : subsetBit ct x y = true ↔ part (meaning x) (meaning y) := by
  rw [subsetBit,every]
  constructor
  · intro h t e
    exact ((iff_of_eq (Bool.or_eq_true _ _)).mp (h t)).resolve_left (by simp [meaning] at e; simp [e])
  intro h t
  cases e : x t
  · rfl
  exact (iff_of_eq (Bool.or_eq_true _ _)).mpr (.inr (h _ e))

def translate (ct : Cover T) (ci : Cover I) (f : I → T → Bool) (d : J → T → Bool)
    (x : T → Bool) (p : I → Bool) : J → Bool :=
  fun j => collect ct d x j ||
    ci.items.any fun i => p i && subsetBit ct (f i) (d j)

theorem translatesBits
    (law : ∀ j, ¬ hit (groups d j) (meaning x) →
      ∀ t, groups d j t → inside (groups f) (groups d j) t) :
    meaning (translate ct ci f d x (collect ct f y)) =
      status (groups d) (add (meaning x) (meaning y)) := by
  funext j
  apply propext
  change (_ || _) = true ↔ hit (groups d j) _
  rw [Bool.or_eq_true,someBit,hitAdd]
  have lit {I : Type} (a : I → T → Bool) (z : T → Bool) (i : I) :
      collect ct a z i = true ↔ hit (groups a i) (meaning z) :=
    iff_of_eq (congrFun (collected (ct:=ct) (f:=a) (x:=z)) i)
  simp only [lit,Bool.and_eq_true,subsetOK]
  constructor
  · rintro (h|⟨i,⟨t,a,b⟩,p⟩)
    · exact .inl h
    exact .inr ⟨t,p t a,b⟩
  intro h
  by_cases n : hit (groups d j) (meaning x)
  · exact .inl n
  obtain ⟨t,a,b⟩ := h.resolve_left n
  obtain ⟨i,k,l⟩ := law j n t a
  exact .inr ⟨i,⟨t,k,b⟩,l⟩

def canChange (ct : Cover T) (ci : Cover I) (cj : Cover J)
    (f : I → T → Bool) (d : J → T → Bool) (x : T → Bool) :=
  cj.items.all fun j => collect ct d x j ||
    ct.items.all fun t => !(d j t) ||
      ci.items.any fun i => f i t && subsetBit ct (f i) (d j)

theorem changeCheck :
    canChange ct ci cj f d x = true ↔
    ∀ j, ¬ hit (groups d j) (meaning x) → ∀ t, groups d j t → inside (groups f) (groups d j) t := by
  simp only [canChange,every,Bool.or_eq_true,someBit,Bool.and_eq_true,subsetOK]
  have lit (j : J) : collect ct d x j = true ↔ hit (groups d j) (meaning x) :=
    iff_of_eq (congrFun (collected (ct:=ct) (f:=d) (x:=x)) j)
  simp only [lit]
  constructor
  · intro h j n t a
    have e : d j t = true := a
    exact ((h j).resolve_left n t).resolve_left (by simp [e])
  intro h j
  by_cases n : hit (groups d j) (meaning x)
  · exact .inl n
  right
  intro t
  cases e : d j t
  · exact .inl rfl
  exact .inr (h j n t e)

end Koto.Facet
