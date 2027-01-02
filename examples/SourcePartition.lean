import SourceData

/-! Framing and disjoint ownership for ground data. -/
namespace Koto.SourceData
variable {Γ Δ Ω : Scope} {e : Term} {a t : Ty} {i : Nat}


/-- A slot belongs to at most one side unless its type permits copying.
    The context relation retains indices on both sides. -/
inductive Share : Option Ty → Option Ty → Option Ty → Prop where
  | spent : Share none none none
  | freely : {uval : Ty} → uval.free → Share (some uval) (some uval) (some uval)
  | left : {uval : Ty} → uval.free = false → Share (some uval) (some uval) none
  | right : {uval : Ty} → uval.free = false → Share (some uval) none (some uval)

inductive Split : Scope → Scope → Scope → Prop where
  | nil : Split [] [] []
  | cons : Share item l r → Split whole L R → Split (item::whole) (l::L) (r::R)

namespace Split
variable {L R U : Scope} {j : Option Ty}

theorem flip (h : Split Γ L R) : Split Γ R L := by
  induction h with
  | nil => exact .nil
  | cons z _ ih =>
    cases z with
    | spent => exact .cons .spent ih
    | freely ok => exact .cons (.freely ok) ih
    | left no => exact .cons (.right no) ih
    | right no => exact .cons (.left no) ih

theorem component (h : Split Γ L R) (g : Split Γ U R) : L = U := by
  induction h generalizing U with
  | nil => cases g; rfl
  | cons z _ ih =>
    cases g with
    | cons z' left =>
      rw [ih left]
      cases z <;> cases z' <;> first | rfl | simp_all

theorem whole (h : Split Γ L R) (g : Split Δ L R) : Γ = Δ := by
  induction h generalizing Δ with
  | nil => cases g; rfl
  | cons z _ ih =>
    cases g with
    | cons z' left =>
      rw [ih left]
      cases z <;> cases z' <;> rfl

theorem bind (p : Split Γ L R) (t : Ty) :
    Split (some t :: Γ) (some t :: L) (leave t :: R) := by
  by_cases h : t.free
  · simpa [leave,h] using Split.cons (.freely h) p
  · have n : t.free = false := Bool.eq_false_iff.mpr h
    simpa [leave,h] using Split.cons (.left n) p

theorem post (p : Split Γ L R) (t : Ty) :
    Split (leave t :: Γ) (leave t :: L) (leave t :: R) := by
  by_cases h : t.free
  · simpa [leave,h] using Split.cons (.freely h) p
  · simpa [leave,h] using Split.cons .spent p

theorem restore (p : Split U (leave t :: L) (leave t :: R)) :
    ∃ Γ, U = leave t :: Γ ∧ Split Γ L R := by
  cases p with
  | cons m g => exact ⟨_,(Split.cons m g).whole (g.post t),g⟩

theorem unbind (p : Split (some t :: Γ) U (leave t :: R)) :
    ∃ L, U = some t :: L ∧ Split Γ L R := by
  cases p with
  | cons m g => exact ⟨_,(Split.cons m g).component (g.bind t),g⟩

def copyable (Γ : Scope) := Γ.map (fun a => a.bind leave)

theorem canonical (Γ : Scope) : Split Γ Γ (copyable Γ) := by
  induction Γ with
  | nil => exact .nil
  | cons x _ ih =>
    cases x with
    | none => exact .cons .spent ih
    | some a => exact ih.bind a

end Split

variable {L R : Scope}

theorem Reads.frame (h : Reads Γ i a Δ) (z : Split Ω Γ R) :
    ∃ U, Reads Ω i a U ∧ Split U Δ R := by
  induction h generalizing Ω R with
  | @here a Γ =>
    cases z with
    | cons b g =>
      cases b with
      | freely yes =>
        exact ⟨_,.here,by simpa only [leave,yes,ite_true] using g.post a⟩
      | left no =>
        exact ⟨_,.here,by simpa only [leave,no,Bool.false_eq_true,ite_false] using g.post a⟩
  | there _ ih =>
    cases z with
    | cons b g =>
      obtain ⟨_,p,q⟩ := ih g
      exact ⟨_,.there p,.cons b q⟩

theorem Reads.hide (h : Reads Γ i a Δ) (z : Split Δ L R) :
    ∃ U, Reads U i a L ∧ Split Γ U R := by
  induction h generalizing L R with
  | @here a Γ =>
    unfold leave at z
    split at z
    · rename_i yes
      cases z with
      | cons b g =>
        cases b with
        | freely =>
          refine ⟨_,?_,by simpa [leave,yes] using g.bind a⟩
          simpa [leave,yes] using Reads.here (a := a)
        | left no | right no => simp_all
    · rename_i no
      cases z with
      | cons b g =>
        cases b
        refine ⟨_,?_,by simpa [leave,no] using g.bind a⟩
        simpa [leave,no] using Reads.here (a := a)
  | there _ ih =>
    cases z with
    | cons b g =>
      obtain ⟨_,p,q⟩ := ih g
      exact ⟨_,.there p,.cons b q⟩

theorem Has.frame (d : Has Γ e a Δ) (z : Split Ω Γ R) :
    ∃ U, Has Ω e a U ∧ Split U Δ R := by
  induction d generalizing Ω R with
  | var h =>
    obtain ⟨_,p,q⟩ := h.frame z
    exact ⟨_,.var p,q⟩
  | unit => exact ⟨_,.unit,z⟩
  | bool => exact ⟨_,.bool,z⟩
  | pair _ _ l r =>
    obtain ⟨_,h,g⟩ := l z
    obtain ⟨_,p,q⟩ := r g
    exact ⟨_,.pair h p,q⟩
  | fst _ u l =>
    obtain ⟨_,h,g⟩ := l z
    exact ⟨_,.fst h u,g⟩
  | snd _ u l =>
    obtain ⟨_,h,g⟩ := l z
    exact ⟨_,.snd h u,g⟩
  | inl _ l =>
    obtain ⟨_,h,g⟩ := l z
    exact ⟨_,.inl h,g⟩
  | inr _ l =>
    obtain ⟨_,h,g⟩ := l z
    exact ⟨_,.inr h,g⟩
  | letIn _ _ l r =>
    obtain ⟨_,h,g⟩ := l z
    obtain ⟨_,p,q⟩ := r (g.bind _)
    obtain ⟨_,rfl,out⟩ := q.restore
    exact ⟨_,.letIn h p,out⟩
  | unpack _ _ l r =>
    obtain ⟨_,h,g⟩ := l z
    obtain ⟨_,p,q⟩ := r ((g.bind _).bind _)
    obtain ⟨_,rfl,inner⟩ := q.restore
    obtain ⟨_,rfl,out⟩ := inner.restore
    exact ⟨_,.unpack h p,out⟩
  | branch _ _ _ c l r =>
    obtain ⟨_,h,g⟩ := c z
    obtain ⟨_,p,m⟩ := l g
    obtain ⟨_,q,n⟩ := r g
    cases m.whole n
    exact ⟨_,.branch h p q,m⟩
  | casesOf _ _ _ c l r =>
    obtain ⟨_,h,g⟩ := c z
    obtain ⟨_,p,m⟩ := l (g.bind _)
    obtain ⟨_,q,n⟩ := r (g.bind _)
    obtain ⟨_,rfl,m'⟩ := m.restore
    obtain ⟨_,rfl,n'⟩ := n.restore
    cases m'.whole n'
    exact ⟨_,.casesOf h p q,m'⟩

theorem Has.hide (d : Has Γ e a Δ) (z : Split Δ L R) :
    ∃ U, Has U e a L ∧ Split Γ U R := by
  induction d generalizing L R with
  | var h =>
    obtain ⟨_,p,q⟩ := h.hide z
    exact ⟨_,.var p,q⟩
  | unit => exact ⟨_,.unit,z⟩
  | bool => exact ⟨_,.bool,z⟩
  | pair _ _ l r =>
    obtain ⟨_,p,q⟩ := r z
    obtain ⟨_,h,g⟩ := l q
    exact ⟨_,.pair h p,g⟩
  | fst _ u l =>
    obtain ⟨_,h,g⟩ := l z
    exact ⟨_,.fst h u,g⟩
  | snd _ u l =>
    obtain ⟨_,h,g⟩ := l z
    exact ⟨_,.snd h u,g⟩
  | inl _ l =>
    obtain ⟨_,h,g⟩ := l z
    exact ⟨_,.inl h,g⟩
  | inr _ l =>
    obtain ⟨_,h,g⟩ := l z
    exact ⟨_,.inr h,g⟩
  | letIn _ _ l r =>
    obtain ⟨_,p,q⟩ := r (z.post _)
    obtain ⟨_,rfl,mid⟩ := q.unbind
    obtain ⟨_,h,g⟩ := l mid
    exact ⟨_,.letIn h p,g⟩
  | unpack _ _ l r =>
    obtain ⟨_,p,q⟩ := r ((z.post _).post _)
    obtain ⟨_,rfl,inner⟩ := q.unbind
    obtain ⟨_,rfl,mid⟩ := inner.unbind
    obtain ⟨_,h,g⟩ := l mid
    exact ⟨_,.unpack h p,g⟩
  | branch _ _ _ c l r =>
    obtain ⟨_,p,m⟩ := l z
    obtain ⟨_,q,n⟩ := r z
    cases m.component n
    obtain ⟨_,h,g⟩ := c m
    exact ⟨_,.branch h p q,g⟩
  | casesOf _ _ _ c l r =>
    obtain ⟨_,p,m⟩ := l (z.post _)
    obtain ⟨_,q,n⟩ := r (z.post _)
    obtain ⟨_,rfl,m'⟩ := m.unbind
    obtain ⟨_,rfl,n'⟩ := n.unbind
    cases m'.component n'
    obtain ⟨_,h,g⟩ := c m'
    exact ⟨_,.casesOf h p q,g⟩

theorem Split.neutral (z : Split Γ L R) (copy : Split Δ Δ R) : Γ = L := by
  induction z generalizing Δ with
  | nil => rfl
  | cons slot _ ih =>
    cases copy with
    | cons again smaller =>
      rw [ih smaller]
      cases slot <;> cases again <;> first | rfl | simp_all

theorem Has.preserve_copy (d : Has Γ e a Δ) : Split Δ Δ (Split.copyable Γ) := by
  obtain ⟨_,_,p⟩ := d.frame (Split.canonical Γ)
  exact p.neutral (Split.canonical Γ) ▸ p

/-- Sequential checking recovers the disjoint split of T-PAIR.
    Conversely, any valid split can be checked in this order. -/
theorem pair_iff : Has Γ (.pair e f) (.prod a b) Δ ↔
    ∃ L R U V, Split Γ L R ∧ Has L e a U ∧ Has R f b V ∧ Split Δ U V := by
  constructor
  · intro d
    cases d with
    | pair l r =>
      obtain ⟨_,p,g⟩ := l.hide (Split.canonical _).flip
      exact ⟨_,_,_,_,g,p,r,r.preserve_copy.flip⟩
  · rintro ⟨_,_,_,_,g,l,r,h⟩
    obtain ⟨_,p,m⟩ := l.frame g
    obtain ⟨_,q,out⟩ := r.frame m.flip
    cases out.flip.whole h
    exact .pair p q

theorem let_iff : Has Γ (.letIn e f) t Δ ↔
    ∃ L R U M a, Split Γ L R ∧ Has L e a U ∧ Split M U R ∧
      Has (some a :: M) f t (leave a :: Δ) := by
  constructor
  · intro d
    cases d with
    | letIn l r => exact ⟨_,_,_,_,_,Split.canonical _,l,l.preserve_copy,r⟩
  · rintro ⟨_,_,_,_,_,g,l,h,r⟩
    obtain ⟨_,p,m⟩ := l.frame g
    cases m.whole h
    exact .letIn p r

theorem unpack_iff : Has Γ (.unpack e f) t Δ ↔
    ∃ L R U M a b, Split Γ L R ∧ Has L e (.prod a b) U ∧ Split M U R ∧
      Has (some b :: some a :: M) f t (leave b :: leave a :: Δ) := by
  constructor
  · intro d
    cases d with
    | unpack l r => exact ⟨_,_,_,_,_,_,Split.canonical _,l,l.preserve_copy,r⟩
  · rintro ⟨_,_,_,_,_,_,g,l,h,r⟩
    obtain ⟨_,p,m⟩ := l.frame g
    cases m.whole h
    exact .unpack p r

#koto_audit Split.flip
#koto_audit Split.component
#koto_audit Split.whole
#koto_audit Split.bind
#koto_audit Split.post
#koto_audit Split.restore
#koto_audit Split.unbind
#koto_audit Split.canonical
#koto_audit Reads.frame
#koto_audit Reads.hide
#koto_audit Has.frame
#koto_audit Has.hide
#koto_audit Split.neutral
#koto_audit Has.preserve_copy
#koto_audit pair_iff
#koto_audit let_iff
#koto_audit unpack_iff

end Koto.SourceData
