import PennonFrontier

namespace Koto.Pennon
open Skiff
variable {E P K : Type} {m : Nat}
variable {a : Plant E E} {name : E → Option P}

def image (name : E → Option P) (s : Mark E) : Mark P := fun i => ∃ j, s j ∧ name j = some i
def project (a : Plant E E) (name : E → Option P) : Family P :=
  fun u => ∃ s, a.Public s ∧ image name s = u

theorem hiddenMax {u} (g : project a name u) (hs : List E) :
    ∃ s, a.Public s ∧ image name s = u ∧
      ∀ i ∈ hs, ¬s i → name i = none → Block a.Public i s := by
  classical
  have all (l : List E) : ∃ s, a.Public s ∧ image name s = u ∧
      ∀ i ∈ l, (∃ v, a.Public v ∧ image name v = u ∧ v i) → s i := by
    induction l with
    | nil =>
      obtain ⟨s,h,z⟩ := g
      exact ⟨s,h,z,by simp⟩
    | cons i l ih =>
      obtain ⟨s,h,e,k⟩ := ih
      by_cases t : ∃ v, a.Public v ∧ image name v = u ∧ v i
      · obtain ⟨v,r,d,m⟩ := t
        refine ⟨_,h.join r,?_,?_⟩
        · funext p; apply propext
          constructor
          · rintro ⟨j,b,o⟩
            exact b.elim (fun w => (congrFun e p).mp ⟨_,w,o⟩)
              (fun w => (congrFun d p).mp ⟨_,w,o⟩)
          intro w
          obtain ⟨j,b,o⟩ := (congrFun e p).mpr w
          exact ⟨j,Or.inl b,o⟩
        intro j b w
        rcases List.mem_cons.mp b with rfl|b
        · exact Or.inr m
        exact Or.inl (k j b w)
      exact ⟨_,h,e,fun j b w =>
        k j ((List.mem_cons.mp b).resolve_left (by rintro rfl;contradiction)) w⟩
  obtain ⟨s,h,e,k⟩ := all hs
  refine ⟨_,h,e,fun i t o z => ⟨h,o,fun r => o (k i t ⟨_,r,?_,Or.inl rfl⟩)⟩⟩
  rw [← e]; funext p; simp [image,add,or_and_right,exists_or,z]

/-- With one owner per public name, h hidden workers and m+1 possible
words per key, eliminating all hidden workers needs at most 1+m(h+1)
words per key. The cut being vetoed may already be nonempty. -/
theorem price (o : Owners name) (hs : List E) (hidden : ∀ i, name i = none → i ∈ hs)
    (w : Width a.Public (Fin (m+1))) :
    Width (project a name) (Fin (m+1 + m*hs.length)) := by
  classical
  intro i u b
  obtain ⟨s,g,r,t⟩ := hiddenMax b.1 hs
  by_cases avail : ∃ x, name x = some i
  · obtain ⟨x,k⟩ := avail
    have d : Block a.Public x s := by
      refine ⟨g,fun y => b.2.1 ((congrFun r i).mp ⟨x,y,k⟩),?_⟩
      intro p
      refine b.2.2 ⟨_,p,?_⟩
      rw [← r]; funext q; simp [image,add,or_and_right,exists_or,k,eq_comm]
    obtain ⟨l,len,away,hit⟩ := barrier w d
    obtain ⟨ys,size,out,gate⟩ := expand (fun i => name i = none) w
      (fun j e z => t j (hidden _ e) z e) away hit hs.length
      ⟨hs,Nat.le_refl _,fun j e _ => hidden j e⟩
    let ports := ys.filterMap name
    have cap : ports.length ≤ m+1 + m*hs.length :=
      Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_trans size (Nat.add_le_add_right len _))
    refine ⟨fun n => ports[n.val]?,?_⟩
    rintro _ ⟨v,h,rfl⟩ ⟨y,f,p⟩
    obtain ⟨j,mj,ne,shown,q⟩ := gate v h x rfl ((o y x i p k) ▸ f)
    cases a : name j with
    | none => contradiction
    | some z =>
      have mem : z ∈ ports := List.mem_filterMap.mpr ⟨j,mj,a⟩
      obtain ⟨n,hz,eq⟩ := List.mem_iff_getElem.mp mem
      refine ⟨⟨n,Nat.lt_of_lt_of_le hz cap⟩,z,
        List.getElem?_eq_some_iff.mpr ⟨hz,eq⟩,?_,j,q,a⟩
      rintro (rfl|e)
      · exact ne (o _ _ _ a k)
      obtain ⟨l,y,d⟩ := (congrFun r z).mpr e
      exact out j mj ((o _ _ _ d a) ▸ y)
  refine ⟨fun _ => none,?_⟩
  rintro _ ⟨_,_,rfl⟩ ⟨x,_,e⟩
  exact (avail ⟨_,e⟩).elim

theorem project_eq (d : Law E K (Fin (m+1))) (name : E → Option P) :
    (expose d name).Public = project (direct d) name := by
  have same (s) : (expose d name).Reach s ↔ (direct d).Reach s := by
    constructor <;> intro h <;> induction h with
    | stop => exact .stop _
    | more _ r ih => exact .more ih r
  funext u; simp only [project,plain]; simp only [Plant.Public,same]; rfl

theorem fanCost {n} (d : Law E K (Fin (m+1))) {name : E → Option (Option (Fin n))}
    (o : Owners name) (hs : List E) (hidden : ∀ i, name i = none → i ∈ hs)
    (eq : (expose d name).Public = (fan n).Public) :
    n ≤ m+1 + m*hs.length := by
  apply fanWidth.mp
  rw [← eq,project_eq]
  exact price o hs hidden (lower d)

end Koto.Pennon
