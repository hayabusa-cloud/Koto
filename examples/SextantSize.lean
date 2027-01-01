import Std

namespace Koto.Sextant

/-- Cardinality without an enumeration in the runtime interface. -/
def Size (X : Type) (k : Nat) :=
  ∃ xs : List X, xs.Nodup ∧ (∀ x, x ∈ xs) ∧ xs.length = k

variable {X Y : Type} {m n : Nat}

def Embeds (X Y : Type) := ∃ f : X → Y, ∀ x y, f x = f y → x = y

theorem cleanMap {f : X → Y} (i : ∀ x y, f x = f y → x = y)
    {xs : List X} (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨k,d⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_,ih d⟩
    intro e
    obtain ⟨y,a,l⟩ := List.mem_map.mp e
    exact k (i _ _ l ▸ a)

theorem embeds (a : Size X m) (b : Size Y n) : Embeds X Y ↔ m ≤ n := by
  classical
  obtain ⟨xs,d,p,rfl⟩ := a
  obtain ⟨ys,e,q,rfl⟩ := b
  constructor
  · rintro ⟨f,i⟩
    simpa using (cleanMap i d).length_le_of_subset (l₂:=ys) (fun {_} _ => q _)
  intro h
  have k (x : X) := List.idxOf_lt_length_of_mem (p x)
  have l (x : X) := Nat.lt_of_lt_of_le (k x) h
  refine ⟨fun x => ys[xs.idxOf x]'(l x),fun x y v => ?_⟩
  have eq := e.eq_of_getElem_eq (l x) (l y) v
  exact (List.getElem_idxOf (k x)).symm.trans
    ((congrArg xs.get (Fin.ext (a:=⟨_,k x⟩) (b:=⟨_,k y⟩) eq)).trans (List.getElem_idxOf (k y)))

theorem Size.unique (a : Size X m) (b : Size X n) : m = n :=
  Nat.le_antisymm ((embeds a b).mp ⟨id,fun _ _ h => h⟩) ((embeds b a).mp ⟨id,fun _ _ h => h⟩)

theorem Size.via (a : Size X m) (f : X → Y) (i : ∀ x y, f x = f y → x = y)
    (s : ∀ y, ∃ x, f x = y) : Size Y m := by
  obtain ⟨xs,d,p,rfl⟩ := a
  refine ⟨xs.map f, cleanMap i d, fun y => ?_,List.length_map f⟩
  obtain ⟨x,rfl⟩ := s y
  exact List.mem_map.mpr ⟨_,p x,rfl⟩

theorem boolSize : Size Bool 2 :=
  ⟨[true,false],by simp,by intro x; cases x <;> simp,rfl⟩

theorem finSize (k : Nat) : Size (Fin k) k :=
  ⟨List.finRange k,List.nodup_finRange k,List.mem_finRange,List.length_finRange⟩

theorem Size.plus (a : Size X m) (b : Size Y n) : Size (X ⊕ Y) (m+n) := by
  obtain ⟨xs,d,p,rfl⟩ := a
  obtain ⟨ys,e,q,rfl⟩ := b
  refine ⟨xs.map Sum.inl ++ ys.map Sum.inr,List.nodup_append.mpr
    ⟨cleanMap (fun _ _ h => Sum.inl.inj h) d,cleanMap (fun _ _ h => Sum.inr.inj h) e,?_⟩,?_,by simp⟩
  · intro a h b k
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
    simp
  rintro (x|y)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,p x,rfl⟩)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_,q y,rfl⟩)

theorem Size.times (a : Size X m) (b : Size Y n) : Size (X × Y) (m*n) := by
  obtain ⟨xs,d,p,rfl⟩ := a
  obtain ⟨ys,e,q,rfl⟩ := b
  let row := fun x : X => ys.map (Prod.mk x)
  have mem (l : List X) (x : X) (y : Y) : (x,y) ∈ l.flatMap row ↔ x ∈ l := by
    simp [row,q]
  refine ⟨xs.flatMap row,?_,fun z => (mem xs _ _).mpr (p z.1),?_⟩
  · clear p
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      obtain ⟨k,l⟩ := List.nodup_cons.mp d
      refine List.nodup_append.mpr ⟨cleanMap (fun _ _ h => (Prod.mk.inj h).2) e,ih l,?_⟩
      rintro z hz _ hy rfl
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
      exact k ((mem _ _ _).mp hy)
  clear d p
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    simp [row]

theorem Size.power (b : Size Y n) (k : Nat) : Size (Fin k → Y) (n^k) := by
  induction k with
  | zero =>
    let f : Fin 0 → Y := Fin.elim0
    exact ⟨[f],by simp,fun g => List.mem_singleton.mpr
      (funext fun i => Fin.elim0 i),by simp⟩
  | succ k ih =>
    rw [Nat.pow_succ]
    let f : (Fin k → Y) × Y → Fin (k+1) → Y := fun p => Fin.cases p.2 p.1
    apply (ih.times b).via f
    · intro x y e
      exact Prod.ext (funext fun i => by simpa [f] using congrFun e i.succ)
        (by simpa [f] using congrFun e 0)
    intro g
    refine ⟨(fun i => g i.succ,g 0),funext ?_⟩
    intro i
    cases i using Fin.cases <;> simp [f]

end Koto.Sextant
