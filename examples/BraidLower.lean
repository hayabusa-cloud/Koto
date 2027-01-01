import BraidCoalition

/-! A single world can force one serial order per possible last
writer. Each old writer is allowed to tick once or remain idle. -/
namespace Koto.Braid
variable {n : Nat}

abbrev Signal (n : Nat) := Sum (Fin n) (Fin n)
def ticks (u : List (Fin n)) : List (Signal n) := u.map Sum.inl
def probe (a : Fin n) : Signal n := .inr a
def origin (n : Nat) : Nat × Option (Fin n) := (0,none)

def counter (n : Nat) : World (Nat × Option (Fin n)) (Signal n) Bool where
  answer p a := match a with
    | .inl i => decide (p.1+1 = n ∧ p.2 = some i)
    | .inr _ => false
  next p a := match a with
    | .inl _ => (p.1+1,p.2)
    | .inr i => (p.1,some i)

theorem countTicks (u : List (Fin n)) (k : Nat) (h : Option (Fin n)) :
    reach (counter n) (k,h) (ticks u) = (k+u.length,h) := by
  induction u generalizing k with
  | nil => rfl
  | cons a u ih =>
    change reach (counter n) (k+1,h) (ticks u) = _
    rw [ih,List.length_cons,Nat.add_right_comm,Nat.add_assoc]

theorem quiet (u : List (Fin n)) (i : Fin n) (k : Nat) (le : k+u.length ≤ n) :
    replies (counter n) (k,none) (ticks u) = replies (counter n) (k,some i) (ticks u) ↔
      (k+u.length = n → u.getLast? ≠ some i) := by
  induction u generalizing k with
  | nil => simp [ticks,replies]
  | cons a u ih =>
    have e : k+1+u.length = k+(a::u).length := by simp; omega
    have z := ih (k+1) (by omega)
    rw [e] at z
    change (decide (k+1 = n ∧ (none : Option (Fin n)) = some a) :: replies (counter n) (k+1,none) (ticks u) =
      decide (k+1 = n ∧ some i = some a) :: replies (counter n) (k+1,some i) (ticks u)) ↔ _
    rw [List.cons.injEq,z]
    cases u with
    | nil => simp; exact ⟨fun h m z => h m z.symm,fun h m z => h m z.symm⟩
    | cons b u =>
      have h : k+1 ≠ n := by simp at le; omega
      simp [h]

def allTicks (n : Nat) : Language (Signal n) := fun w => ∃ u, u.Nodup ∧ w = ticks u

theorem beforeProbe (u : List (Fin n)) (k l : Nat) :
    replies (counter n) (k,none) (ticks u) = replies (counter n) (l,none) (ticks u) := by
  induction u generalizing k l with
  | nil => rfl
  | cons a u ih =>
    simp [ticks,replies,counter]
    exact ih _ _

theorem oldRights (u : List (Fin n)) (k : Nat) :
    Local (counter n) (allTicks n) (k,none) (ticks u) := by
  induction u generalizing k with
  | nil => trivial
  | cons a u ih =>
    refine ⟨?_,ih _⟩
    rintro _ ⟨w,_,rfl⟩
    refine ⟨beforeProbe w k (k+1),?_,?_⟩
    · rw [countTicks]
      simp [counter]
    change Same _ ((counter n).next (reach (counter n) (k,none) (ticks w)) (Sum.inl a))
      (reach (counter n) (k+1,none) (ticks w))
    rw [countTicks,countTicks,Nat.add_right_comm k 1]
    exact .refl _ _

theorem ticksClosed : Prefixes (allTicks n) := by
  rintro x y ⟨u,nd,e⟩
  let v := u.take x.length
  refine ⟨v,nd.take,?_⟩
  change x = (u.take x.length).map Sum.inl
  rw [List.map_take,← show x ++ y = u.map Sum.inl from e]
  simp

theorem oldIndependent (n : Nat) :
    Compatible (counter n) (origin n) (allTicks n) (allTicks n) := by
  rintro _ ⟨u,_,rfl⟩
  exact (oldRights u 0).apart ticksClosed

def sample (tests : List (List (Fin n))) : Language (Signal n) :=
  fun w => ∃ p, p ∈ tests ∧ ∃ u, u.Sublist p ∧ w = ticks u

theorem sampled {tests : List (List (Fin n))} (i : Fin n)
    (sizes : ∀ p, p ∈ tests → p.length ≤ n)
    (miss : some i ∉ tests.map List.getLast?) :
    Permit (counter n) (sample tests) (origin n) (probe i) := by
  rintro _ ⟨p,m,u,sub,rfl⟩
  have le := Nat.le_trans sub.length_le (sizes p m)
  refine ⟨(quiet u i 0 (by omega)).mpr ?_,?_,?_⟩
  · intro e bad
    have eq := sub.eq_of_length_le (by have := sizes p m; omega)
    exact miss (List.mem_map.mpr ⟨p,m,eq ▸ bad⟩)
  · rfl
  change Same _ ((counter n).next (reach (counter n) (0,none) (ticks u)) (probe i))
      (reach (counter n) (0,some i) (ticks u))
  rw [countTicks,countTicks]
  exact .refl _ _

theorem missed (i : Fin n) :
    ¬ Permit (counter n) (allTicks n) (origin n) (probe i) := by
  intro yes
  let xs := List.finRange n
  let u := xs.erase i ++ [i]
  have nd : xs.Nodup := List.nodup_finRange n
  have clean : u.Nodup := by
    refine List.nodup_append.mpr ⟨nd.erase i,by simp,?_⟩
    intro a h b e
    obtain rfl := List.mem_singleton.mp e
    exact fun eq => nd.not_mem_erase (a:=b) (eq ▸ h)
  have sz : 0 + u.length = n := by
    have e : i ∈ xs := List.mem_finRange _
    simp only [u,List.length_append,List.length_erase_of_mem e,xs,List.length_finRange,List.length_singleton]
    have := i.isLt
    omega
  exact (quiet u i 0 (Nat.le_of_eq sz)).mp (yes _ ⟨_,clean,rfl⟩).1 sz List.getLast?_concat

/-- This bound even allows each test to try every subsequence of
its chosen order. The suite is shared by all probes at the base. -/
theorem orderFloor (tests : List (List (Fin n))) (sizes : ∀ p, p ∈ tests → p.length ≤ n)
    (complete : ∀ i, Permit (counter n) (sample tests) (origin n) (probe i) →
      Permit (counter n) (allTicks n) (origin n) (probe i)) :
    n ≤ tests.length := by
  have sub : (List.finRange n).map some ⊆ tests.map List.getLast? := by
    intro a m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact Classical.byContradiction fun miss => missed i (complete i (sampled i sizes miss))
  have nd : ((List.finRange n).map some).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp
      (fun h e => h (Option.some.inj e)) (List.nodup_finRange _))
  simpa using nd.length_le_of_subset sub

end Koto.Braid
