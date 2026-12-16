import Proof.PortMessage

/-! A worker knows which two moves were offered. The other worker knows
    the selection and the side. The candidate pair may be lost later. -/
namespace Retention
open Koto.Port.Cut.Handoff
variable {n : Nat}

abbrev Code (n : Nat) := Fin n → Bool → Nat
abbrev Pair (n : Nat) := Fin n × Fin n × Bool

def move (x : Pair n) := if x.2.2 then x.2.1 else x.1

def menu (n) : Views (Pair n) :=
  ⟨fun x => [(move x).val,x.2.2.toNat],fun x => [x.1.val,x.2.1.val],fun x => [(move x).val]⟩

def missing (n) : Views (Fin n × Bool) :=
  ⟨fun x => [x.1.val,x.2.toNat],fun _ => [],fun x => [x.1.val]⟩

def Today (f : Code n) := ∀ i j, f i false = f j true → i = j
def Later (f : Code n) := ∀ i j b c, f i b = f j c → i = j
def Fits (k : Nat) (f : Code n) := ∀ i b, f i b < k
def emit (f : Code n) (send : Nat → Nat) : Code n := fun i b => send (f i b)

theorem now_iff (f : Code n) :
    (menu n).Works (fun x => f (move x) x.2.2) ↔ Today f := by
  constructor
  · intro h i j same
    exact Fin.ext (List.cons.inj (h.2 (i,j,false) (i,j,true) rfl same)).1
  · intro h
    constructor
    · rintro ⟨i,j,b⟩ ⟨k,l,c⟩
      cases b <;> cases c <;> simp [menu,move,← Fin.ext_iff] <;> grind
    · rintro ⟨i,j,b⟩ ⟨k,l,c⟩
      unfold Today at h
      cases b <;> cases c <;> simp [menu,move,← Fin.ext_iff] <;> grind

theorem later_iff (f : Code n) :
    (missing n).Works (fun x => f x.1 x.2) ↔ Later f := by
  constructor
  · intro h i j b c same
    exact Fin.ext (List.cons.inj (h.2 (i,b) (j,c) rfl same)).1
  · intro h
    constructor
    · rintro ⟨i,b⟩ ⟨j,c⟩
      cases b <;> cases c <;> simp [missing,← Fin.ext_iff] <;> grind
    · exact fun x y _ same => congrArg (fun i : Fin n => [i.val]) (h _ _ _ _ same)

private theorem unique (f : Fin n → Nat) (inj : ∀ i j, f i = f j → i = j) :
    ((List.finRange n).map f).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact (List.nodup_finRange n).imp fun {i j} ne eq => ne (inj i j eq)

private theorem bound {m k} (g : Fin m → Nat) (fit : ∀ i, g i < k)
    (inj : ∀ i j, g i = g j → i = j) : m ≤ k := by
  have sub : (List.finRange m).map g ⊆ List.range k := fun _ h => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (fit i)
  simpa using (unique g inj).length_le_of_subset sub

theorem minimum {f : Code n} {k} (later : Later f) (fit : Fits k f) : n ≤ k :=
  bound (fun i => f i false) (fun i => fit i false) fun i j => later i j false false

/-- A minimum record preserves the move but must forget the side. -/
theorem forgets {f : Code n} (later : Later f) (fit : Fits n f) (i : Fin n) :
    f i false = f i true := by
  let g := fun j => f j false
  by_cases same : f i false = f i true
  · exact same
  have fresh : f i true ∉ (List.finRange n).map g := by
    intro hit
    obtain ⟨j,_,eq⟩ := List.mem_map.mp hit
    have := later j i false true eq
    subst j
    exact same eq
  have nodup := List.nodup_cons.mpr ⟨fresh,unique g (fun j k => later j k false false)⟩
  have sub : f i true :: (List.finRange n).map g ⊆ List.range n := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | xs
    · exact List.mem_range.mpr (fit _ _)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp xs
    exact List.mem_range.mpr (fit _ _)
  have := nodup.length_le_of_subset sub
  simp at this
  omega

/-- Even the old rule now costs at least n messages. -/
theorem wire {f : Code n} (later : Later f) (fit : Fits n f) (send : Nat → Nat) {m}
    (works : Today (emit f send)) (small : Fits m (emit f send)) : n ≤ m := by
  refine bound (fun i => send (f i false)) (fun i => small i false) ?_
  intro i j eq
  rw [forgets later fit j] at eq
  exact works i j eq

private theorem alternatives (size : 3 ≤ n) (i : Fin n) :
    ∃ j k : Fin n, i ≠ j ∧ j ≠ k ∧ k ≠ i := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  have ab : a ≠ b := by simp [a,b]
  have ac : a ≠ c := by simp [a,c]
  have bc : b ≠ c := by simp [b,c]
  by_cases zero : i = a
  · exact ⟨b,c,by rwa [zero],bc,by rw [zero]; exact ac.symm⟩
  by_cases one : i = b
  · exact ⟨a,c,zero,ac,by rw [one]; exact bc.symm⟩
  exact ⟨a,b,zero,ab,Ne.symm one⟩

/-- The path from one side of i to the other has three edges. -/
theorem separates {g : Code n} (size : 3 ≤ n) (works : Today g) (bit : Fits 2 g) (i) :
    g i false ≠ g i true := by
  obtain ⟨j,k,ij,jk,ki⟩ := alternatives size i
  have a := mt (works i j) ij
  have b := mt (works k j) (Ne.symm jk)
  have c := mt (works k i) ki
  have := bit i false
  have := bit i true
  have := bit j true
  have := bit k false
  omega

/-- Binary messages now and recovery later require at least 2n records. -/
theorem cache {f : Code n} (size : 3 ≤ n) (later : Later f) {k} (fit : Fits k f)
    (send : Nat → Nat) (works : Today (emit f send)) (bit : Fits 2 (emit f send)) :
    2 * n ≤ k := by
  let index (a : Fin (2*n)) : Fin n := ⟨a.val/2,by omega⟩
  let side (a : Fin (2*n)) := a.val%2 == 1
  refine bound (fun i => f (index i) (side i)) (fun i => fit _ _) ?_
  intro i j eq
  have moveEq := later (index i) (index j) _ _ eq
  have sideEq : side i = side j := by
    rw [← moveEq] at eq
    have ne : f (index i) false ≠ f (index i) true :=
      fun same => separates size works bit _ (congrArg send same)
    cases a : side i <;> cases b : side j <;> grind
  simp [index,Fin.ext_iff] at moveEq
  have pos : i.val%2 = 1 ↔ j.val%2 = 1 := by simpa [side] using congrArg (· = true) sideEq
  apply Fin.ext
  have := Nat.mod_add_div i.val 2
  have := Nat.mod_add_div j.val 2
  omega

def selected : Code n := fun i _ => i.val
def full : Code n := fun i b => 2 * i.val + b.toNat

theorem cheapest (n : Nat) :
    Fits n (@selected n) ∧ Later (@selected n) ∧ Today (@selected n) :=
  ⟨fun i _ => i.isLt,fun _ _ _ _ h => Fin.ext h,fun _ _ h => Fin.ext h⟩

theorem both (n : Nat) :
    Fits (2*n) (@full n) ∧ Later (@full n) ∧
    Today (emit (@full n) (· % 2)) ∧ Fits 2 (emit (@full n) (· % 2)) ∧
    emit (@full n) (· / 2) = selected := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i b
    cases b <;> simp [full] <;> omega
  · intro i j b c h
    apply Fin.ext
    cases b <;> cases c <;> simp [full] at h <;> omega
  · intro i j h
    simp [emit,full] at h
  · exact fun _ _ => Nat.mod_lt _ (by decide)
  · funext i b
    cases b <;> simp [emit,full,selected] <;> omega

/-- The same saved record serves both rules. A later answer may use
    the record itself, with no further bound on that transmission. -/
def Possible (n k m : Nat) := ∃ (f : Code n) (send : Nat → Nat),
  Fits k f ∧ Later f ∧ Fits m (emit f send) ∧ Today (emit f send)

private theorem slots {k} {xs : List Nat} (ok : xs.Nodup) (fit : ∀ i ∈ xs, i < k) :
    xs.length ≤ k := by
  have sub : xs ⊆ List.range k := fun _ mem => List.mem_range.mpr (fit _ mem)
  simpa using ok.length_le_of_subset sub

private theorem parts (xs : List (Fin n)) (p : Fin n → Bool) :
    (xs.filter p).length + (xs.filter fun i => !(p i)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases eq : p x <;> simp [eq] <;> omega

/-- Count the records that preserve the side. The other moves each
    require a private symbol. No split move can reuse those symbols. -/
private theorem price {k m : Nat} {f : Code n} {send}
    (fit : Fits k f) (later : Later f)
    (small : Fits m (emit f send)) (works : Today (emit f send)) :
    n ≤ m ∨ 2*n+2 ≤ k+m := by
  let xs := List.finRange n
  let same := fun i => f i false == f i true
  let single := xs.filter same
  let double := xs.filter fun i => !(same i)
  let g := emit f send
  have total : single.length + double.length = n := by
    simpa [single,double,xs] using parts xs same
  have one {i} (hi : i ∈ single) : f i false = f i true :=
    beq_iff_eq.mp (List.mem_filter.mp hi).2
  have two {i} (hi : i ∈ double) : f i false ≠ f i true := by
    simpa [same] using (List.mem_filter.mp hi).2
  have saved : n + double.length ≤ k := by
    let left := xs.map fun i => f i false
    let right := double.map fun i => f i true
    have distinct : (left ++ right).Nodup := by
      refine List.nodup_append.mpr ⟨unique _ (fun i j => later i j false false),?_,?_⟩
      · have uniq := unique (fun i => f i true) (fun i j => later i j true true)
        exact uniq.sublist (List.Sublist.map _ (List.filter_sublist ..))
      · intro a ha b hb eq
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
        have := later i j false true eq
        subst i
        exact two hj eq
    have bound : (left ++ right).length ≤ k := by
      apply slots distinct
      intro i hi
      rcases List.mem_append.mp hi with h | h <;>
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp h <;> exact fit _ _
    simpa [left,right,xs] using bound
  let reserved := single.map fun i => g i false
  have uniq : reserved.Nodup := by
    unfold reserved
    rw [List.Nodup,List.pairwise_map]
    have nd : single.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
    apply List.Pairwise.imp_of_mem _ nd
    intro i j hi hj ne eq
    apply ne
    apply works
    change g i false = g j true
    exact eq.trans (congrArg send (one hj))
  have fitR : ∀ a ∈ reserved, a < m := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact small _ _
  have fresh (i) (hi : i ∈ double) (b) : g i b ∉ reserved := by
    intro hit
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp hit
    have other : i ≠ j := by rintro rfl; exact two hi (one hj)
    cases b with
    | false => exact other (works i j (eq.symm.trans (congrArg send (one hj))))
    | true => exact other (works j i eq).symm
  have size : reserved.length = single.length := List.length_map _
  cases e : double with
  | nil =>
    have := slots uniq fitR
    simp [e] at total
    omega
  | cons i tail =>
    have ih : i ∈ double := by simp [e]
    have a := List.nodup_cons.mpr ⟨fresh i ih false,uniq⟩
    have fits : ∀ x ∈ g i false :: reserved, x < m := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact small _ _
      · exact fitR x h
    cases tail with
    | nil =>
      have := slots a fits
      simp [e] at total
      simp only [List.length_cons] at this
      omega
    | cons j rest =>
      have jh : j ∈ double := by simp [e]
      have nd : double.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
      have ne : i ≠ j := by
        rw [e] at nd
        exact fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
      have extra : g j true ∉ g i false :: reserved := by
        intro hit
        rcases List.mem_cons.mp hit with eq | h
        · exact ne (works i j eq.symm)
        · exact fresh j jh true h
      have l : (g j true :: g i false :: reserved).length ≤ m := by
        apply slots (List.nodup_cons.mpr ⟨extra,a⟩)
        intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact small _ _
        · exact fits x h
      simp only [List.length_cons] at l
      omega

/-- Use one record for each of the first u moves. In the remaining
    records keep the side too. Only the side crosses the wire for them. -/
private theorem mixed {k m u : Nat} (lt : u < n) (room : 2*n ≤ k+u)
    (symbols : u+2 ≤ m) : Possible n k m := by
  let f : Code n := fun i b => if i.val < u then i.val else u+2*(i.val-u)+b.toNat
  let send := fun x => if x < u then x else u+(x-u)%2
  have output (i : Fin n) (b) :
      emit f send i b = if i.val < u then i.val else u+b.toNat := by
    by_cases h : i.val < u
    · simp [emit,send,f,h]
    · have ge : ¬ u+2*(i.val-u)+b.toNat < u := by omega
      simp only [emit,send,f,ite_eq_right h,ite_eq_right ge]
      cases b <;> simp <;> omega
  refine ⟨f,send,?_,?_,?_,?_⟩
  · intro i b
    cases b <;> simp [f] <;> split <;> omega
  · intro i j b c eq
    apply Fin.ext
    cases b <;> cases c <;> simp [f] at eq <;> split at eq <;> split at eq <;> omega
  · intro i b
    rw [output]
    cases b <;> simp <;> split <;> omega
  · intro i j eq
    rw [output,output] at eq
    simp at eq
    apply Fin.ext
    split at eq <;> split at eq <;> omega

theorem possible_iff {k m} (size : 2 ≤ n) :
    Possible n k m ↔ n ≤ k ∧ 2 ≤ m ∧ (n ≤ m ∨ 2*n+2 ≤ k+m) := by
  constructor
  · rintro ⟨f,send,fit,later,small,works⟩
    refine ⟨minimum later fit,?_,price fit later small works⟩
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    have ne := mt (works i j) (by simp [i,j])
    have := small i false
    have := small j true
    omega
  · rintro ⟨room,two,budget⟩
    by_cases many : n ≤ m
    · obtain ⟨fit,later,works⟩ := cheapest n
      exact ⟨selected,id,fun i b => Nat.lt_of_lt_of_le (fit i b) room,later,
        fun i b => Nat.lt_of_lt_of_le (fit i b) many,works⟩
    exact mixed (u := m-2) (by omega) (by omega) (by omega)

#print axioms now_iff
#print axioms later_iff
#print axioms minimum
#print axioms forgets
#print axioms wire
#print axioms separates
#print axioms cache
#print axioms cheapest
#print axioms both
#print axioms possible_iff

end Retention
