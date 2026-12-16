import Proof.PortReceiptReplay

/-! A single hidden assignment has to meet all the requests in a demand.
    Capacities give an exact test without retaining that assignment. -/
namespace Koto.Port.Cut.Handoff.Receipts

abbrev Mask := Nat → Bool
def group (xs : List Nat) : Mask := xs.contains
def union (a b : Mask) : Mask := fun i => a i || b i
def inter (a b : Mask) : Mask := fun i => a i && b i
def single (a : Nat) : Mask := fun i => i == a
def empty : Mask := fun _ => false
def full : Mask := fun _ => true
abbrev Sub (a b : Mask) := ∀ i, a i = true → b i = true

structure Capacity where
  ok : Bool
  atSet : Mask → Nat

namespace Capacity
variable (r : Capacity)

def add (a : Nat) : Capacity :=
  ⟨r.ok, fun u => r.atSet u + if u a then 1 else 0⟩

def take (c : Mask) : Capacity :=
  ⟨r.ok && decide (0 < r.atSet c), fun u => min (r.atSet u) (r.atSet (union u c) - 1)⟩

def step : TrafficEvent → Capacity
  | .send a => r.add a
  | .retire ms => r.take (group ms)

structure Lawful : Prop where
  zero : r.atSet empty = 0
  mono : ∀ {a b}, Sub a b → r.atSet a ≤ r.atSet b
  submod : ∀ a b, r.atSet (union a b) + r.atSet (inter a b) ≤ r.atSet a + r.atSet b

theorem add_lawful (ok : r.Lawful) (a : Nat) : (r.add a).Lawful := by
  constructor
  · simp only [add,ok.zero]; rfl
  · intro u v h
    have base := ok.mono h
    have imp := h a
    simp only [add]
    split <;> split <;> first | omega | grind
  · intro u v
    have := ok.submod u v
    simp only [add]
    have eu : union u v a = (u a || v a) := rfl
    have ei : inter u v a = (u a && v a) := rfl
    rw [eu,ei]
    cases u a <;> cases v a <;> simp <;> omega

private theorem joined (a b : Mask) : Sub b (union a b) := by
  intro i hi
  simp [union,hi]

theorem take_lawful (ok : r.Lawful) (c : Mask) (existsC : 0 < r.atSet c) : (r.take c).Lawful := by
  constructor
  · simp [take,ok.zero]
  · intro a b h
    have h' : Sub (union a c) (union b c) := by
      intro i
      simp only [union,Bool.or_eq_true]
      exact Or.imp (h i) id
    simp only [take]
    have := ok.mono h
    have := ok.mono h'
    omega
  · intro a b
    have s := ok.submod a b
    have t := ok.submod (union a c) b
    have u := ok.submod a (union b c)
    have v := ok.submod (union a c) (union b c)
    have tab : union (union a c) b = union (union a b) c := by funext; simp [union,Bool.or_comm,Bool.or_left_comm]
    have uab : union a (union b c) = union (union a b) c := by funext; simp [union,Bool.or_assoc]
    have vab : union (union a c) (union b c) = union (union a b) c := by
      funext i; simp only [union]; cases a i <;> cases b i <;> cases c i <;> rfl
    have ab : inter (union a c) (union b c) = union (inter a b) c := by
      funext i; simp only [inter,union]; cases a i <;> cases b i <;> cases c i <;> rfl
    rw [tab] at t
    rw [uab] at u
    rw [vab,ab] at v
    have p := ok.mono (a := inter a b) (b := inter (union a c) b) (by
      intro i; simp [inter,union]; grind)
    have q := ok.mono (a := inter a b) (b := inter a (union b c)) (by
      intro i; simp [inter,union]; grind)
    have ha := ok.mono (joined a c)
    have hb := ok.mono (joined b c)
    have hu := ok.mono (joined (union a b) c)
    have hi := ok.mono (joined (inter a b) c)
    let lim := (r.take c).atSet
    have lo (x) : lim x ≤ r.atSet x ∧ lim x ≤ r.atSet (union x c) - 1 :=
      ⟨Nat.min_le_left ..,Nat.min_le_right ..⟩
    have ub := lo (union a b)
    have ib := lo (inter a b)
    change lim (union a b) + lim (inter a b) ≤ min _ _ + min _ _
    have la : lim (union a b) + lim (inter a b) ≤ r.atSet a + min (r.atSet b) (r.atSet (union b c) - 1) := by
      rw [Nat.min_def]
      split <;> omega
    have lb : lim (union a b) + lim (inter a b) ≤ (r.atSet (union a c) - 1) + min (r.atSet b) (r.atSet (union b c) - 1) := by
      rw [Nat.min_def]
      split <;> omega
    rw [Nat.min_def]
    split
    · exact la
    · exact lb

def Fits (d : List Nat) := ∀ u, d.countP u ≤ r.atSet u

end Capacity

def capacity (h : History) : Capacity :=
  h.foldl Capacity.step ⟨true, fun _ => 0⟩

theorem next (h : History) (e) : capacity (h ++ [e]) = (capacity h).step e := by
  simp [capacity]

namespace Capacity
variable {r : Capacity} {d : List Nat}

private theorem counts (a b : Mask) (xs : List Nat) :
    xs.countP (union a b) + xs.countP (inter a b) = xs.countP a + xs.countP b := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    simp only [List.countP_cons]
    rw [show union a b x = (a x || b x) from rfl,show inter a b x = (a x && b x) from rfl]
    cases a x <;> cases b x <;> simp <;> omega

private theorem tight (law : r.Lawful) (fit : r.Fits d) (ms : List Nat)
    (none : ∀ a ∈ ms, ¬ r.Fits (a :: d)) :
    ∃ u, Sub (group ms) u ∧ r.atSet u = d.countP u := by
  induction ms with
  | nil => exact ⟨empty,by simp [group,Sub],law.zero.trans (List.countP_eq_zero.mpr (by simp [empty])).symm⟩
  | cons a ms ih =>
    obtain ⟨u,sub,eq⟩ := ih fun i hi => none i (List.mem_cons_of_mem _ hi)
    obtain ⟨v,h⟩ := Classical.not_forall.mp (none a List.mem_cons_self)
    rw [List.countP_cons] at h
    have hit : v a = true := by
      apply Classical.byContradiction
      intro miss
      simp [miss,fit v] at h
    have ev : r.atSet v = d.countP v := by
      rw [ite_eq_left hit] at h
      have := fit v
      omega
    refine ⟨union u v,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp (List.contains_iff_mem.mp hi) with rfl | old
      · simp [union,hit]
      · simp [union,sub i (List.contains_iff_mem.mpr old)]
    · have bound := law.submod u v
      have a := fit (union u v)
      have b := fit (inter u v)
      have c := counts u v d
      omega

/-- The report can be assigned one particular live class while reserving
    all of d. Otherwise a single tight union excludes every candidate. -/
theorem reserve (law : r.Lawful) {ms} (positive : 0 < r.atSet (group ms))
    (fit : (r.take (group ms)).Fits d) :
    ∃ a ∈ ms, r.Fits (a :: d) := by
  apply Classical.byContradiction
  intro no
  have base : r.Fits d := fun u => Nat.le_trans (fit u) (Nat.min_le_left ..)
  obtain ⟨u,sub,eq⟩ := tight law base ms (fun a ha ok => no ⟨a,ha,ok⟩)
  have bound := Nat.le_trans (fit u) (Nat.min_le_right ..)
  have fixed : union u (group ms) = u := by
    funext i
    simp only [union]
    cases e : group ms i with
    | false => simp
    | true => simp [sub i e]
  change d.countP u ≤ r.atSet (union u (group ms)) - 1 at bound
  rw [fixed] at bound
  have := law.mono sub
  omega

theorem before_issue (law : r.Lawful) {a} (fit : (r.add a).Fits d) :
    r.Fits (d.erase a) := by
  intro u
  by_cases ha : a ∈ d
  · have g := fit u
    rw [(List.perm_cons_erase ha).countP_eq u,List.countP_cons] at g
    exact Nat.le_of_add_le_add_right g
  · rw [List.erase_of_not_mem ha]
    let v : Mask := fun i => u i && i != a
    have same : d.countP u = d.countP v := by
      apply List.countP_congr
      intro i hi
      have ne : i ≠ a := by rintro rfl; contradiction
      simp [v,ne]
    have sub : Sub v u := fun _ ok => (Bool.and_eq_true_iff.mp ok).1
    rw [same]
    apply Nat.le_trans _ (law.mono sub)
    have g := fit v
    simpa [add,show v a = false by simp [v]] using g

end Capacity

section
open Classical

noncomputable def amount (h : History) (s : Stock) (u : Mask) :=
  (List.range h.length).countP fun i => decide (s i) && (message h i).any u

variable {h : History} {s : Stock}

theorem msg_iff (x i : Nat) : message h x = some i ↔ h[x]? = some (.send i) := by
  unfold message
  split <;> simp_all

theorem positive_iff {u : Mask} :
    0 < amount h s u ↔ ∃ i a, s i ∧ h[i]? = some (.send a) ∧ u a = true := by
  rw [amount,List.countP_pos_iff]
  constructor
  · rintro ⟨i,_,ok⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    cases e : message h i with
    | none => simp [e] at ok
    | some a => exact ⟨i,a,ok.1,(msg_iff i a).mp e,by simpa [e] using ok.2⟩
  · rintro ⟨i,a,live,sent,hit⟩
    exact ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp sent).choose,
      by simp [live,(msg_iff i a).mpr sent,hit]⟩

theorem amount_mono {u v : Mask} (sub : Sub u v) : amount h s u ≤ amount h s v := by
  unfold amount
  induction List.range h.length with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    rw [List.countP_cons,List.countP_cons]
    have imp : (decide (s i) && (message h i).any u) = true →
               (decide (s i) && (message h i).any v) = true := by
      cases message h i <;> simp; grind
    split <;> split <;> first | omega | grind

private theorem extend_amount (e : TrafficEvent) (u : Mask) :
    amount (h ++ [e]) s u = amount h s u +
      if decide (s h.length) && (message [e] 0).any u then 1 else 0 := by
  simp only [amount,List.length_append,List.length_singleton,List.range_succ,List.countP_append,
    List.countP_singleton,message,List.getElem?_append_right (Nat.le_refl h.length),Nat.sub_self]
  congr 1
  apply List.countP_congr
  intro i hi
  rw [List.getElem?_append_left (List.mem_range.mp hi)]

theorem issue_amount (h : History) (s : Stock) (a : Nat) (u : Mask) :
    amount (h ++ [.send a]) (fun i => s i ∨ i = h.length) u =
    amount h s u + if u a then 1 else 0 := by
  rw [extend_amount]
  simp only [message,List.getElem?_cons_zero,or_true,decide_true,Bool.true_and,Option.any_some]
  congr 1
  apply List.countP_congr
  intro i hi
  simp [Nat.ne_of_lt (List.mem_range.mp hi)]

theorem take_amount {x a} (ms) (live : s x) (sent : h[x]? = some (.send a)) (u : Mask) :
    amount h s u = amount (h ++ [.retire ms]) (fun y => s y ∧ y ≠ x) u +
      if u a then 1 else 0 := by
  have mem := List.mem_range.mpr (List.getElem?_eq_some_iff.mp sent).choose
  rw [extend_amount]
  have dead : message [.retire ms] 0 = none := rfl
  simp only [dead,Option.any_none,Bool.and_false,Bool.false_eq_true,↓reduceIte,Nat.add_zero,amount]
  rw [(List.perm_cons_erase mem).countP_eq _,(List.perm_cons_erase mem).countP_eq _,
    List.countP_cons,List.countP_cons]
  simp only [live,(msg_iff x a).mpr sent,Option.any_some,decide_true,Bool.true_and,ne_eq,
    not_true_eq_false,and_false,decide_false,Bool.false_and,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
  congr 1
  apply List.countP_congr
  intro i hi
  have ne : i ≠ x := by rintro rfl; exact List.nodup_range.not_mem_erase hi
  simp [ne]

end

variable {h : History} {s : Stock}

/-- One reachable stock covers the entire demand. In particular the
    singleton masks test the multiplicity requested from each class. -/
def Covers (h : History) (s : Stock) (d : List Nat) :=
  ∀ u, d.countP u ≤ amount h s u

theorem sound (run : Run h s) :
    (capacity h).ok = true ∧ ∀ u, amount h s u ≤ (capacity h).atSet u := by
  induction run with
  | empty => exact ⟨rfl,fun _ => Nat.le_refl _⟩
  | issue old a ih =>
    rw [next]
    refine ⟨ih.1,fun u => ?_⟩
    rw [issue_amount]
    exact Nat.add_le_add_right (ih.2 u) _
  | @take h s old x a ms live sent hit ih =>
    have mem : group ms a = true := List.contains_iff_mem.mpr hit
    have pos := Nat.lt_of_lt_of_le (positive_iff.mpr ⟨x,a,live,sent,mem⟩) (ih.2 _)
    rw [next]
    refine ⟨by simp [Capacity.step,Capacity.take,ih.1,pos],fun u => ?_⟩
    let v := union u (group ms)
    have grow : Sub u v := by intro i hi; simp [v,union,hi]
    have sub := amount_mono (h := h ++ [.retire ms]) (s := fun y => s y ∧ y ≠ x) grow
    have first := ih.2 u
    have second := ih.2 v
    rw [take_amount ms live sent u] at first
    rw [take_amount ms live sent v,ite_eq_left (show v a = true by simp [v,union,mem])] at second
    change _ ≤ min ((capacity h).atSet u) ((capacity h).atSet v - 1)
    omega

theorem snoc_induction {P : History → Prop} (h : History) (base : P [])
    (step : ∀ h e, P h → P (h ++ [e])) : P h := by
  suffices ∀ l : History, P l.reverse from by simpa using this h.reverse
  intro l
  induction l with
  | nil => exact base
  | cons e l ih => simpa using step l.reverse e ih

theorem capacity_complete (h : History) (ok : (capacity h).ok = true) :
    (capacity h).Lawful ∧ ∀ d, (capacity h).Fits d → ∃ s, Run h s ∧ Covers h s d := by
  induction h using snoc_induction with
  | base =>
    refine ⟨⟨rfl,fun _ => Nat.le_refl _,fun _ _ => Nat.le_refl _⟩,fun d fit =>
      ⟨_,Run.empty,fun u => fit u⟩⟩
  | step h e ih =>
    rw [next] at ok ⊢
    cases e with
    | send a =>
      obtain ⟨law,prev⟩ := ih ok
      refine ⟨Capacity.add_lawful _ law a,fun d fit => ?_⟩
      obtain ⟨s,run,covers⟩ := prev _ (Capacity.before_issue (a := a) law fit)
      refine ⟨_,run.issue a,fun u => ?_⟩
      rw [issue_amount]
      have := covers u
      by_cases ha : a ∈ d
      · rw [(List.perm_cons_erase ha).countP_eq u,List.countP_cons]
        omega
      · rw [List.erase_of_not_mem ha] at this
        omega
    | retire ms =>
      simp only [Capacity.step,Capacity.take,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨law,prev⟩ := ih ok.1
      refine ⟨Capacity.take_lawful _ law _ ok.2,fun d fit => ?_⟩
      obtain ⟨a,mem,prior⟩ := Capacity.reserve law ok.2 fit
      obtain ⟨s,run,covers⟩ := prev _ prior
      have pos : 0 < amount h s (single a) := by
        have := covers (single a)
        simp [single] at this ⊢
        omega
      obtain ⟨x,b,live,sent,hit⟩ := positive_iff.mp pos
      have : b = a := beq_iff_eq.mp hit
      subst b
      refine ⟨_,run.take x a ms live sent mem,fun u => ?_⟩
      have le := covers u
      rw [take_amount ms live sent,List.countP_cons] at le
      exact Nat.le_of_add_le_add_right le

/-- The capacity test simultaneously reserves all of d in one legal replay. -/
theorem reserve_iff (h : History) (d : List Nat) :
    ((capacity h).ok = true ∧ (capacity h).Fits d) ↔ ∃ s, Run h s ∧ Covers h s d := by
  constructor
  · rintro ⟨ok,fit⟩
    exact (capacity_complete h ok).2 d fit
  · rintro ⟨s,run,covers⟩
    exact ⟨(sound run).1,fun u => Nat.le_trans (covers u) ((sound run).2 u)⟩

theorem ok_iff (h : History) : (capacity h).ok = true ↔ ∃ s, Run h s := by
  constructor
  · intro ok
    obtain ⟨s,run,_⟩ := (capacity_complete h ok).2 [] (fun _ => Nat.zero_le _)
    exact ⟨s,run⟩
  · rintro ⟨s,run⟩
    exact (sound run).1

theorem label_iff (ok : (capacity h).ok = true) (i : Nat) :
    0 < (capacity h).atSet (single i) ↔ ∃ x, Possible h x ∧ message h x = some i := by
  constructor
  · intro pos
    obtain ⟨law,prev⟩ := capacity_complete h ok
    have fit : (capacity h).Fits [i] := by
      intro u
      rw [List.countP_singleton]
      split
      · rename_i hi
        exact Nat.le_trans pos (law.mono (a := single i) (by simp [Sub,single,hi]))
      · exact Nat.zero_le _
    obtain ⟨s,run,covers⟩ := prev _ fit
    have p := covers (single i)
    rw [List.countP_singleton,ite_eq_left (show single i i = true by simp [single])] at p
    obtain ⟨x,a,live,sent,hit⟩ := positive_iff.mp p
    have : a = i := beq_iff_eq.mp hit
    subst a
    exact ⟨x,(replay_iff h x).mpr ⟨s,run,live⟩,(msg_iff x i).mpr sent⟩
  · rintro ⟨x,p,m⟩
    obtain ⟨s,run,live⟩ := (replay_iff h x).mp p
    exact Nat.lt_of_lt_of_le (positive_iff.mpr ⟨x,i,live,(msg_iff x i).mp m,by simp [single]⟩)
      ((sound run).2 _)

private theorem fill (us : List Nat) (n : Nat) {r : Capacity} (law : r.Lawful)
    (bound : n ≤ r.atSet (group us)) :
    ∃ d, r.Fits d ∧ d.countP (group us) = n := by
  induction n generalizing r with
  | zero => exact ⟨[],fun _ => Nat.zero_le _,rfl⟩
  | succ n ih =>
    have pos : 0 < r.atSet (group us) := by omega
    have eq : union (group us) (group us) = group us := by funext; simp [union]
    have le : n ≤ (r.take (group us)).atSet (group us) := by simp only [Capacity.take,eq]; omega
    obtain ⟨d,fit,size⟩ := ih (Capacity.take_lawful _ law _ pos) le
    obtain ⟨i,mem,old⟩ := Capacity.reserve law pos fit
    exact ⟨i :: d,old,by rw [List.countP_cons,size,ite_eq_left (show group us i = true from
      List.contains_iff_mem.mpr mem)]⟩

/-- Every capacity is attained, though different sets may require different runs. -/
theorem maximum {h : History} (ok : (capacity h).ok = true) (us : List Nat) :
    (∀ s, Run h s → amount h s (group us) ≤ (capacity h).atSet (group us)) ∧
    ∃ s, Run h s ∧ amount h s (group us) = (capacity h).atSet (group us) := by
  obtain ⟨law,existsD⟩ := capacity_complete h ok
  obtain ⟨d,fit,size⟩ := fill us _ law (Nat.le_refl _)
  obtain ⟨s,run,covers⟩ := existsD d fit
  exact ⟨fun _ r => (sound r).2 _,s,run,Nat.le_antisymm ((sound run).2 _) (size ▸ covers _)⟩

theorem total {h : History} {s} (run : Run h s) : amount h s full = (capacity h).atSet full := by
  induction run with
  | empty => rfl
  | issue old i ih =>
    rw [issue_amount,next,ih]
    rfl
  | take old x a ms live sent hit ih =>
    rw [take_amount ms live sent] at ih
    rw [next]
    have eq : union full (group ms) = full := by funext; simp [union,full]
    simp only [full,↓reduceIte] at ih
    simp only [Capacity.step,Capacity.take,eq]
    rw [← ih]
    omega

end Koto.Port.Cut.Handoff.Receipts
