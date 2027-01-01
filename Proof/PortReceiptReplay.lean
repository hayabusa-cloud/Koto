import Proof.PortReceipts

/-! A run can only retire a live occurrence. The checker is complete for
    these runs with exactly one pair per report. -/
namespace Koto.Port.Cut.Handoff.Receipts

variable (h : History) (f : Nat → Nat)

/-- When the reached set is closed the remaining pairs can follow in
    any order. A repeated occurrence in the list adds no new choice. -/
private theorem stable (xs : List Nat) (c : Closed h f xs) (order : List Nat) :
    Closed h f (order.foldl (extend h f) xs) := by
  induction order generalizing xs with
  | nil => exact c
  | cons i tail ih =>
    apply ih
    unfold extend
    split
    · rename_i enabled
      obtain ⟨valid,available⟩ := Bool.and_eq_true_iff.mp enabled
      obtain ⟨y,hy,edge⟩ := List.any_eq_true.mp available
      have mem := c i (List.contains_iff_mem.mp valid) y hy edge
      intro j hj x hx ex
      have hxs : x ∈ xs := by
        rcases List.mem_cons.mp hx with rfl | t
        · exact mem
        · exact t
      exact List.mem_cons_of_mem _ (c j hj x hxs ex)
    · exact c

/-- Place an enabled report first until the reached set is closed. -/
private theorem close (xs todo : List Nat)
    (left : ∀ i ∈ reports h, f i ∉ xs → i ∈ todo) :
    ∃ order, List.Perm order todo ∧ Closed h f (order.foldl (extend h f) xs) := by
  by_cases move : ∃ i ∈ reports h, f i ∉ xs ∧ ∃ x ∈ xs, eligible h i x = true
  · obtain ⟨i,v,b,x,hx,e⟩ := move
    have remains := left i v b
    have one : extend h f xs i = f i :: xs := by
      have alt : xs.any (eligible h i) := List.any_eq_true.mpr ⟨x,hx,e⟩
      simp [extend,v,alt]
    have rest : ∀ j ∈ reports h, f j ∉ f i :: xs → j ∈ todo.erase i := by
      intro j w absent
      have ne : j ≠ i := by rintro rfl; simp at absent
      exact (List.mem_erase_of_ne ne).mpr (left j w fun a => absent (List.mem_cons_of_mem _ a))
    obtain ⟨order,p,c⟩ := close (f i :: xs) (todo.erase i) rest
    exact ⟨i :: order,(p.cons i).trans (List.perm_cons_erase remains).symm,by simpa only [List.foldl_cons,one]⟩
  · refine ⟨todo,List.Perm.refl _,stable h f xs ?_ todo⟩
    intro i hi x hx e
    exact Classical.byContradiction fun bad => move ⟨i,hi,bad,x,hx,e⟩
termination_by todo.length
decreasing_by
  have := List.length_pos_of_mem remains
  rw [List.length_erase_of_mem remains]
  omega

private theorem at_report (order : List Nat) (i : Nat) :
    mate (order.map fun j => (j, f j)) i = if i ∈ order then f i else i := by
  induction order with
  | nil => rfl
  | cons j order ih =>
    by_cases e : i = j
    · simp [mate,e]
    · have diff : (i == j) = false := by simp [e]
      simpa [mate,List.lookup_cons,e,diff] using ih

/-- Encode a matching with just the report order and each report's mate. -/
theorem complete (ok : Matches h f) :
    ∃ w : Witness, (w.map Prod.fst).Perm (reports h) ∧ accepts h w = true := by
  let g := fun i => if i ∈ reports h then f i else i
  obtain ⟨order,p,c⟩ := close h g (roots h g) (reports h) (fun _ hi _ => hi)
  let w := order.map fun j => (j, f j)
  have keys : w.map Prod.fst = order := by simp [w,Function.comp_def]
  have val : mate w = g := by
    funext i
    exact (at_report f order i).trans (by simp only [p.mem_iff,g])
  refine ⟨w,by rw [keys]; exact p,?_⟩
  unfold accepts holes
  rw [keys,val]
  apply decide_eq_true
  refine ⟨?_, c⟩
  intro i hi
  have e : g i = f i := by simp [g,hi]
  refine ⟨e.symm ▸ (ok i hi).1,?_⟩
  intro j hj eq
  exact (ok i hi).2 j hj (by simpa [g,hi,hj] using eq)

theorem compact_iff : (∃ f, Matches h f) ↔
    ∃ w : Witness, (w.map Prod.fst).Perm (reports h) ∧ accepts h w = true := by
  constructor
  · rintro ⟨f,m⟩
    exact complete h f m
  · rintro ⟨w,_,ok⟩
    exact ⟨mate w,(checked h ok).1⟩

abbrev Stock := Nat → Prop

/-- Each issue creates a fresh position. Taking a report removes just one
    position that is live when the report arrives. -/
inductive Run : History → Stock → Prop
  | empty : Run [] (fun _ => False)
  | issue {h s} (old : Run h s) (a : Nat) :
      Run (h ++ [.send a]) (fun x => s x ∨ x = h.length)
  | take {h s} (old : Run h s) (x a : Nat) (mask : List Nat)
      (live : s x) (sent : h[x]? = some (.send a)) (allowed : a ∈ mask) :
      Run (h ++ [.retire mask]) (fun y => s y ∧ y ≠ x)

def alive : Stock := fun x => x ∈ sends h ∧ ∀ i ∈ reports h, f i ≠ x

private theorem after_send (a : Nat) :
    reports (h ++ [.send a]) = reports h ∧
    sends (h ++ [.send a]) = sends h ++ [h.length] := by
  unfold reports sends
  simp only [List.length_append,List.length_singleton,List.range_succ,List.filter_append,
    List.filter_cons,List.getElem?_concat_length,List.filter_nil]
  constructor <;> simp <;> apply List.filter_congr <;>
    intro i hi <;> rw [List.getElem?_append_left (List.mem_range.mp hi)]

private theorem after_take (ms : List Nat) :
    reports (h ++ [.retire ms]) = reports h ++ [h.length] ∧
    sends (h ++ [.retire ms]) = sends h := by
  unfold reports sends
  simp only [List.length_append,List.length_singleton,List.range_succ,List.filter_append,
    List.filter_cons,List.getElem?_concat_length,List.filter_nil]
  constructor <;> simp <;> apply List.filter_congr <;>
    intro i hi <;> rw [List.getElem?_append_left (List.mem_range.mp hi)]

private theorem index {i} (r : i ∈ reports h) : i < h.length :=
  List.mem_range.mp (List.mem_filter.mp r).1

private theorem unchanged (e : TrafficEvent) {i} (r : i ∈ reports h) (x) :
    eligible (h ++ [e]) i x = eligible h i x := by
  have lt := index h r
  by_cases l : x < i
  · simp only [eligible,List.getElem?_append_left lt,List.getElem?_append_left (Nat.lt_trans l lt)]
  · simp [eligible,l]

private theorem new_report (ms : List Nat) (x) :
    eligible (h ++ [.retire ms]) h.length x = true ↔
    ∃ a ∈ ms, h[x]? = some (.send a) := by
  by_cases l : x < h.length
  · simp only [eligible,List.getElem?_concat_length,List.getElem?_append_left l]
    cases h[x]? with
    | none => simp
    | some e => cases e <;> simp [l]
  · simp [eligible,l]

private theorem issued (a : Nat) :
    Matches (h ++ [.send a]) f ↔ Matches h f := by
  unfold Matches
  rw [(after_send h a).1]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [unchanged h _ hi]

private theorem spent (ms : List Nat) :
    Matches (h ++ [.retire ms]) f ↔
    Matches h f ∧ alive h f (f h.length) ∧ ∃ a ∈ ms, h[f h.length]? = some (.send a) := by
  have rs := (after_take h ms).1
  constructor
  · intro m
    have before (i) (r : i ∈ reports h) : i ∈ reports (h ++ [.retire ms]) := by simp [rs, r]
    have endpos : h.length ∈ reports (h ++ [.retire ms]) := by simp [rs]
    have now := (m h.length endpos).1
    have inStock := (earlier _ now).2
    rw [(after_take h ms).2] at inStock
    refine ⟨?_,⟨inStock,?_⟩,(new_report _ _ _).mp now⟩
    · intro i hi
      rw [← unchanged h (.retire ms) hi]
      exact ⟨(m i (before i hi)).1,fun j hj => (m i (before i hi)).2 j (before j hj)⟩
    · exact fun i hi e => Nat.ne_of_lt (index h hi) ((m i (before i hi)).2 _ endpos e)
  · rintro ⟨m,live,r⟩ i hi
    simp only [rs,List.mem_append,List.mem_singleton] at hi ⊢
    rcases hi with hi | rfl
    · rw [unchanged h _ hi]
      refine ⟨(m i hi).1,?_⟩
      rintro j (hj|rfl) eq
      · exact (m i hi).2 j hj eq
      · exact False.elim (live.2 i hi eq)
    · refine ⟨(new_report _ _ _).mpr r,?_⟩
      rintro j (hj|rfl) eq
      · exact False.elim (live.2 j hj eq.symm)
      · rfl

private theorem alive_send (a) (m : Matches h f) :
    alive (h ++ [.send a]) f = fun x => alive h f x ∨ x = h.length := by
  funext x
  apply propext
  have fresh : ∀ i ∈ reports h, f i ≠ h.length :=
    fun i hi => Nat.ne_of_lt (Nat.lt_trans (earlier h (m i hi).1).1 (index _ hi))
  simp only [alive,(after_send h a).1,(after_send h a).2,List.mem_append,List.mem_singleton]
  by_cases e : x = h.length
  · simp [e]
    exact fresh
  · simp [e]

private theorem alive_take (ms) :
    alive (h ++ [.retire ms]) f = fun x => alive h f x ∧ x ≠ f h.length := by
  funext x
  apply propext
  simp only [alive,(after_take h ms).1,(after_take h ms).2,List.mem_append,List.mem_singleton]
  grind

private theorem same {g} (eq : ∀ i ∈ reports h, g i = f i) :
    (Matches h g ↔ Matches h f) ∧ alive h g = alive h f := by
  constructor
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro r
    rw [eq i r]
    apply and_congr_right'
    exact forall_congr' fun j => forall_congr' fun s => by rw [eq j s]
  · funext x
    apply propext
    apply and_congr_right'
    exact forall_congr' fun j => forall_congr' fun s => by rw [eq j s]

/-- In one message class the occupied sends form a prefix. Positions
    refer to the original history, even when a report is reassigned. -/
def FreeSuffix (xs : List Nat) (k : Nat) (s : Stock) :=
  ∀ (i : Nat) (hi : i < xs.length), s xs[i] ↔ k ≤ i

/-- Looking at just the first free send suffices, including for a
    displaced report whose cutoff precedes the end of the history. -/
theorem first_free_iff {xs : List Nat} {k : Nat} {s : Stock}
    (ordered : xs.Pairwise (· < ·)) (free : FreeSuffix xs k s) (r : Nat) :
    (∃ x, xs[k]? = some x ∧ x < r) ↔ ∃ x ∈ xs, s x ∧ x < r := by
  constructor
  · rintro ⟨x,hit,before⟩
    obtain ⟨hk,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    exact ⟨_,List.getElem_mem hk,(free k hk).mpr (Nat.le_refl _),before⟩
  · rintro ⟨x,mem,live,before⟩
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    have le := (free i hi).mp live
    have hk := Nat.lt_of_le_of_lt le hi
    refine ⟨_,List.getElem?_eq_getElem hk,?_⟩
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact before
    · exact Nat.lt_trans (List.pairwise_iff_getElem.mp ordered k i hk hi lt) before

theorem advance_free {xs : List Nat} {k x : Nat} {s : Stock}
    (ordered : xs.Pairwise (· < ·)) (free : FreeSuffix xs k s) (hit : xs[k]? = some x) :
    FreeSuffix xs (k+1) (fun y => s y ∧ y ≠ x) := by
  obtain ⟨hk,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  intro i hi
  simp only [free i hi]
  constructor
  · rintro ⟨le,ne⟩
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact False.elim (ne rfl)
    · exact lt
  · intro lt
    exact ⟨Nat.le_of_lt lt,Ne.symm (Nat.ne_of_lt
      (List.pairwise_iff_getElem.mp ordered k i hk hi lt))⟩

/-- A direct match spends exactly one free send and keeps every prior pair. -/
theorem match_free {x a : Nat} {ms : List Nat} (m : Matches h f)
    (live : alive h f x) (sent : h[x]? = some (.send a)) (allowed : a ∈ ms) :
    let pay := fun i => if i = h.length then x else f i
    Matches (h ++ [.retire ms]) pay ∧
      alive (h ++ [.retire ms]) pay = fun y => alive h f y ∧ y ≠ x := by
  intro pay
  have now : pay h.length = x := by simp [pay]
  obtain ⟨old,stock⟩ := same h f (g := pay) fun i hi => by
    simp [pay,Nat.ne_of_lt (index h hi)]
  constructor
  · rw [spent,now,stock]
    exact ⟨old.mpr m,live,a,allowed,sent⟩
  · rw [alive_take,now,stock]

theorem to_matching {s} (p : Run h s) :
    ∃ f, Matches h f ∧ alive h f = s := by
  induction p with
  | empty => exact ⟨id,by simp [Matches,reports],by funext; simp [alive,sends]⟩
  | @issue h s _ a ih =>
    obtain ⟨g,m,rfl⟩ := ih
    exact ⟨g,(issued h g a).mpr m,alive_send h g a m⟩
  | @take h s _ x a ms live sent allowed ih =>
    obtain ⟨g,m,rfl⟩ := ih
    exact ⟨_,match_free h g m live sent allowed⟩

theorem of_matching (m : Matches h f) : Run h (alive h f) := by
  suffices ∀ l : History, Matches l.reverse f → Run l.reverse (alive l.reverse f) from
    by simpa only [List.reverse_reverse] using this h.reverse (by simpa only [List.reverse_reverse] using m)
  intro l
  induction l with
  | nil =>
    have e : alive [] f = fun _ => False := by funext; simp [alive,sends]
    simpa only [List.reverse_nil,e] using fun _ : Matches [] f => Run.empty
  | cons e l ih =>
    rw [List.reverse_cons]
    intro valid
    cases e with
    | send a =>
      have old := (issued _ _ _).mp valid
      rw [alive_send _ _ _ old]
      exact Run.issue (ih old) a
    | retire mask =>
      obtain ⟨old,live,a,ha,sent⟩ := (spent _ _ _).mp valid
      rw [alive_take]
      exact Run.take (ih old) _ a mask live sent ha

theorem replay_iff (x : Nat) : Possible h x ↔ ∃ s, Run h s ∧ s x := by
  constructor
  · rintro ⟨sent,g,m,unpaid⟩
    exact ⟨_,of_matching _ g m,sent,unpaid⟩
  · rintro ⟨s,run,live⟩
    obtain ⟨g,m,rfl⟩ := to_matching _ run
    exact ⟨live.1,g,m,live.2⟩

theorem accepts_iff : (∃ s, Run h s) ↔
    ∃ w : Witness, (w.map Prod.fst).Perm (reports h) ∧ accepts h w = true := by
  rw [← compact_iff]
  constructor
  · rintro ⟨s,run⟩
    obtain ⟨g,m,_⟩ := to_matching _ run
    exact ⟨g,m⟩
  · rintro ⟨g,m⟩
    exact ⟨_,of_matching h g m⟩

end Koto.Port.Cut.Handoff.Receipts
