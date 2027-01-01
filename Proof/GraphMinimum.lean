import Proof.EndpointImage
import Proof.BehavioralRelocation
import Proof.SharedReceive

/-! Minimum instruction counts for finite endpoints. Normalize a Boolean
    branch with equal successors to a plain receive. When the normalized
    rows are distinct, each residual behavior has a unique address. -/
namespace Koto.GraphMinimum

open Branch (Code Instruction Program Represents)
open EndpointImage (addresses)
open EndpointBehavior (normal next observe)
open SharedReceive (discardEqual)
open BehavioralRelocation (edge follow table Eligible)
open HandlerCut (frontier)

private theorem unique_row {g : Code} {i j : Nat} (distinct : g.Nodup) (a : g[i]? = some op)
    (b : g[j]? = some op) : i = j :=
  (distinct.getElem?_inj (List.getElem?_eq_some_iff.mp a).choose).mp (a.trans b.symm)

theorem unique_address {g : Code} (distinct : g.Nodup)
    (a : Represents g i p) (b : Represents g j p) : i = j := by
  induction a generalizing j with
  | pure row =>
    cases b with
    | pure row' => exact unique_row distinct row row'
  | seq row _ ih =>
    cases b with
    | seq row' child =>
      cases ih child
      exact unique_row distinct row row'
  | receive row _ _ iy ino =>
    cases b with
    | receive row' yes no =>
      cases iy yes
      cases ino no
      exact unique_row distinct row row'

private theorem in_range (h : Represents g i p) : i < g.length := by
  cases h with
  | pure row | seq row _ | receive row _ _ => exact (List.getElem?_eq_some_iff.mp row).choose

/-- Normalization acts on rows without changing addresses or even the
    portable table. Distinct normalized rows let us detect equal behaviors
    just by comparing the two destinations. -/
theorem normalize (separateRows : (g.map discardEqual).Nodup) (rep : Represents g i p) :
    Represents (g.map discardEqual) i (normal p) := by
  induction rep with
  | pure row => exact .pure (by simp [row, discardEqual])
  | seq row _ ih => exact .seq (by simp [row, discardEqual]) ih
  | @receive _ y a n b row _ _ iy ino =>
    have same : y = n ↔ normal a = normal b := by
      constructor
      · rintro rfl
        exact EndpointReplacement.unique_residual iy ino
      · intro eq
        rw [eq] at iy
        exact unique_address separateRows iy ino
    simp only [normal, EndpointBehavior.choose]
    split
    next eq => exact .seq (by simp [row, discardEqual, same.mpr eq]) iy
    next ne => exact .receive (by simp [row, discardEqual, mt same.mp ne]) iy ino

theorem unique_destination (separateRows : (g.map discardEqual).Nodup)
    (a : Represents g i p) (b : Represents g j q)
    (equal : normal p = normal q) : i = j := by
  have left := normalize separateRows a
  rw [equal] at left
  exact unique_address separateRows left (normalize separateRows b)

private theorem advance (rep : Represents g i p) (offer : frontier p = .offered a) (bit : Bool) :
    ∃ j, edge g i a bit = some j ∧ Represents g j (next p bit) := by
  cases rep with
  | pure => contradiction
  | seq row tail =>
    cases offer
    exact ⟨_, by simp [edge, row], tail⟩
  | receive row yes no =>
    cases offer
    cases bit
    · exact ⟨_, by simp [edge, row], no⟩
    · exact ⟨_, by simp [edge, row], yes⟩

/-- Follow the same replies in another implementation. A Boolean receive
    may keep the reply in one layout and ignore it in the other. -/
theorem counterpart (a : Represents g i p) (b : Represents other j q)
    (eq : normal p = normal q) (hit : pc ∈ addresses g i p) :
    ∃ dst rest pending, Represents g pc rest ∧ Represents other dst pending ∧
      normal rest = normal pending ∧
      ∃ word, follow g i word = some pc ∧ follow other j word = some dst := by
  induction a generalizing j q with
  | pure row =>
    simp only [addresses, List.mem_singleton] at hit
    subst pc
    exact ⟨_, _, _, .pure row, b, eq, [], rfl, rfl⟩
  | @seq i k r act row tail ih =>
    simp only [addresses, row, List.mem_cons] at hit
    rcases hit with rfl | child
    · exact ⟨_, _, _, .seq row tail, b, eq, [], rfl, rfl⟩
    obtain ⟨_, move, step⟩ := advance b (EndpointBehavior.same_frontier eq).symm false
    obtain ⟨_, _, _, l, r, same, w, x, y⟩ := ih step (EndpointBehavior.same_next eq false) child
    exact ⟨_, _, _, l, r, same, (act,false)::w, by simp [follow,edge,row,x], by simp [follow,move,y]⟩
  | receive row y n iy ino =>
    simp only [addresses, row, List.mem_cons, List.mem_append] at hit
    rcases hit with rfl | left | right
    · exact ⟨_, _, _, .receive row y n, b, eq, [], rfl, rfl⟩
    · obtain ⟨_, move, step⟩ := advance b (EndpointBehavior.same_frontier eq).symm true
      obtain ⟨_, _, _, l, r, same, w, u, v⟩ := iy step (EndpointBehavior.same_next eq true) left
      exact ⟨_, _, _, l, r, same, (.recv .bool,true)::w, by simp [follow,edge,row,u], by simp [follow,move,v]⟩
    · obtain ⟨_, move, step⟩ := advance b (EndpointBehavior.same_frontier eq).symm false
      obtain ⟨_, _, _, l, r, same, w, u, v⟩ := ino step (EndpointBehavior.same_next eq false) right
      exact ⟨_, _, _, l, r, same, (.recv .bool,false)::w, by simp [follow,edge,row,u], by simp [follow,move,v]⟩

/-- The comparison table may start anywhere, contain unreachable rows,
    or implement the same observable behavior with different syntax. -/
theorem minimum (rep : Represents g 0 p) (covered : ∀ i < g.length, i ∈ addresses g 0 p)
    (separateRows : (g.map discardEqual).Nodup) (otherRep : Represents other entry q)
    (same : ∀ bits, observe p bits = observe q bits) :
    g.length ≤ other.length := by
  have eq := EndpointBehavior.normal_iff_tests.mpr same
  have lift (i : Nat) (hi : i < g.length) :
      ∃ dst rest pending, Represents g i rest ∧ Represents other dst pending ∧
        normal rest = normal pending := by
    obtain ⟨_, _, _, a, b, e, _⟩ := counterpart rep otherRep eq (covered i hi)
    exact ⟨_, _, _, a, b, e⟩
  let f (i : Nat) := if h : i < g.length then (lift i h).choose else 0
  have atPC (i : Nat) (hi : i ∈ List.range g.length) :
      ∃ rest pending, Represents g i rest ∧ Represents other (f i) pending ∧
        normal rest = normal pending := by
    have h := List.mem_range.mp hi
    simpa only [f, dite_eq_left h] using (lift i h).choose_spec
  have injective : ((List.range g.length).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj ne equal
    obtain ⟨_, _, ri, oi, ei⟩ := atPC i hi
    obtain ⟨_, _, rj, oj, ej⟩ := atPC j hj
    rw [equal] at oi
    cases EndpointReplacement.unique_residual oi oj
    exact ne (unique_destination separateRows ri rj (ei.trans ej.symm))
  have subset : (List.range g.length).map f ⊆ List.range other.length := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    obtain ⟨_, _, _, h, _⟩ := atPC i hi
    exact List.mem_range.mpr (in_range h)
  simpa using injective.length_le_of_subset subset

private theorem has_row (left : Represents g 0 p) (right : Represents other 0 q)
    (ok : Eligible g other p q pc dst) : ∃ j, (table g other p q)[pc]? = some (some j) := by
  obtain ⟨_, _, _, _, _, atPC, _⟩ := (BehavioralRelocation.eligible_iff left right).mp ok
  have bound := in_range atPC
  have index : pc < (table g other p q).length := by simpa [table] using bound
  have row := List.getElem?_eq_getElem index
  cases h : (table g other p q)[pc] with
  | none =>
    rw [h] at row
    exact False.elim ((BehavioralRelocation.missing_iff bound).mp row dst ok)
  | some j => exact ⟨j, by rw [row, h]⟩

/-- Equivalent entries admit a change at every reachable address,
    including when either layout duplicates a continuation. -/
theorem total (left : Represents g 0 p) (right : Represents other 0 q)
    (same : ∀ bits, observe p bits = observe q bits) (hit : pc ∈ addresses g 0 p) :
    ∃ dst, (table g other p q)[pc]? = some (some dst) := by
  obtain ⟨dst, _, _, a, b, eq, w, l, r⟩ :=
    counterpart left right (EndpointBehavior.normal_iff_tests.mpr same) hit
  apply has_row left right (dst := dst)
  exact (BehavioralRelocation.eligible_iff left right).mpr
    ⟨w, _, _, l, r, a, b, EndpointBehavior.normal_iff_tests.mp eq⟩

/-- When the destination has unique behaviors the traversal order cannot
    affect the selected address. No entry equivalence is required. -/
theorem selected_iff (left : Represents g 0 p) (right : Represents other 0 q)
    (rows : (other.map discardEqual).Nodup) :
    (table g other p q)[pc]? = some (some dst) ↔ Eligible g other p q pc dst := by
  refine ⟨BehavioralRelocation.selected, fun ok => ?_⟩
  obtain ⟨j, row⟩ := has_row left right ok
  obtain ⟨_, _, a, b, eq⟩ := BehavioralRelocation.represented_cut left right row
  obtain ⟨u, v, path, same⟩ := ok
  obtain ⟨a', b'⟩ := path.cuts left right
  cases EndpointReplacement.unique_residual a a'
  have chosen : j = dst := unique_destination rows b b' (eq.symm.trans same)
  exact chosen ▸ row

/-- Reverse a successful move before the next poll. Only the original
    layout needs unique behaviors. The new one may change other branches. -/
theorem round_trip {pc dst : Nat} (left : Represents g 0 p) (right : Represents other 0 q)
    (rows : (g.map discardEqual).Nodup) (move : (table g other p q)[pc]? = some (some dst)) :
    (table other g q p)[dst]? = some (some pc) := by
  obtain ⟨w, u, v, l, r, a, b, tests⟩ :=
    (BehavioralRelocation.eligible_iff left right).mp (BehavioralRelocation.selected move)
  exact (selected_iff right left rows).mpr ((BehavioralRelocation.eligible_iff right left).mpr
    ⟨w, v, u, r, l, b, a, fun bits => (tests bits).symm⟩)

/-- At one cut, two successful changes agree with a successful direct
    change whenever the final layout distinguishes all its behaviors. -/
theorem compose {i j k dst : Nat} (a : Represents g 0 p) (b : Represents mid 0 q) (c : Represents last 0 r)
    (rows : (last.map discardEqual).Nodup)
    (first : (table g mid p q)[i]? = some (some j))
    (second : (table mid last q r)[j]? = some (some k))
    (direct : (table g last p r)[i]? = some (some dst)) : k = dst := by
  obtain ⟨_, _, l, m, lm⟩ := BehavioralRelocation.represented_cut a b first
  obtain ⟨_, _, m', n, mn⟩ := BehavioralRelocation.represented_cut b c second
  obtain ⟨_, _, l', n', ln⟩ := BehavioralRelocation.represented_cut a c direct
  cases EndpointReplacement.unique_residual m m'
  cases EndpointReplacement.unique_residual l l'
  exact unique_destination rows n n' ((lm.trans mn).symm.trans ln)

/-- Group the rows by their numeric keys. Return rows use
    a fixed address. A Boolean receive that ignores the reply and an explicit
    two-way branch are distinct instructions even with equal destinations. -/
private def number (width : Nat) (op : Instruction) : Nat :=
  let r := EndpointTarget.row 0 op
  let tag := match op with
    | .receive .. => 2 * r.offer + 1
    | .action (.release ⟨.fd, _⟩) _ => 2 * r.offer + 1
    | _ => 2 * r.offer
  (tag * width + r.yes) * width + r.no

private def separate : Nat → List Nat → Bool
  | _, [] | _, [_] => true
  | 0, _ => false
  | n + 1, xs =>
    separate n (xs.filter (·.testBit n)) && separate n (xs.filter (fun x => !x.testBit n))

private theorem separate_sound {n xs} (ok : separate n xs = true) : xs.Nodup := by
  induction n generalizing xs with
  | zero =>
    match xs with
    | [] | [_] => simp
    | _ :: _ :: _ => contradiction
  | succ n ih =>
    match xs with
    | [] | [_] => simp
    | a :: b :: rest =>
      let bit := fun x : Nat => x.testBit n
      have both := Bool.and_eq_true_iff.mp ok
      apply (List.filter_append_perm bit (a :: b :: rest)).nodup_iff.mp
      refine List.nodup_append.mpr ⟨ih both.1, ih both.2, ?_⟩
      intro x hx y hy same
      subst y
      simp [List.mem_filter] at hx hy
      simp [hx.2] at hy

def distinct (g : Code) : Bool :=
  let keys := g.map (number g.length)
  separate ((keys.foldl max 0).log2 + 1) keys

/-- Only the forward direction is needed. A collision cannot certify a
    false minimum, regardless of the choice of key. -/
theorem distinct_sound (ok : distinct g = true) : g.Nodup := by
  unfold distinct at ok
  have rows := separate_sound ok
  apply List.Pairwise.imp _ (List.pairwise_map.mp rows)
  exact fun diff same => diff (congrArg _ same)

end Koto.GraphMinimum
