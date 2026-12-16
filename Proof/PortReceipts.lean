import Init

/-! A receipt spends one distinct earlier send. An observer knows the set
    of candidate messages but does not see which occurrence paid. -/
namespace Koto.Port.Cut.Handoff

inductive TrafficEvent where
  | send (message : Nat)
  | retire (messages : List Nat)

namespace Receipts
abbrev History := List TrafficEvent
abbrev Witness := List (Nat × Nat)

variable (h : History)

def sends := (List.range h.length).filter fun i =>
  match h[i]? with
  | some (.send _) => true
  | _ => false

def reports := (List.range h.length).filter fun i =>
  match h[i]? with
  | some (.retire _) => true
  | _ => false

def eligible (i j : Nat) : Bool :=
  j < i && match h[i]?, h[j]? with
    | some (.retire ms), some (.send x) => ms.contains x
    | _, _ => false

abbrev Matches (f : Nat → Nat) :=
  ∀ i ∈ reports h, eligible h i (f i) = true ∧
    ∀ j ∈ reports h, f i = f j → i = j

def Possible (x : Nat) :=
  x ∈ sends h ∧ ∃ f, Matches h f ∧ ∀ i ∈ reports h, f i ≠ x

def mate (w : Witness) (i : Nat) := (w.lookup i).getD i

/-- Initially every unmatched send is a possible survivor. If a report
    can use one of those sends, its own mate can survive as well. -/
def roots (f : Nat → Nat) :=
  (sends h).filter fun x => (reports h).all fun i => f i != x

def extend (f : Nat → Nat) (xs : List Nat) (i : Nat) :=
  if (reports h).contains i && xs.any (eligible h i) then f i :: xs else xs

def holes (w : Witness) :=
  (w.map Prod.fst).foldl (extend h (mate w)) (roots h (mate w))

abbrev Closed (f : Nat → Nat) (xs : List Nat) :=
  ∀ i ∈ reports h, ∀ x ∈ xs, eligible h i x = true → f i ∈ xs

def accepts (w : Witness) :=
  decide (Matches h (mate w) ∧ Closed h (mate w) (holes h w))

theorem checked {w} (ok : accepts h w) :
    Matches h (mate w) ∧ Closed h (mate w) (holes h w) :=
  of_decide_eq_true ok

theorem earlier {i x} (m : eligible h i x) : x < i ∧ x ∈ sends h := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at m
  obtain ⟨lt,g⟩ := m
  split at g
  · rename_i ms y _ hy
    have e := List.getElem?_eq_some_iff.mp hy
    exact ⟨lt,List.mem_filter.mpr ⟨List.mem_range.mpr e.choose,by simp [hy]⟩⟩
  · contradiction

/-- In addition to freeing x, the alternative assignment leaves all
    as-yet-unreached mates in place. This makes the next move local. -/
private def Paths (f : Nat → Nat) (xs : List Nat) :=
  ∀ x ∈ xs, x ∈ sends h ∧ ∃ g, Matches h g ∧ (∀ i ∈ reports h, g i ≠ x) ∧
    ∀ i ∈ reports h, f i ∉ xs → g i = f i

private theorem advance {f : Nat → Nat} (m : Matches h f) {xs}
    (p : Paths h f xs) (i : Nat) : Paths h f (extend h f xs i) := by
  unfold extend
  split
  · rename_i yes
    obtain ⟨hi,alt⟩ := Bool.and_eq_true_iff.mp yes
    have ri := List.contains_iff_mem.mp hi
    intro x hx
    by_cases e : x ∈ xs
    · obtain ⟨s,g,mg,avoid,same⟩ := p x e
      exact ⟨s,g,mg,avoid,fun j r a => same j r fun b => a (List.mem_cons_of_mem _ b)⟩
    have id := (List.mem_cons.mp hx).resolve_right e
    subst x
    obtain ⟨y,hy,edge⟩ := List.any_eq_true.mp alt
    obtain ⟨_,g,mg,avoid,same⟩ := p y hy
    have eq := same i ri e
    let next := fun j => if j = i then y else g j
    refine ⟨(earlier _ (m i ri).1).2,next,?_,?_,?_⟩
    · intro j rj
      constructor
      · by_cases e : j = i
        · simpa [next,e] using edge
        · simpa [next,e] using (mg j rj).1
      · intro k rk e
        have fj := avoid j rj
        have fk := avoid k rk
        have inj := (mg j rj).2 k rk
        unfold next at e
        split at e <;> split at e <;> grind
    · intro j rj
      have ne : y ≠ f i := fun eq => e (eq ▸ hy)
      have inj := (mg j rj).2 i ri
      unfold next
      split <;> grind
    · intro j rj un
      have ne : j ≠ i := by rintro rfl; simp at un
      simpa [next,ne] using same j rj fun b => un (List.mem_cons_of_mem _ b)
  · exact p

private theorem cover {f : Nat → Nat} (m : Matches h f) (order : List Nat) :
    Paths h f (order.foldl (extend h f) (roots h f)) ∧
    roots h f ⊆ order.foldl (extend h f) (roots h f) := by
  have go (xs : List Nat) (p : Paths h f xs) (sub : roots h f ⊆ xs) :
      Paths h f (order.foldl (extend h f) xs) ∧
      roots h f ⊆ order.foldl (extend h f) xs := by
    induction order generalizing xs with
    | nil => exact ⟨p,sub⟩
    | cons i order ih =>
      refine ih _ (advance h m p i) ?_
      intro x hx
      unfold extend
      split
      · exact List.mem_cons_of_mem _ (sub hx)
      · exact sub hx
  apply go _ _ (fun _ hx => hx)
  intro x hx
  obtain ⟨s,r⟩ := List.mem_filter.mp hx
  exact ⟨s,f,m,fun i hi => bne_iff_ne.mp (List.all_eq_true.mp r i hi),fun _ _ _ => rfl⟩

private theorem distinct {g} (ok : Matches h g) (rs : List Nat)
    (sub : rs ⊆ reports h) (nd : rs.Nodup) : (rs.map g).Nodup := by
  induction rs with
  | nil => simp
  | cons i rs ih =>
    obtain ⟨fresh,u⟩ := List.nodup_cons.mp nd
    have rest : rs ⊆ reports h := fun _ a => sub (List.mem_cons_of_mem _ a)
    refine List.nodup_cons.mpr ⟨?_,ih rest u⟩
    intro hit
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp hit
    have e := (ok j (rest hj)).2 i (sub (by simp)) eq
    exact fresh (e ▸ hj)

/-- An assignment omitting x would embed one extra element into the
    same finite list of constrained mates. -/
private theorem forced {f g : Nat → Nat} (alt : Matches h g)
    (xs : List Nat) (base : roots h f ⊆ xs) (fixed : Closed h f xs)
    (x : Nat) (sent : x ∈ sends h) (avoid : ∀ i ∈ reports h, g i ≠ x) : x ∈ xs := by
  apply Classical.byContradiction
  intro outside
  let tight := (reports h).filter fun i => !(xs.contains (f i))
  have sub : tight ⊆ reports h := fun _ a => (List.mem_filter.mp a).1
  have exhausted (y) (sy : y ∈ sends h) (no : y ∉ xs) : y ∈ tight.map f := by
    apply Classical.byContradiction
    intro miss
    apply no
    apply base
    refine List.mem_filter.mpr ⟨sy,List.all_eq_true.mpr fun i hi => ?_⟩
    apply bne_iff_ne.mpr
    intro eq
    exact miss (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,by simp [eq,no]⟩,eq⟩)
  have injective := distinct h alt tight sub ((List.nodup_range.filter _).filter _)
  have fresh : x ∉ tight.map g := by
    intro mem
    obtain ⟨i,hi,e⟩ := List.mem_map.mp mem
    exact avoid i (sub hi) e
  have inc : x :: tight.map g ⊆ tight.map f := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hg
    · exact exhausted _ sent outside
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    have edge := (alt i (sub hi)).1
    apply exhausted _ (earlier h edge).2
    intro mem
    have no : f i ∉ xs := by simpa using (List.mem_filter.mp hi).2
    exact no (fixed i (sub hi) _ mem edge)
  have := (List.nodup_cons.mpr ⟨fresh,injective⟩).length_le_of_subset inc
  simp at this
  omega

theorem possible_iff {w} (ok : accepts h w) (x : Nat) :
    x ∈ holes h w ↔ Possible h x := by
  obtain ⟨m,fixed⟩ := checked h ok
  obtain ⟨paths,base⟩ := cover h m (w.map Prod.fst)
  constructor
  · intro hx
    obtain ⟨s,g,mg,avoid,_⟩ := paths x hx
    exact ⟨s,g,mg,avoid⟩
  · rintro ⟨s,g,mg,avoid⟩
    exact forced h mg _ base fixed x s avoid

def message (x : Nat) : Option Nat :=
  match h[x]? with
  | some (.send i) => some i
  | _ => none

def pending (w : Witness) (n : Nat) :=
  let visible := (holes h w).filterMap (message h)
  (List.range n).filter visible.contains

theorem pending_iff {w} (ok : accepts h w) (n i : Nat) :
    i ∈ pending h w n ↔ i < n ∧ ∃ x, Possible h x ∧ message h x = some i := by
  simp only [pending,List.mem_filter,List.mem_range,List.contains_iff_mem,List.mem_filterMap,
    possible_iff h ok]

end Receipts

abbrev OldReply := List (List Nat) × Nat

structure Traffic where
  messages : List OldReply
  events : Receipts.History

namespace Traffic
open Receipts
variable (t : Traffic)

def valid := t.events.all fun e => match e with
  | .send i => decide (i < t.messages.length)
  | .retire ms => ms.all fun i => decide (i < t.messages.length)

def indices (w : Witness) := pending t.events w t.messages.length
def replies (w : Witness) := (t.indices w).filterMap fun i => t.messages[i]?

theorem replies_iff {w} (ok : accepts t.events w) (r : OldReply) :
    r ∈ t.replies w ↔ ∃ x i, Possible t.events x ∧
      message t.events x = some i ∧ t.messages[i]? = some r := by
  simp only [replies,indices,List.mem_filterMap,pending_iff _ ok]
  constructor
  · rintro ⟨i,⟨_,x,p,e⟩,row⟩
    exact ⟨x,i,p,e,row⟩
  · rintro ⟨x,i,p,e,row⟩
    exact ⟨i,⟨(List.getElem?_eq_some_iff.mp row).choose,x,p,e⟩,row⟩

end Traffic
end Koto.Port.Cut.Handoff
