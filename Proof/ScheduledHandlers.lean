import Proof.HandlerQueries
import Proof.HandlerRouteTests

/-! Ordinary discard after a change of handlers. All paths follow one
    public sequence of requests once withdrawals are removed. Each entry
    supplies an actual reply. A withdrawal itself has no reply. -/
namespace Koto.OpenHandler.Scheduled
open Discard
variable {Op : Type} {R : Op → Type} [DecidableEq Op]

abbrev visible (stop : Op) (w : List Op) := w.filter (· != stop)
private abbrev prefixOf (stop : Op) (w : List Op) := w.takeWhile (· != stop)

/-- Zero denotes a normal return. Positive slots count from the first gap
    in the schedule, before any reply, through the gap after its last reply. -/
def slot (stop : Op) (w : List Op) : Nat :=
  if stop ∈ w then (prefixOf stop w).length + 1 else 0

def Follows (stop : Op) (schedule : List (Sigma R)) (p : Frames Op R E X) : Prop :=
  ∀ w ∈ words p, visible stop w = schedule.map Sigma.fst

omit [DecidableEq Op] in
private theorem no_stop (stop : Op) (empty : R stop → False) (s : List (Sigma R)) :
    stop ∉ s.map Sigma.fst := by
  rintro member
  obtain ⟨⟨o,r⟩,_,eq⟩ := List.mem_map.mp member
  exact empty (eq ▸ r)

private theorem visible_eq (a : Op) (w : List Op) (h : a ∉ w) : visible a w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp_all [visible,Ne.symm]

private theorem prefix_eq (a : Op) (w : List Op) :
    (visible a w).take (prefixOf a w).length = prefixOf a w := by
  induction w with
  | nil => rfl
  | cons b w ih => by_cases eq : b = a <;> simp_all [visible,prefixOf]

private theorem prefix_length (a : Op) (w : List Op) :
    (prefixOf a w).length ≤ (visible a w).length := by
  have h := congrArg List.length (prefix_eq a w)
  simp only [List.length_take] at h
  omega

private def atSlot (stop : Op) (events : List Op) : Nat → List Op
  | 0 => events
  | k+1 => events.take k ++ stop :: events.drop k

private theorem normal_without (a : Op) (w : List Op) (h : a ∉ w) :
    normal (· != a) w = w := by
  induction w with
  | nil => simp [normal]
  | cons b w ih => simp_all [normal,Ne.symm]

private theorem normal_slot (a : Op) (w : List Op) :
    normal (· != a) w = atSlot a (visible a w) (slot a w) := by
  induction w with
  | nil => simp [normal,slot,atSlot,visible]
  | cons b w ih =>
    by_cases eq : b = a
    · subst b
      have clean : a ∉ visible a w := by simp [visible]
      simp [normal,normal_without a _ clean,slot,prefixOf,atSlot,visible]
    · by_cases h : a ∈ w <;> simp_all [normal,slot,atSlot,visible,prefixOf,Ne.symm]

/-- One typed installation for each possible withdrawal slot, including
    its absence. It consumes only the replies supplied by the schedule. -/
def probeSlot (stop : Op) (s : List (Sigma R)) (i : Fin (s.length+2)) : TestStack R X Unit :=
  if i.val = 0 then probeReplies s else
    MixedSchedule.testPrefix stop (s.take (i.val-1))

private theorem pull_slot (a : Op) (empty : R a → False) (s : List (Sigma R))
    (i : Fin (s.length+2)) (w : List Op) (follows : visible a w = s.map Sigma.fst) :
    pull (probeSlot (X := X) a s i) (fun _ => true) (w.map some) = decide (slot a w ≠ i.val) := by
  have clean := no_stop a empty s
  by_cases z : i.val = 0
  · simp only [probeSlot,z,↓reduceIte,pull_probeReplies]
    by_cases h : a ∈ w
    · have ne : w ≠ s.map Sigma.fst := fun eq => clean (eq ▸ h)
      simp [slot,h,ne]
    · rw [visible_eq a w h] at follows
      rw [show slot a w = 0 by simp [slot,h],follows]
      simp
  · simp only [probeSlot,z,↓reduceIte,MixedSchedule.testPrefix_word a empty,List.map_take]
    by_cases h : a ∈ w
    · simp only [h,true_and,↓reduceIte,slot]
      have bound : i.val - 1 ≤ (s.map Sigma.fst).length := by have := i.isLt; simp; omega
      have same : prefixOf a w = (s.map Sigma.fst).take (i.val-1) ↔
          (prefixOf a w).length+1 = i.val := by
        constructor
        · intro eq
          have len := congrArg List.length eq
          rw [List.length_take,Nat.min_eq_left bound] at len
          omega
        · intro eq
          have pos : i.val-1 = (prefixOf a w).length := by omega
          rw [pos,← follows,prefix_eq]
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using not_congr same)
    · simp [h,slot,Ne.symm z]

theorem probeSlot_decision (a : Op) (empty : R a → False) (s : List (Sigma R)) (i : Fin (s.length+2))
    (p : Frames Op R E X) (runs : Follows a s p) :
    quiet (SavedStack.plug (probeSlot a s i) (mark p)) =
      (quiet p && (words p).all (fun w => decide (slot a w ≠ i.val))) := by
  rw [discard_plug,test_mark,test_words]
  apply congrArg (quiet p && ·)
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact forall_congr' fun w => forall_congr' fun h => by rw [pull_slot a empty s i w (runs w h)]

/-- Each bit records a possible first withdrawal or a normal return. A
    source with a compulsory action cannot authorize ordinary discard. -/
def report (a : Op) (n : Nat) (p : Frames Op R E X) (i : Fin (n+2)) : Bool :=
  quiet p && (words p).any (fun w => decide (slot a w = i.val))

private theorem report_mem (a : Op) (p : Frames Op R E X) (i : Fin (n+2)) :
    report a n p i = true ↔ quiet p = true ∧ ∃ w ∈ words p, slot a w = i.val := by
  simp [report,List.any_eq_true]

private theorem in_range (a : Op) (w : List Op) {s : List (Sigma R)} (h : visible a w = s.map Sigma.fst)
    : slot a w < s.length + 2 := by
  have bound := prefix_length a w
  rw [h,List.length_map] at bound
  unfold slot
  split <;> omega

private theorem permits_discard (a : Op) (s : List (Sigma R)) (p : Frames Op R E X) (runs : Follows a s p) :
    quiet p = true ↔ ∃ i, report a s.length p i = true := by
  constructor
  · intro ok
    have nonempty : words p ≠ [] := by
      intro h
      have check := test_words p (fun _ => false)
      simp [test_false,ok,h] at check
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨⟨slot a w,in_range a w (runs w hw)⟩,(report_mem ..).mpr ⟨ok,w,hw,rfl⟩⟩
  · rintro ⟨i,hi⟩
    exact ((report_mem ..).mp hi).1

private theorem probe_report (a : Op) (empty : R a → False) (s : List (Sigma R)) (i : Fin (s.length+2))
    (p : Frames Op R E X) (runs : Follows a s p) :
    quiet (SavedStack.plug (probeSlot a s i) (mark p)) = (quiet p && !(report a s.length p i)) := by
  rw [probeSlot_decision a empty s i p runs]
  cases h : quiet p <;> simp [report,h,List.not_any_eq_all_not]

private theorem covers (a : Op) (s : List (Sigma R)) {p : Frames Op R E X} {q : Frames Op R D X}
    (hp : Follows a s p) (hq : Follows a s q) (ok : quiet p = true)
    (eq : report a s.length p = report a s.length q) :
    (words p).map (normal (· != a)) ⊆ (words q).map (normal (· != a)) := by
  intro t ht
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
  let i : Fin (s.length+2) := ⟨slot a w,in_range a w (hp w hw)⟩
  have bit : report a s.length p i = true := (report_mem ..).mpr ⟨ok,w,hw,rfl⟩
  rw [eq] at bit
  obtain ⟨_,v,hv,pos⟩ := (report_mem ..).mp bit
  exact List.mem_map.mpr ⟨v,hv,by rw [normal_slot,normal_slot,hp w hw,hq v hv,pos]⟩

/-- Two callbacks on a common public schedule admit ordinary discard under
    exactly the same typed stacks if and only if their bit reports agree. -/
theorem clients_iff (a : Op) (empty : R a → False) (s : List (Sigma R))
    {p : Frames Op R E X} {q : Frames Op R D X} (hp : Follows a s p) (hq : Follows a s q) :
    Clients p q ↔ report a s.length p = report a s.length q := by
  constructor
  · intro clients
    have base := clients (.done : TestStack R X X)
    change quiet (mark p) = quiet (mark q) at base
    simp only [← test_true,test_mark] at base
    have ready : quiet p = quiet q := by simpa only [test_true] using base
    funext i
    cases ok : quiet p with
    | false => simp [report,← ready,ok]
    | true =>
      have check := clients (probeSlot a s i)
      rw [probe_report a empty s i p hp,probe_report a empty s i q hq,← ready,ok] at check
      simpa using check
  · intro eq
    have ready : quiet p = quiet q := Bool.eq_iff_iff.mpr (by
      rw [permits_discard a s p hp,permits_discard a s q hq,eq])
    apply normalized_sufficient (· != a) (fun b h r => by
      have same : b = a := by simpa using h
      exact empty (same ▸ r)) ready
    intro ok w
    exact ⟨fun h => covers a s hp hq ok eq h,fun h => covers a s hq hp (ready ▸ ok) eq.symm h⟩

private theorem sample_slot (a : Op) (events : List Op) (clean : a ∉ events) (j : Nat)
    (bound : j < events.length+2) :
    visible a (atSlot a events j) = events ∧ slot a (atSlot a events j) = j := by
  cases j with
  | zero => exact ⟨visible_eq a _ clean,by simp [slot,atSlot,clean]⟩
  | succ k =>
    have left : a ∉ events.take k := fun h => clean (List.mem_of_mem_take h)
    have right : a ∉ events.drop k := fun h => clean (List.mem_of_mem_drop h)
    have good : ∀ x ∈ events.take k, (x != a) = true := by
      intro x hx; exact bne_iff_ne.mpr (fun eq => left (eq ▸ hx))
    constructor
    · calc
        _ = visible a (events.take k) ++ visible a (events.drop k) := by simp [atSlot,visible]
        _ = events := by rw [visible_eq a _ left,visible_eq a _ right,List.take_append_drop]
    · simp [atSlot,slot,prefixOf,List.takeWhile_append_of_pos good,List.length_take_of_le (show k ≤ events.length by omega)]

private def choices (a : Op) (s : List (Sigma R)) (first : Fin (s.length+2)) :
    List (Fin (s.length+2)) → Frames Op R (Fin (s.length+2)) Unit
  | [] => path (atSlot a (s.map Sigma.fst) first.val) (fun _ => ())
  | i::is => .branch (· == i) (path (atSlot a (s.map Sigma.fst) i.val) (fun _ => ())) (choices a s first is)

omit [DecidableEq Op] in
private theorem choices_quiet (a : Op) (s : List (Sigma R)) (first : Fin (s.length+2)) (rest) :
    quiet (choices a s first rest) = true := by
  induction rest <;> simp_all [choices,quiet,quiet_path]

omit [DecidableEq Op] in
private theorem choices_words (a : Op) (s : List (Sigma R)) (first : Fin (s.length+2)) (rest) :
    words (choices a s first rest) = (rest ++ [first]).map (fun i => atSlot a (s.map Sigma.fst) i.val) := by
  induction rest <;> simp_all [choices,words,word_path]

/-- Each selected arm has a local environment that chooses it. An empty
    menu performs a compulsory close. It cannot be discarded at entry. -/
private def menu (a : Op) (s : List (Sigma R)) : List (Fin (s.length+2)) → Frames Op R (Fin (s.length+2)) Unit
  | [] => .act (fun _ => .close) (.ret fun _ => ())
  | i::is => choices a s i is

private theorem sample (a : Op) (empty : R a → False) (s : List (Sigma R)) (j : Fin (s.length+2)) :
    let w := atSlot a (s.map Sigma.fst) j.val
    visible a w = s.map Sigma.fst ∧ slot a w = j.val :=
  sample_slot a _ (no_stop a empty s) j.val (by simp)

private theorem menu_follows (a : Op) (empty : R a → False) (s : List (Sigma R)) (ids) :
    Follows a s (menu a s ids) := by
  intro w hw
  cases ids with
  | nil => simp [menu,words] at hw
  | cons j js =>
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ((choices_words a s j js) ▸ hw)
    exact (sample a empty s v).1

private theorem menu_bit (a : Op) (empty : R a → False) (s : List (Sigma R)) (ids) (i : Fin (s.length+2)) :
    report a s.length (menu a s ids) i = decide (i ∈ ids) := by
  cases ids with
  | nil => simp [menu,report,quiet]
  | cons j js =>
    apply Bool.eq_iff_iff.mpr
    simp only [report_mem,menu,choices_quiet,choices_words,true_and,List.mem_map,List.mem_append,
      decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨w,⟨k,h,rfl⟩,pos⟩
      have eq : k = i := Fin.ext ((sample a empty s k).2.symm.trans pos)
      exact eq ▸ h.symm
    · intro h
      exact ⟨_,⟨i,h.symm,rfl⟩,(sample a empty s i).2⟩

/-- The report fits exactly one bit per slot. Its low bit denotes the
    absence of withdrawal. Zero is the compulsory disposition. -/
def encode (a : Op) (n : Nat) (p : Frames Op R E X) : BitVec (n+2) :=
  (BitVec.ofBoolListLE (List.ofFn (report a n p))).cast (by simp)

theorem encode_bit (a : Op) (n : Nat) (p : Frames Op R E X) (i : Fin (n+2)) :
    (encode a n p).getLsbD i.val = report a n p i := by
  simp only [encode,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

theorem has_slot (a : Op) (s : List (Sigma R)) (p : Frames Op R E X) (hp : Follows a s p) (i : Nat) :
    (encode a s.length p).getLsbD i = true ↔ quiet p = true ∧ ∃ w ∈ words p, slot a w = i := by
  by_cases inside : i < s.length+2
  · rw [encode_bit a s.length p ⟨i,inside⟩]
    exact report_mem a p ⟨i,inside⟩
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    constructor
    · intro h; cases h
    · rintro ⟨_,w,hw,rfl⟩
      exact (inside (in_range a w (hp w hw))).elim

/-- A source for every possible receipt, including zero. -/
def realize (a : Op) (s : List (Sigma R)) (bits : BitVec (s.length+2)) : Frames Op R (Fin (s.length+2)) Unit :=
  menu a s ((List.finRange (s.length+2)).filter fun i => bits.getLsbD i.val)

theorem realize_follows (a : Op) (empty : R a → False) (s : List (Sigma R)) (bits) :
    Follows a s (realize a s bits) := menu_follows a empty s _

theorem encode_realize (a : Op) (empty : R a → False) (s : List (Sigma R)) (bits) :
    encode a s.length (realize a s bits) = bits := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [encode_bit a s.length _ ⟨i,hi⟩]
  simp [realize,menu_bit a empty,List.mem_filter,List.mem_finRange,hi]

theorem encode_exact (a : Op) (empty : R a → False) (s : List (Sigma R))
    {p : Frames Op R E X} {q : Frames Op R D X} (hp : Follows a s p) (hq : Follows a s q) :
    Clients p q ↔ encode a s.length p = encode a s.length q := by
  rw [clients_iff a empty s hp hq]
  constructor
  · intro eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact (encode_bit a _ p ⟨i,hi⟩).trans ((congrFun eq ⟨i,hi⟩).trans (encode_bit a _ q ⟨i,hi⟩).symm)
  intro eq
  funext i
  simpa only [encode_bit] using congrArg (fun bits : BitVec (s.length+2) => bits.getLsbD i.val) eq

theorem encode_zero (a : Op) (s : List (Sigma R)) (p : Frames Op R E X) (hp : Follows a s p) :
    encode a s.length p = 0 ↔ quiet p = false := by
  constructor
  · intro eq
    cases ok : quiet p with
    | false => rfl
    | true =>
      obtain ⟨i,bit⟩ := (permits_discard a s p hp).mp ok
      rw [← encode_bit,eq] at bit
      simp at bit
  · intro ok
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encode_bit a _ p ⟨i,hi⟩]
    simp [report,ok]

/-- Compile a source branch from the two independently computed receipts. -/
def choiceCode (left right : BitVec n) : BitVec n :=
  if left = 0 ∨ right = 0 then 0 else left ||| right

theorem branch_code (a : Op) (s : List (Sigma R)) (guard : E → Bool) (p q : Frames Op R E X)
    (hp : Follows a s p) (hq : Follows a s q) :
    encode a s.length (.branch guard p q) = choiceCode (encode a s.length p) (encode a s.length q) := by
  unfold choiceCode
  split
  next zero =>
    have follows : Follows a s (.branch guard p q) := fun w hw =>
      (List.mem_append.mp hw).elim (hp w) (hq w)
    apply (encode_zero a s _ follows).mpr
    rcases zero with h | h
    · simp [quiet,(encode_zero a s p hp).mp h]
    · simp [quiet,(encode_zero a s q hq).mp h]
  next live =>
    have left : quiet p = true := by
      cases h : quiet p
      · exact (live (.inl ((encode_zero a s p hp).mpr h))).elim
      · rfl
    have right : quiet q = true := by
      cases h : quiet q
      · exact (live (.inr ((encode_zero a s q hq).mpr h))).elim
      · rfl
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_or,encode_bit a _ _ ⟨i,hi⟩,encode_bit a _ p ⟨i,hi⟩,encode_bit a _ q ⟨i,hi⟩]
    simp [report,quiet,words,left,right,List.any_append]

/-- Lower the installed position test to a zero comparison and one bit test
    on the receipt. The successor needs no source tree for this decision. -/
def allowsSlot (bits : BitVec n) (i : Fin n) := bits != 0 && !bits.getLsbD i.val

theorem allowsSlot_exact (a : Op) (empty : R a → False) (s : List (Sigma R)) (p : Frames Op R E X)
    (hp : Follows a s p) (i : Fin (s.length+2)) :
    allowsSlot (encode a s.length p) i = quiet (SavedStack.plug (probeSlot a s i) (mark p)) := by
  rw [probe_report a empty s i p hp,allowsSlot,encode_bit]
  have live : (encode a s.length p != 0) = quiet p := by
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne,ne_eq,encode_zero a s p hp]
    cases quiet p <;> decide
  rw [live]

/-- A successor may install its client after the receipt has arrived. Any
    one-way report sufficient for all its choices needs this many messages. -/
theorem minimum_messages (a : Op) (empty : R a → False) (s : List (Sigma R)) (k : Nat)
    (send : Frames Op R (Fin (s.length+2)) Unit → Fin k)
    (safe : ∀ p q, Follows a s p → Follows a s q → send p = send q → Clients p q) :
    2^(s.length+2) ≤ k := by
  let source := fun (i : Fin (2^(s.length+2))) => realize a s (BitVec.ofFin i)
  have inj : Function.Injective (fun i => send (source i)) := by
    intro i j eq
    have hi := realize_follows a empty s (BitVec.ofFin i)
    have hj := realize_follows a empty s (BitVec.ofFin j)
    have agree := (encode_exact a empty s hi hj).mp (safe _ _ hi hj eq)
    rw [encode_realize a empty,encode_realize a empty] at agree
    exact congrArg BitVec.toFin agree
  have each : ((List.finRange (2^(s.length+2))).map fun i => send (source i)).Nodup :=
    (List.nodup_finRange _).map (f := fun i => send (source i)) fun _ _ ne eq => ne (inj eq)
  have sub : ((List.finRange (2^(s.length+2))).map fun i => send (source i)) ⊆ List.finRange k :=
    fun x _ => List.mem_finRange x
  simpa using each.length_le_of_subset sub

end Koto.OpenHandler.Scheduled
