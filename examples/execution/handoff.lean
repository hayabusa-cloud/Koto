import Proof.CutoverEquivalence

/-! Information required when n issued requests can independently borrow one
    of m distinct slots, or none. Every assignment occurs at a reachable cut. -/
namespace Koto.HandoffCapacityExample
open Sequence (Resource)
open Lifetime (Key)

def buffers (m : Nat) := (List.range m).map (fun i => Resource.mk .buffer i)
def keys (n : Nat) := (List.range n).map (fun i => Key.mk (i+1) 1)
def word : List Resource → Branch.Program
  | [] => .pure .unit
  | r::rs => .seq (.release r) (word rs)

def cut (n m : Nat) : BranchExecution.State :=
  ⟨⟨word (buffers m),⟨buffers m,none⟩⟩, {issued := keys n, live := keys n}⟩

def loans (f : Fin n → Option (Fin m)) (k : Key) : List Resource :=
  if h : k.token-1 < n ∧ 0 < k.token ∧ k.generation = 1 then
    (f ⟨k.token-1,h.1⟩).toList.map (fun i => Resource.mk .buffer i.val)
  else []

private theorem typed (rs : List Resource) :
    Branch.Typed (word rs) ⟨rs,none⟩ ⟨.unit,⟨[],none⟩⟩ := by
  induction rs with
  | nil => exact .pure
  | cons r rs ih => exact .seq (.release List.mem_cons_self) (by simpa using ih)

private theorem mapped_distinct {f : Nat → α} (inj : ∀ i j, f i = f j → i = j) (l : List Nat) (d : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h := List.nodup_cons.mp d
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro hit
    obtain ⟨i,member,same⟩ := List.mem_map.mp hit
    exact h.1 (inj _ _ same ▸ member)

private theorem k_mem (k : Key) : k ∈ keys n ↔ k.token-1 < n ∧ 0 < k.token ∧ k.generation = 1 := by
  cases k with | mk i g =>
    simp only [keys,List.mem_map,List.mem_range,Key.mk.injEq]
    constructor
    · rintro ⟨j,h,rfl,rfl⟩
      simp [h]
    · rintro ⟨h,pos,rfl⟩
      exact ⟨i-1,h,by omega,rfl⟩

private theorem distinct_keys (n : Nat) : (keys n).Nodup :=
  mapped_distinct (fun _ _ h => Nat.succ.inj (congrArg Key.token h)) _ List.nodup_range

private theorem selected (held : List Resource) (rs : List Resource)
    (single : held = [] ∨ ∃ r ∈ rs, held = [r]) : LoanFrontier.frontier held (word rs) = held := by
  induction rs with
  | nil => simp_all [word,LoanFrontier.frontier]
  | cons x xs ih =>
    rcases single with rfl | ⟨r,m,rfl⟩
    · simpa [word,LoanFrontier.frontier] using ih (Or.inl rfl)
    · by_cases same : x = r
      · simp [same,word,LoanFrontier.frontier]
      · simpa [word,LoanFrontier.frontier,same] using
          ih (Or.inr ⟨r,(List.mem_cons.mp m).resolve_left (Ne.symm same),rfl⟩)

private theorem at_slot (f : Fin n → Option (Fin m)) (i : Fin n) :
    LoanFrontier.frontier (loans f ⟨i.val+1,1⟩) (word (buffers m)) =
      (f i).toList.map (fun j => Resource.mk .buffer j.val) := by
  simp only [loans,Nat.add_sub_cancel,Nat.zero_lt_succ,i.isLt,and_self,↓reduceDIte]
  apply selected
  cases h : f i with
  | none => exact Or.inl rfl
  | some j =>
    refine Or.inr ⟨⟨.buffer,j.val⟩,?_,rfl⟩
    exact List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩

private theorem snoc (run : BranchExecution.Run l s es t) (step : BranchExecution.Step l t e u) :
    BranchExecution.Run l s (es++[e]) u := by
  induction run with
  | nil => exact .cons step .nil
  | cons a _ ih => exact .cons a (ih step)

private theorem backed (f : Fin n → Option (Fin m)) (k : Key) : loans f k ⊆ buffers m := by
  unfold loans
  split
  next h =>
    cases eq : f ⟨k.token-1,h.1⟩ with
    | none => simp
    | some j =>
      simp only [Option.toList_some,List.map_cons,List.map_nil,List.cons_subset,List.nil_subset,and_true]
      exact List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩
  next => simp

private theorem admit (f : Fin n → Option (Fin m)) (ks : List Key) (dis : ks.Nodup) :
    BranchExecution.Run (loans f) ⟨(cut n m).source,{}⟩
      (ks.reverse.map (fun k => .host (.admit k)))
      ⟨(cut n m).source,{issued:=ks,live:=ks}⟩ := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    have nd := List.nodup_cons.mp dis
    have step : BranchExecution.Step (loans f) ⟨(cut n m).source,{issued:=ks,live:=ks}⟩
      (.host (.admit k)) ⟨(cut n m).source,{issued:=k::ks,live:=k::ks}⟩ :=
      .host (backed f k) (.admit nd.1 (by simp))
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil] using snoc (ih nd.2) step

/-- Every assignment in the information bound is a cut reached from an empty physical ledger. -/
theorem reachable (f : Fin n → Option (Fin m)) :
    BranchExecution.Run (loans f) ⟨(cut n m).source,{}⟩
      ((keys n).reverse.map (fun k => .host (.admit k))) (cut n m) :=
  admit f _ (distinct_keys n)

/-- All codes sufficient for future acceptance distinguish every assignment
    of one of m borrowed buffers, or none, to each of n independently live keys. -/
theorem code_injective (code : (Fin n → Option (Fin m)) → α)
    (sufficient : ∀ f g, code f = code g → ∀ es,
      (BranchExecution.execute (loans f) (cut n m) es).isSome =
      (BranchExecution.execute (loans g) (cut n m) es).isSome) :
    ∀ f g, code f = code g → f = g := by
  intro f g eq
  have wf : (cut n m).source.state.WF := mapped_distinct
    (fun _ _ h => congrArg Resource.name h) _ List.nodup_range
  have fresh (k : Key) (h : k ∉ keys n) : loans f k = loans g k := by
    have absent := mt (k_mem k).mpr h
    simp [loans,absent]
  have compare := (LoanFrontier.exact (loans f) (loans g) (typed (buffers m)) wf
    (l:=(cut n m).lifetime) (by simp [LoanFrontier.Available,cut]) (distinct_keys n) fresh).mp (sufficient f g eq)
  funext i
  have seen := compare ⟨i.val+1,1⟩ ((k_mem _).mpr (by simp [i.isLt]))
  simp only [at_slot] at seen
  cases a : f i with
  | none =>
    cases b : g i with
    | none => rfl
    | some j => have h := seen ⟨.buffer,j.val⟩; simp [a,b] at h
  | some j =>
    cases b : g i with
    | none => have h := seen ⟨.buffer,j.val⟩; simp [a,b] at h
    | some v =>
      have h := (seen ⟨.buffer,j.val⟩).mp (by simp [a])
      exact congrArg some (Fin.ext (by simpa [b] using h))

#print axioms reachable
#print axioms code_injective
end Koto.HandoffCapacityExample

/-! An independently reachable family for the joint retry/loan lower bound. -/
namespace Koto.CutoverCapacity
open HandoffCapacityExample
open BranchExecution (Event)
open Cutover (Packet)

private theorem host_only (xs : List Lifetime.Event) (t : Nat)
    (run : BranchExecution.execute l s (xs.map Event.host) = some last) :
    Cutover.Run l ⟨s,t⟩ (xs.map Packet.host) (xs.map Event.host) ⟨last,t⟩ := by
  induction xs generalizing s with
  | nil => simpa [BranchExecution.execute] using (show s = last from Option.some.inj run) ▸
      (Cutover.Run.nil (loans:=l) (s:=⟨s,t⟩))
  | cons x xs ih =>
    obtain ⟨next,ok,tail⟩ := Option.bind_eq_some_iff.mp run
    exact .cons (out:=some (.host x)) (by simp [Cutover.deliver,ok]) (ih tail)

private theorem append (one : Cutover.Run l s xs es mid) (two : Cutover.Run l mid ys fs stop) :
    Cutover.Run l s (xs++ys) (es++fs) stop := by
  induction one with
  | nil => exact two
  | cons head _ ih => simpa only [List.cons_append,List.append_assoc] using Cutover.Run.cons head (ih two)

/-- There is a real pending action before the first release, with any loan assignment.
    One unit of reported progress makes each waiting attempt observable. -/
private theorem wait_exists (n m : Nat) :
    ∃ a : Sequence.Action, ∀ l : Lifetime.Loans, BranchExecution.advance l (cut n (m+1))
      (.poll a ⟨⟨1,.wouldBlock⟩,false⟩) = some (cut n (m+1)) := by
  cases h : buffers (m+1) with
  | nil =>
    have size : (buffers (m+1)).length = m+1 := by simp [buffers]
    simp [h] at size
  | cons x xs =>
    exact ⟨.release x, fun _ => by simp [cut,h,word,BranchExecution.advance]⟩

/-- Every loan assignment and every possible wait count reaches the same
    source and physical ledger starting with ticket zero and an empty ledger. -/
theorem reachable (f : Fin n → Option (Fin (m+1))) (j : Nat) :
    ∃ packets events, Cutover.Run (loans f) ⟨⟨(cut n (m+1)).source,{}⟩,0⟩ packets events
          ⟨cut n (m+1),j⟩ := by
  obtain ⟨a,wait⟩ := wait_exists n m
  have admitted := BranchExecution.execute_iff.mpr (HandoffCapacityExample.reachable f)
  have initial := host_only ((keys n).reverse.map Lifetime.Event.admit) 0
    (by simpa [List.map_map,Function.comp_def] using admitted)
  have pending := Cutover.wait_prefix (cut n (m+1)) (wait (loans f)) 0 j
  exact ⟨_,_,by simpa using append initial pending⟩

/-- Every code sufficient for schedule and physical-event observations is
    injective on (assignments, wait counts). A report of the pair attains
    the resulting (m+2)^n * (b+1) alphabet on this reachable family. -/
theorem distinguish (code : (Fin n → Option (Fin (m+1))) × Fin (b+1) → α)
    (answers : ∀ f g i j, code (f,i) = code (g,j) →
      Cutover.SameObservations (loans f) ⟨cut n (m+1),i.val⟩ (loans g) ⟨cut n (m+1),j.val⟩) :
    ∀ x y, code x = code y → x = y := by
  rintro ⟨f,i⟩ ⟨g,j⟩ same
  have obs := answers f g i j same
  obtain ⟨act,wait⟩ := wait_exists n m
  have eq : i = j := Fin.ext (Cutover.tickets_of_observations obs (wait _) (wait _))
  subst j
  have identical := HandoffCapacityExample.code_injective (fun f => code (f,i))
    (fun x y h => Cutover.physical_of_observations (answers x y i i h))
  exact Prod.ext (identical f g same) rfl

#print axioms reachable
#print axioms distinguish
end Koto.CutoverCapacity

/-! A callback identifies two candidate buffers. The old worker may have
    to save its observation before it hears which pair the callback names. -/
namespace Koto.CallbackPairExample
open HandoffCapacityExample
open BranchExecution (Event)

private def accepts (borrower : Fin n) (es : List Event) : Bool :=
  (BranchExecution.execute (loans (fun _ : Fin 1 => some borrower)) (cut 1 n) es).isSome

/-- Each borrower is reachable by admission of the single request. Its
    identity is observable by real polls of the same release program. -/
theorem identifies (x y : Fin n) : (∀ es, accepts x es = accepts y es) ↔ x = y := by
  constructor
  · intro same
    let observe := fun (f : Fin 1 → Option (Fin n)) es =>
      (BranchExecution.execute (loans f) (cut 1 n) es).isSome
    have inj := code_injective observe (fun _ _ h es => congrFun h es)
    have eq := inj (fun _ => some x) (fun _ => some y) (funext same)
    exact Option.some.inj (congrFun eq 0)
  · rintro rfl es
    rfl

abbrev Pair (n : Nat) := Fin n × Fin n

def Candidate (b : Fin n) (pair : Pair n) := b = pair.1 ∨ b = pair.2

/-- A decoder may compute each answer directly, with no requirement that it
    first reconstruct the borrower. The host supplies the pair to the reader. -/
def Sufficient (allowed : Pair n → Prop) (capture : Fin n → α) : Prop :=
  ∃ answer : α → Pair n → List Event → Bool, ∀ pair, allowed pair →
    ∀ b, Candidate b pair → ∀ es, answer (capture b) pair es = accepts b es

private def pick [DecidableEq α] (capture : Fin n → α) (saved : α) (pair : Pair n) : Fin n :=
  if capture pair.1 = saved then pair.1 else pair.2

/-- Exactly the proper colorings of the allowed pairs support capture before
    the callback. The decoder for any such coloring runs the old release word
    with the selected borrower and the same event stream. -/
theorem early_iff [DecidableEq α] (allowed : Pair n → Prop) (capture : Fin n → α) :
    Sufficient allowed capture ↔
      ∀ pair, allowed pair → pair.1 ≠ pair.2 → capture pair.1 ≠ capture pair.2 := by
  constructor
  · rintro ⟨answer,ok⟩ pair valid different h
    apply different
    apply (identifies _ _).mp
    intro es
    exact (ok pair valid pair.1 (Or.inl rfl) es).symm.trans
      (h ▸ ok pair valid pair.2 (Or.inr rfl) es)
  · intro colors
    refine ⟨fun saved pair => accepts (pick capture saved pair), ?_⟩
    rintro pair valid b (rfl | rfl) es
    · simp [pick]
    · by_cases eq : pair.1 = pair.2
      · simp [pick,eq]
      · simp [pick,colors pair valid eq]

/-- If every pair can occur, an early capture distinguishes all n borrowers. -/
theorem all_pairs [DecidableEq α] (capture : Fin n → α) :
    Sufficient (fun _ => True) capture ↔ Function.Injective capture := by
  rw [early_iff]
  exact ⟨fun h x y eq => Classical.byContradiction (fun diff => h (x,y) trivial diff eq),
    fun inj _ _ diff eq => diff (inj eq)⟩

/-- When the writer has also seen the pair, one Boolean recovers the
    appropriate execution for any number of slots. -/
theorem late (pair : Pair n) (b : Fin n) (candidate : Candidate b pair) (es : List Event) :
    accepts (if decide (b = pair.1) then pair.1 else pair.2) es = accepts b es := by
  rcases candidate with rfl | rfl
  · simp
  · by_cases eq : pair.2 = pair.1 <;> simp [eq]

/-- Two possible borrowers of the same pair also give the lower bound for
    late capture, even when the writer and reader both see that pair. -/
theorem late_needs_choice (pair : Pair n) (different : pair.1 ≠ pair.2) :
    ¬ ∃ answer : List Event → Bool, ∀ b, Candidate b pair → ∀ es, answer es = accepts b es := by
  rintro ⟨answer,ok⟩
  exact different ((identifies _ _).mp (fun es =>
    (ok _ (Or.inl rfl) es).symm.trans (ok _ (Or.inr rfl) es)))

#print axioms identifies
#print axioms early_iff
#print axioms all_pairs
#print axioms late
#print axioms late_needs_choice
end Koto.CallbackPairExample
