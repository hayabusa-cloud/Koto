import Directed

/-! The relay's directed placement certificate supplies the actual tables,
    bit words and initial players. Compare players at the same turn number. -/
namespace Koto.Relay
open Link Link.Buffered PlacementCertificate Role.FIFO

abbrev Baton := Option Bool

def held (p : Baton) : Sequence.Value := .bool p.isSome
def color (p : Baton) : Sequence.Value := .bool (p.getD false)

private def bit : Sequence.Value → Bool
  | .bool b => b
  | .unit => false

private def pass (anchor : Bool) (x y : Sequence.Value) : Baton :=
  if bit x then some (bit y != anchor) else none

private def code (anchor : Bool) := if anchor then Member0.code else Member1.code

private def entry : Bool → Baton → Nat
  | true, some false | false, none => 0
  | _, some true => 4
  | true, none => 6
  | false, some false => 5

private theorem four : ∀ (a : Bool) (p : Baton) (x y : Sequence.Value),
    Role.run (Role.target (code a)) (entry a p)
      [⟨true,false⟩,⟨true,false⟩,⟨true,bit x⟩,⟨true,bit y⟩] =
    some ([EndpointTarget.actionTag (.send (held p)),EndpointTarget.actionTag (.send (color p)),7,7],
      entry a (pass a x y)) := by
  intro a p x y
  unfold pass
  cases a <;> cases bit x <;> cases bit y <;> cases p with
  | none => rfl
  | some b => cases b <;> rfl

private def shape : Port → Port
  | .send i _ => .send i .unit
  | .recv i _ => .recv i .unit
  | .localAction => .localAction

private theorem project_shape (i : Nat) (w : List Turn) :
    (localWord i w).map shape = localWord i (w.map erase) := by
  induction w with
  | nil => rfl
  | cons e rest ih =>
    have same : (erase e).actor = e.actor := by cases e <;> rfl
    have port : shape e.port = (erase e).port := by cases e <;> rfl
    by_cases h : i = e.actor <;> simp_all [localWord,Turn.view]

private theorem send_head {ps : List Port} {j rest}
    (h : ps.map shape = .send j .unit :: rest) :
    ∃ x tail, ps = .send j x :: tail ∧ tail.map shape = rest := by
  cases ps with
  | nil => contradiction
  | cons p more => cases p <;> simp_all [shape]; exact ⟨_,_,⟨rfl,rfl⟩,h.2⟩

private theorem recv_head {ps : List Port} {j rest}
    (h : ps.map shape = .recv j .unit :: rest) :
    ∃ x tail, ps = .recv j x :: tail ∧ tail.map shape = rest := by
  cases ps with
  | nil => contradiction
  | cons p more => cases p <;> simp_all [shape]; exact ⟨_,_,⟨rfl,rfl⟩,h.2⟩

private theorem tags {x y} (h : EndpointTarget.actionTag (.send x) =
    EndpointTarget.actionTag (.send y)) : x = y := by
  cases x <;> cases y
  · rfl
  · rename_i b; cases b <;> contradiction
  · rename_i b; cases b <;> contradiction
  · rename_i b c; cases b <;> cases c <;> first | rfl | contradiction

private theorem run_more {g pc dst qs ops}
    (h : Role.run (Role.target g) pc qs = some (ops,dst)) (rest) :
    Role.run (Role.target g) pc (qs ++ rest) =
    (Role.run (Role.target g) dst rest).map (fun r => (ops ++ r.1,r.2)) := by
  induction qs generalizing pc ops with
  | nil => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h); simp
  | cons q qs ih =>
    obtain ⟨_,_,_,step,tail,rfl⟩ := Role.Live.run_cons h
    simp [Role.run,step,ih tail]
    cases Role.run (Role.target g) dst rest <;> rfl

private inductive Stream (a : Bool) : Nat → Baton → List Sequence.Value → List Sequence.Value → Prop where
  | done : Stream a 0 p [] []
  | more {x y k p out ins} : Stream a k (pass a x y) out ins →
      Stream a (k+1) p (held p :: color p :: out) (x :: y :: ins)

private def word (to prev : Nat) : List Slot := [(true,to),(true,to),(false,prev),(false,prev)]

private theorem read_bit (i : Nat) (v : Sequence.Value) : (Port.recv i v).bit = bit v := by cases v <;> rfl

private theorem stream {a : Bool} {p : Baton} {to prev k dst} {ps : List Port}
    (order : ps.map shape = (copies (word to prev) k).map marker)
    (run : Role.run (Role.target (code a)) (entry a p) ((ps.map signal).map Prod.fst) =
      some ((ps.map signal).map Prod.snd,dst)) :
    Stream a k p (outgoing to ps) (incoming prev ps) := by
  induction k generalizing p ps with
  | zero => simp [copies] at order; subst ps; exact .done
  | succ k ih =>
    rw [copies,List.map_append] at order
    obtain ⟨u,_,rfl,h1⟩ := send_head order
    obtain ⟨v,_,rfl,h2⟩ := send_head h1
    obtain ⟨x,_,rfl,h3⟩ := recv_head h2
    obtain ⟨y,rest,rfl,h4⟩ := recv_head h3
    have fact := run_more (four a p x y) ((rest.map signal).map Prod.fst)
    simp only [List.map_cons,signal,read_bit] at run
    have eq := fact.symm.trans run
    obtain ⟨⟨ops,last⟩,tail,eq⟩ := Option.map_eq_some_iff.mp eq
    simp only [List.cons_append,List.nil_append,Prod.mk.injEq,List.cons.injEq] at eq
    obtain ⟨⟨hu,hv,_,_,rfl⟩,rfl⟩ := eq
    cases tags hu
    cases tags hv
    simp [outgoing,incoming]
    exact .more (ih h4 tail)

inductive Runner where
  | ada | bo | cy
  deriving DecidableEq

private def next : Runner → Runner
  | .ada => .bo
  | .bo => .cy
  | .cy => .ada

private def nextColor (r : Runner) (gold : Bool) : Bool :=
  if r = .cy then !gold else gold

private def possession (player holder : Runner) (gold : Bool) : Baton :=
  if player = holder then some gold else none

/-- On each turn exactly the holder sends a present baton. The next runner
    carries it one turn later, changing color on the way back to Ada. -/
def expected (player : Runner) : Nat → Runner → Bool → List Sequence.Value
  | 0, _, _ => []
  | k+1, holder, gold =>
    let p := possession player holder gold
    held p :: color p :: expected player k (next holder) (nextColor holder gold)

private theorem rotate {k : Nat} {xs ys zs : List Sequence.Value} (r : Runner) (b : Bool)
    (ada : Stream true k (possession .ada r b) xs zs)
    (bo : Stream false k (possession .bo r b) ys xs)
    (cy : Stream false k (possession .cy r b) zs ys) :
    xs = expected .ada k r b ∧ ys = expected .bo k r b ∧ zs = expected .cy k r b := by
  induction k generalizing xs ys zs r b with
  | zero => cases ada; cases bo; exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    cases ada
    cases bo
    cases cy
    simp only [expected,List.cons.injEq,true_and]
    apply ih
    all_goals cases r <;> cases b <;> assumption

private theorem player {cap k w a p to prev} (run : Executes cap team k w)
    (i : Fin initial.size) (g : (team i).code = code a)
    (start : entry a p = 0) (slots : (team i).slots = word to prev) :
    Stream a k p (sent (i,to) w) (received (prev,i) w) := by
  obtain ⟨order,dst,trace,_⟩ := run.2.2.2 i
  rw [g,← start] at trace
  rw [sent_local,received_local]
  rw [slots,← project_shape] at order
  exact stream order trace

theorem relay {cap k w} (run : Executes cap team k w) :
    sent (0,1) w = expected .ada k .ada false ∧
    sent (1,2) w = expected .bo k .ada false ∧
    sent (2,0) w = expected .cy k .ada false := by
  have eq (i j : Nat) : received (i,j) w = sent (i,j) w := by
    simpa [empty] using (balance run.2.2.1 (i,j)).symm
  apply rotate
  · rw [← eq 2 0]
    exact player run 0 rfl rfl rfl
  · rw [← eq 0 1]
    exact player run 1 rfl rfl rfl
  · rw [← eq 1 2]
    exact player run 2 rfl rfl rfl

#print axioms relay

/-- A fitting layout can take over with the current queues, even when
    the earlier peak would not fit. No committed bit changes. -/
theorem after_resize {old next : Capacity} {w q}
    (approved : Placement.Satisfies next requirements)
    (past : Trace old team empty (fun _ => 0) w)
    (wire : drain old empty w = some q) (fit : Fits next q)
    (k : Nat) (order : ∀ i : Fin initial.size, (localWord i (w.map erase)).IsPrefix
      ((copies (team i).slots k).map marker)) :
    ∃ tail, drain next q tail = some empty ∧
      sent (0,1) (w ++ tail) = expected .ada k .ada false ∧
      sent (1,2) (w ++ tail) = expected .bo k .ada false ∧
      sent (2,0) (w ++ tail) = expected .cy k .ada false := by
  obtain ⟨tail,cleared,exec⟩ := PlacementCertificate.resize approved k past wire fit order
  exact ⟨tail,cleared,relay exec⟩

#print axioms after_resize

/-! All three players have read one bit. A slot per route suffices for
    the remaining reads. Keeping that layout prevents a second turn. -/
namespace Late

def old : Capacity := fun _ => 2
def next : Capacity := fun _ => 1

def past : List Turn :=
  [.send 0 1 (.bool true),.send 0 1 (.bool false),
   .send 1 2 (.bool false),.send 1 2 (.bool false),
   .send 2 0 (.bool false),.send 2 0 (.bool false),
   .recv 0 1 (.bool true),.recv 1 2 (.bool false),.recv 2 0 (.bool false)]
def reads : List Turn :=
  [.recv 0 1 (.bool false),.recv 1 2 (.bool false),.recv 2 0 (.bool false)]
def pending : Queues := (drain old empty past).getD empty

private theorem fit : Fits next pending := by
  intro r
  by_cases ab : r = (0,1)
  · subst r; decide
  by_cases bc : r = (1,2)
  · subst r; decide
  by_cases ca : r = (2,0)
  · subst r; decide
  simp [pending,past,old,drain,drive,Turn.request,serve,empty,ab,bc,ca]

private theorem trace : Trace old team empty (fun _ => 0) past := by
  refine ⟨by decide,by decide,by decide,?_⟩
  exact Fin.cases ⟨5,rfl⟩ (Fin.cases ⟨3,rfl⟩ (Fin.cases ⟨6,rfl⟩ (fun i => Fin.elim0 i)))

theorem finish :
    drain next pending reads = some empty ∧
    Executes (fun r => max (old r) (next r)) team 1 (past ++ reads) := by
  have clear : drain next pending reads = some empty := by
    simp [pending,past,reads,old,drain,drive,Turn.request,serve,empty,funext_iff]
    intro a b ca bc ab
    simp [show ¬(a = 2 ∧ b = 0) from fun ⟨x,y⟩ => ca x y,
      show ¬(a = 1 ∧ b = 2) from fun ⟨x,y⟩ => bc x y,
      show ¬(a = 0 ∧ b = 1) from fun ⟨x,y⟩ => ab x y]
  refine ⟨clear,by decide,by decide,?_,?_⟩
  · exact clear
  · have positions : ∀ i : Fin initial.size,
        localWord i ((past ++ reads).map erase) = (copies (team i).slots 1).map marker := by decide
    refine fun i => ⟨positions i,?_⟩
    revert i
    exact Fin.cases ⟨6,rfl,⟨0,[false,false]⟩,rfl⟩ (Fin.cases ⟨5,rfl,⟨0,[true,false]⟩,rfl⟩
      (Fin.cases ⟨0,rfl,⟨0,[false,false]⟩,rfl⟩ (fun i => Fin.elim0 i)))

theorem no_second_turn :
    ¬ ∃ tail, drain next pending tail = some empty ∧
      Executes (fun r => max (old r) (next r)) team 2 (past ++ tail) := by
  have wire : drain old empty past = some pending := rfl
  apply mt (PlacementCertificate.lasting (k := 1) trace wire fit (by decide)).mp
  simp [Placement.Satisfies,Placement.Hits,requirements,clause0,clause1,clause2,clause3,next]

#print axioms finish
#print axioms no_second_turn
end Late

end Koto.Relay
