import Proof.CallbackLanguages
import Proof.HandlerRecognizer

/-! Finite presentations of recurring requests. Each rejected comparison supplies an access word and an installable separating handler. -/

namespace Koto.OpenHandler.Discard.Recursive
open SavedStack (Stack OpenFrame)

/-- Finite presentations list the possible residual states and labels. An empty
    label alphabet or state set is allowed. -/
structure Enumeration (A : Type) where
  values : List A
  covers : ∀ a, a ∈ values

namespace Search

structure Visit (A Q : Type) where
  state : Q
  reverseWord : List A
  deriving Repr

variable (step : Q → A → Q) (labels : List A)

private def children (n : Visit A Q) : List (Visit A Q) :=
  labels.map fun a => ⟨step n.state a, a :: n.reverseWord⟩

private def without [DecidableEq Q] (qs : List Q) (q : Q) := qs.filter (· != q)

/-- Expand each reachable state once. Each entry remembers a path to that state. -/
def explore [DecidableEq Q] (remaining : List Q) : List (Visit A Q) → List (Visit A Q)
  | [] => []
  | n :: todo =>
    if _visit : n.state ∈ remaining then
      n :: explore (without remaining n.state) (children step labels n ++ todo)
    else explore remaining todo
termination_by todo => (remaining.length, todo.length)
decreasing_by
  · apply Prod.Lex.left
    exact List.length_filter_lt_length_iff_exists.mpr ⟨n.state,_visit,by simp⟩
  · exact Prod.Lex.right _ (by simp)

private def Seen (rs : List (Visit A Q)) (q : Q) : Prop := ∃ n ∈ rs, n.state = q

private theorem seen_cons (n : Visit A Q) (ns : List (Visit A Q)) (q : Q) :
    Seen (n::ns) q ↔ q = n.state ∨ Seen ns q := by
  simp [Seen, eq_comm]

private theorem covered [DecidableEq Q] (rem : List Q) (todo : List (Visit A Q)) :
    let result := explore step labels rem todo
    (∀ n ∈ todo, n.state ∈ rem → Seen result n.state) ∧
    ∀ n ∈ result, ∀ a ∈ labels, step n.state a ∈ rem → Seen result (step n.state a) := by
  induction rem, todo using explore.induct step labels with
  | case1 => simp [explore]
  | case2 rem n todo found ih =>
    simp only [explore, found, ↓reduceDIte, seen_cons]
    have lift (q : Q) (mem : q ∈ rem)
        (use : q ∈ without rem n.state → Seen (explore step labels (without rem n.state)
          (children step labels n ++ todo)) q) :
        q = n.state ∨ Seen (explore step labels (without rem n.state) (children step labels n ++ todo)) q := by
      by_cases eq : q = n.state
      · exact Or.inl eq
      · exact Or.inr (use (List.mem_filter.mpr ⟨mem, by simpa using eq⟩))
    constructor
    · intro x hx mem
      rcases List.mem_cons.mp hx with rfl | ht
      · exact Or.inl rfl
      · exact lift _ mem (ih.1 x (List.mem_append_right _ ht))
    · intro x hx a ha mem
      rcases List.mem_cons.mp hx with eq | ht
      · subst x
        let child : Visit A Q := ⟨step n.state a, a :: n.reverseWord⟩
        have hc : child ∈ children step labels n := List.mem_map.mpr ⟨a,ha,rfl⟩
        exact lift _ mem (ih.1 child (List.mem_append_left _ hc))
      · exact lift _ mem (ih.2 x ht a ha)
  | case3 rem n todo skip ih =>
    simp only [explore, skip, ↓reduceDIte]
    exact ⟨fun x hx mem => ih.1 x ((List.mem_cons.mp hx).resolve_left (fun eq => skip (eq ▸ mem))) mem,ih.2⟩

private def Follows (start : Q) (n : Visit A Q) : Prop :=
  n.reverseWord.reverse.foldl step start = n.state

private theorem paths [DecidableEq Q] (start : Q) (rem : List Q) (todo : List (Visit A Q))
    (valid : ∀ n ∈ todo, Follows step start n) :
    ∀ n ∈ explore step labels rem todo, Follows step start n := by
  induction rem, todo using explore.induct step labels with
  | case1 => simp [explore]
  | case2 rem n todo found ih =>
    simp only [explore, found, ↓reduceDIte]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact valid _ (by simp)
    · apply ih _ x hx
      intro z hz
      rcases List.mem_append.mp hz with hc | ht
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
        simpa [Follows,List.foldl_append] using
          congrArg (fun s => step s a) (valid n (by simp))
      · exact valid z (by simp [ht])
  | case3 rem n todo skip ih =>
    simpa [explore,skip] using ih (fun z hz => valid z (List.mem_cons_of_mem _ hz))

variable {step labels}

/-- A finite table of exactly the reachable states, each with a replayable access word. -/
def table [DecidableEq Q] (alphabet : Enumeration A) (states : Enumeration Q) (step : Q → A → Q) (start : Q) :=
  explore step alphabet.values states.values [⟨start,[]⟩]

theorem table_paths [DecidableEq Q] (alphabet : Enumeration A) (states : Enumeration Q) (step : Q → A → Q)
    (start : Q) (n : Visit A Q) (hn : n ∈ table alphabet states step start) :
    n.reverseWord.reverse.foldl step start = n.state :=
  paths step alphabet.values start states.values _ (by simp [Follows]) n hn

theorem table_covers [DecidableEq Q] (alphabet : Enumeration A) (states : Enumeration Q) (step : Q → A → Q)
    (start : Q) (w : List A) : ∃ n ∈ table alphabet states step start, n.state = w.foldl step start := by
  have h := covered step alphabet.values states.values [⟨start,[]⟩]
  have first : Seen (table alphabet states step start) start :=
    h.1 _ (List.mem_singleton_self _) (states.covers start)
  suffices ∀ (q : Q), Seen (table alphabet states step start) q →
      Seen (table alphabet states step start) (w.foldl step q) from this _ first
  induction w with
  | nil => exact fun _ h => h
  | cons a w ih =>
    rintro q ⟨n,hn,rfl⟩
    exact ih _ (h.2 n hn a (alphabet.covers a) (states.covers _))

private theorem removeSeen [DecidableEq Q] (states seen : List Q) (a : Q) :
    states.filter (· ∉ a :: seen) = without (states.filter (· ∉ seen)) a := by
  simp only [without,List.filter_filter]
  congr 1; funext q; apply Bool.eq_iff_iff.mpr; simp

private def visitFresh [DecidableEq Q] (finite : Nonempty (Enumeration Q)) (step : Q → A → Q)
    (labels : List A) (seen : List Q) : List (Visit A Q) → List (Visit A Q)
  | [] => []
  | n::todo => if n.state ∈ seen then visitFresh finite step labels seen todo
      else n :: visitFresh finite step labels (n.state::seen) (children step labels n ++ todo)
termination_by todo => (((Classical.choice finite).values.filter (· ∉ seen)).length,todo.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · apply Prod.Lex.left
    rw [removeSeen]
    exact List.length_filter_lt_length_iff_exists.mpr
      ⟨n.state,List.mem_filter.mpr ⟨(Classical.choice finite).covers _,by simpa⟩,by simp⟩

/-- Traverse only reached states. Finiteness justifies termination and is erased
    at execution, even when an explicit state space would be a large powerset. -/
def reachable [DecidableEq Q] (alphabet : Enumeration A) (finite : Nonempty (Enumeration Q))
    (step : Q → A → Q) (start : Q) :=
  visitFresh finite step alphabet.values [] [⟨start,[]⟩]

private theorem visitFresh_eq [DecidableEq Q] (states : Enumeration Q) (step : Q → A → Q)
    (labels : List A) (seen : List Q) (todo : List (Visit A Q)) :
    visitFresh ⟨states⟩ step labels seen todo =
      explore step labels (states.values.filter (· ∉ seen)) todo := by
  induction seen,todo using visitFresh.induct ⟨states⟩ step labels with
  | case1 => simp [visitFresh,explore]
  | case2 seen n todo visited ih => simpa [visitFresh,explore,visited] using ih
  | case3 seen n todo fresh ih =>
    simp only [visitFresh,ite_eq_right fresh,explore,List.mem_filter,states.covers,true_and,decide_eq_true_eq,
      dite_eq_left fresh,← removeSeen,ih]


theorem reachable_eq_table [DecidableEq Q] (alphabet : Enumeration A) (states : Enumeration Q)
    (step : Q → A → Q) (start : Q) : reachable alphabet ⟨states⟩ step start = table alphabet states step start := by
  simpa [reachable,table,List.filter_eq_self.mpr] using visitFresh_eq states step alphabet.values [] [⟨start,[]⟩]

structure Finding (A : Type) where
  word : List A
  boundary : Boundary
  deriving DecidableEq, Repr

private def firstFailure (refuses : Q → Boundary → Bool) (n : Visit A Q) : Option (Finding A) :=
  if refuses n.state .pending then some ⟨n.reverseWord.reverse,.pending⟩
  else if refuses n.state .returned then some ⟨n.reverseWord.reverse,.returned⟩ else none

def inspect [DecidableEq Q] (alphabet : Enumeration A) (states : Enumeration Q) (step : Q → A → Q)
    (start : Q) (refuses : Q → Boundary → Bool) : Option (Finding A) :=
  (table alphabet states step start).findSome? (firstFailure refuses)

private theorem clear (refuses : Q → Boundary → Bool) (n : Visit A Q) :
    firstFailure refuses n = none ↔ ∀ b, refuses n.state b = false := by
  cases p : refuses n.state .pending <;> cases r : refuses n.state .returned <;>
    simp [firstFailure,p,r] <;> first
      | exact fun b => by cases b <;> assumption
      | exact ⟨.returned,r⟩
      | exact ⟨.pending,p⟩

theorem inspect_none [DecidableEq Q] (alphabet : Enumeration A) (states : Enumeration Q) (step : Q → A → Q)
    (start : Q) (refuses : Q → Boundary → Bool) :
    inspect alphabet states step start refuses = none ↔ ∀ (w : List A) b, refuses (w.foldl step start) b = false := by
  simp only [inspect,List.findSome?_eq_none_iff,clear]
  constructor
  · intro pass w b
    obtain ⟨n,hn,eq⟩ := table_covers alphabet states step start w
    exact eq ▸ pass n hn b
  · intro pass n hn b
    exact table_paths alphabet states step start n hn ▸ pass n.reverseWord.reverse b

theorem inspect_some [DecidableEq Q] (alphabet : Enumeration A) (states : Enumeration Q) (step : Q → A → Q)
    (start : Q) (refuses : Q → Boundary → Bool) {d : Finding A}
    (hit : inspect alphabet states step start refuses = some d) :
    refuses (d.word.foldl step start) d.boundary = true := by
  obtain ⟨n,hn,hd⟩ := List.exists_of_findSome?_eq_some hit
  have replay := table_paths alphabet states step start n hn
  cases p : refuses n.state .pending with
  | true => simp [firstFailure,p] at hd; subst d; simpa [replay] using p
  | false =>
    cases r : refuses n.state .returned <;> simp [firstFailure,p,r] at hd
    subst d; simpa [replay] using r

end Search
end Koto.OpenHandler.Discard.Recursive

namespace Koto.OpenHandler.Discard.Recursive

namespace Enumeration
def option (s : Enumeration Q) : Enumeration (Option Q) :=
  ⟨none :: s.values.map some, by intro q; cases q <;> simp [s.covers]⟩

def pair (s : Enumeration Q) (t : Enumeration R) : Enumeration (Q × R) :=
  ⟨s.values.flatMap (fun x => t.values.map (x, ·)), by
    rintro ⟨x,y⟩; exact List.mem_flatMap.mpr ⟨x,s.covers x,List.mem_map.mpr ⟨y,t.covers y,rfl⟩⟩⟩
end Enumeration

/-- A deterministic graph of neutral requests. A state can offer more requests
    and also admit a normal return. A missing edge rules out that prefix. -/
structure Graph (Op Q : Type) where
  states : Enumeration Q
  initial : Q
  next : Q → Op → Option Q
  returns : Q → Bool

namespace Graph
variable {Op Q P : Type} {R : Op → Type}

def step (g : Graph Op Q) (q : Option Q) (a : Op) := q.bind (g.next · a)
def reached (g : Graph Op Q) (w : List Op) := w.foldl g.step (some g.initial)
def visible (g : Graph Op Q) (q : Option Q) : Boundary → Bool
  | .pending => q.isSome
  | .returned => q.any g.returns

def source (g : Graph Op Q) : Source Op :=
  ⟨True, fun w e => g.visible (g.reached w) e = true⟩

theorem dead (g : Graph Op Q) (w : List Op) : w.foldl g.step none = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem coherent (g : Graph Op Q) : Coherent g.source := by
  refine ⟨rfl,?_⟩
  intro u v b hv
  change (g.reached u).isSome = true
  change g.visible ((u ++ v).foldl g.step (some g.initial)) b = true at hv
  rw [List.foldl_append] at hv
  cases eq : g.reached u with
  | some => rfl
  | none =>
    change g.visible (v.foldl g.step (g.reached u)) b = true at hv
    rw [eq,dead] at hv
    cases b <;> contradiction

def pairStep (p : Graph Op Q) (q : Graph Op P) (x : Option Q × Option P) (a : Op) :=
  (p.step x.1 a, q.step x.2 a)

theorem pair_run (p : Graph Op Q) (q : Graph Op P) (u : Option Q) (v : Option P) (w : List Op) :
    w.foldl (pairStep p q) (u,v) = (w.foldl p.step u,w.foldl q.step v) := by
  induction w generalizing u v with
  | nil => rfl
  | cons a _ ih => exact ih (p.step u a) (q.step v a)

/-- A difference contains an operation word and whether it distinguishes a prefix
    or a return. Equality of the two reachable languages succeeds without unrolling cycles. -/
def compare [DecidableEq Q] [DecidableEq P] (alphabet : Enumeration Op) (p : Graph Op Q) (q : Graph Op P) :
    Option (Search.Finding Op) :=
  Search.inspect alphabet (p.states.option.pair q.states.option) (pairStep p q)
    (some p.initial,some q.initial) (fun x b => p.visible x.1 b != q.visible x.2 b)

theorem compare_none [DecidableEq Q] [DecidableEq P] (alphabet : Enumeration Op)
    (p : Graph Op Q) (q : Graph Op P) : compare alphabet p q = none ↔
      ∀ w b, p.source.cut w b ↔ q.source.cut w b := by
  simp only [compare, Search.inspect_none,pair_run,source,reached]
  exact forall_congr' fun w => forall_congr' fun b => by
    cases p.visible _ b <;> cases q.visible _ b <;> decide

theorem compare_some [DecidableEq Q] [DecidableEq P] (alphabet : Enumeration Op)
    (p : Graph Op Q) (q : Graph Op P) {d : Search.Finding Op} (hit : compare alphabet p q = some d) :
    ¬(p.source.cut d.word d.boundary ↔ q.source.cut d.word d.boundary) := by
  have bad := Search.inspect_some _ _ _ _ _ hit
  simp only [pair_run] at bad
  change ¬(p.visible _ _ = true ↔ q.visible _ _ = true)
  have ne : p.visible (p.reached d.word) d.boundary ≠ q.visible (q.reached d.word) d.boundary := by
    simpa [reached] using bad
  exact fun eq => ne (Bool.eq_iff_iff.mpr eq)

theorem compare_clients [DecidableEq Op] [DecidableEq Q] [DecidableEq P] (answer : ∀ a, R a)
    (alphabet : Enumeration Op) (p : Graph Op Q) (q : Graph Op P) : compare alphabet p q = none ↔
      Indistinguishable p.source q.source R := by
  rw [compare_none, clients_iff answer _ _ p.coherent q.coherent]
  simp [source]

/-- Turn a reported discrepancy into a real stack. An empty pending word is
    shared by all graphs, so a comparison never returns it as a discrepancy. -/
def witness [DecidableEq Op] (answer : ∀ a, R a) (d : Search.Finding Op) : TestStack R Unit Unit :=
  match d.boundary with
  | .returned => returnsExactly answer d.word
  | .pending => match d.word.reverse with
    | [] => .done
    | last::pre => watch (some last) (encodeReplies answer pre.reverse)

theorem witness_separates [DecidableEq Op] [DecidableEq Q] [DecidableEq P] (answer : ∀ a, R a)
    (alphabet : Enumeration Op) (p : Graph Op Q) (q : Graph Op P) {d : Search.Finding Op}
    (hit : compare alphabet p q = some d) :
    ¬(Allows p.source (witness answer d) ↔ Allows q.source (witness answer d)) := by
  classical
  have diff := compare_some _ _ _ hit
  obtain ⟨w,e⟩ := d
  cases e with
  | returned =>
    intro same
    rw [witness,returned_test answer p.source trivial, returned_test answer q.source trivial] at same
    exact diff (by simpa using not_congr same)
  | pending =>
    cases eq : w.reverse with
    | nil =>
      have nil : w = [] := by simpa using congrArg List.reverse eq
      subst w; exact False.elim (diff (iff_of_true p.coherent.root q.coherent.root))
    | cons a pre =>
      have word : w = pre.reverse ++ [a] := by simpa using congrArg List.reverse eq
      intro same
      simp only [witness,eq,prefix_test answer p.source trivial p.coherent,
        prefix_test answer q.source trivial q.coherent] at same
      apply diff
      simpa [word] using not_congr same

private def observedStep (p : Graph Op Q) (r : Recognizer Op) (x : Option Q × r.Carrier) (a : Op) :=
  (p.step x.1 a, r.join x.2 (r.word [a]))

private theorem observed_run (p : Graph Op Q) (r : Recognizer Op) (q : Option Q) (u w : List Op) :
    w.foldl (observedStep p r) (q,r.word u) = (w.foldl p.step q,r.word (u ++ w)) := by
  induction w generalizing u q with
  | nil => simp
  | cons a w ih =>
    simpa [observedStep, List.foldl_cons, ← r.append] using ih (p.step q a) (u ++ [a])

/-- Check a particular surrounding stack using any finite encoding of its
    observation. The compositional compiler supplies one for every stack. -/
def testWith [DecidableEq Q] (alphabet : Enumeration Op) (g : Graph Op Q) (r : Recognizer Op) :=
  letI := r.domain.equal
  Search.inspect alphabet (g.states.option.pair ⟨r.domain.enumerate (),r.domain.mem⟩) (observedStep g r)
    (some g.initial,r.word []) (fun x b => g.visible x.1 b && !r.answer x.2 b)

theorem test_correct [DecidableEq Q] (alphabet : Enumeration Op) (g : Graph Op Q) (r : Recognizer Op)
    (s : SavedStack.Stack (SavedStack.OpenFrame Op R) X Y)
    (recognizes : ∀ w b, r.run w b = install s (fun _ _ => true) w b) :
    testWith alphabet g r = none ↔ Accepts g.source s := by
  simp [testWith,Search.inspect_none,observed_run,source,reached,Accepts,← recognizes,Recognizer.run]

theorem test_compiled [DecidableEq Q] (alphabet : Enumeration Op) (g : Graph Op Q)
    (s : SavedStack.Stack (SavedStack.OpenFrame Op R) X Y) :
    testWith alphabet g (compile s) = none ↔ Accepts g.source s :=
  test_correct alphabet g _ s (compile_correct s)

end Graph
end Koto.OpenHandler.Discard.Recursive
