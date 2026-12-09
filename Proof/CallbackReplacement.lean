import Proof.CallbackGraphSearch

/-! A replacement can share permanently pending work with its predecessor.
    A literal observation may stop at the first request for which it lacks a reply. -/
namespace Koto.OpenHandler.Discard.Recursive

/-- An unfinished path is accounted for by an old prefix or by an actual new return. -/
def CoversPending (old new : Source A) : Prop :=
  ∀ w, new.cut w .pending → old.cut w .pending ∨ ∃ v, new.cut (w ++ v) .returned

/-- Exact inference from old cuts and new returns for observations closed under prefixes. -/
theorem coversPending_iff (old new : Source A) (co : Coherent old) : CoversPending old new ↔
    ∀ k : Observer A, PrefixClosed k → (∀ w b, old.cut w b → k w b = true) →
      (∀ w, new.cut w .returned → k w .returned = true) → ∀ w b, new.cut w b → k w b = true := by
  constructor
  · intro cover k down before returns w b hit
    cases b with
    | returned => exact returns w hit
    | pending =>
      rcases cover w hit with h | ⟨v,h⟩
      · exact before w .pending h
      · exact down w v .returned (returns _ h)
  · intro preserves w hw
    classical
    apply Classical.byContradiction; intro gap
    let k : Observer A := fun u _ => decide (¬List.IsPrefix w u)
    have down : PrefixClosed k := by
      intro u v b pass
      apply decide_eq_true
      intro pre
      exact (of_decide_eq_true pass) (pre.trans (List.prefix_append u v))
    have passOld : ∀ u b, old.cut u b → k u b = true := by
      intro u b hit
      apply decide_eq_true; rintro ⟨v,rfl⟩
      exact gap (Or.inl (co.earlier w v b hit))
    have passReturns : ∀ u, new.cut u .returned → k u .returned = true := by
      intro u hit
      apply decide_eq_true; rintro ⟨v,rfl⟩
      exact gap (Or.inr ⟨v,hit⟩)
    exact (of_decide_eq_true (preserves k down passOld passReturns w .pending hw)) (List.prefix_refl w)

theorem allows_of_covered (old new : Source A) (co : Coherent old) (cover : CoversPending old new)
    (s : TestStack R Unit Y) (before : Allows old s) (returns : Allows (fromReturns new) s) : Allows new s := by
  refine ⟨returns.1,(coversPending_iff old new co).mp cover (fun w b => install s (fun _ _ => true) (w.map some) b) ?_
    before.2 (fun w hit => returns.2 w .returned hit)⟩
  intro u v b yes
  apply install_closed s (k := fun _ _ => true) (by intro _ _ _ _; rfl) (u.map some) (v.map some) b
  simpa only [List.map_append] using yes

namespace Graph
variable {A Q P : Type} {R : A → Type}
variable (alphabet : Enumeration A) (p : Graph A Q) (q : Graph A P)

/-- A successful raw inclusion accounts for all installed handlers, for any reply types. -/
def inclusionGap [DecidableEq Q] [DecidableEq P] : Option (Search.Finding A) :=
  Search.inspect alphabet (p.states.option.pair q.states.option) (pairStep p q)
    (some p.initial,some q.initial) (fun s b => q.visible s.2 b && !p.visible s.1 b)

theorem inclusionGap_none [DecidableEq Q] [DecidableEq P] : inclusionGap alphabet p q = none ↔
    ∀ w b, q.source.cut w b → p.source.cut w b := by
  rw [inclusionGap,Search.inspect_none]
  apply forall_congr'; intro w; apply forall_congr'; intro b
  simp only [pair_run,source,reached]
  cases q.visible _ b <;> cases p.visible _ b <;> decide


private def mayReturn [DecidableEq P] (atState : Option P) :=
  (Search.table alphabet q.states.option q.step atState).any fun n => n.state.any q.returns

private theorem mayReturn_iff [DecidableEq P] (x : Option P) :
    mayReturn alphabet q x = true ↔ ∃ v : List A, (v.foldl q.step x).any q.returns = true := by
  constructor
  · intro yes
    obtain ⟨n,hn,pass⟩ := List.any_eq_true.mp yes
    exact ⟨n.reverseWord.reverse,Search.table_paths alphabet q.states.option q.step x n hn ▸ pass⟩
  · rintro ⟨v,pass⟩
    obtain ⟨n,hn,eq⟩ := Search.table_covers alphabet q.states.option q.step x v
    exact List.any_eq_true.mpr ⟨n,hn,by simpa only [eq] using pass⟩

private def orphan [DecidableEq P] (x : Option Q × Option P) : Bool :=
  x.1.isNone && x.2.isSome && !mayReturn alphabet q x.2

private theorem orphan_iff [DecidableEq P] (w : List A) :
    orphan alphabet q (w.foldl (pairStep p q) (some p.initial,some q.initial)) = true ↔
      q.source.cut w .pending ∧ ¬p.source.cut w .pending ∧ ¬∃ v, q.source.cut (w ++ v) .returned := by
  simp only [orphan,pair_run,Bool.and_eq_true,Bool.not_eq_true',source,visible,reached,List.foldl_append]
  rw [← Bool.not_eq_true,mayReturn_iff]
  cases w.foldl p.step (some p.initial) <;> simp

/-- Return a pending word absent from the old graph with no returning extension in the new graph. -/
def pendingGap [DecidableEq Q] [DecidableEq P] : Option (List A) :=
  (Search.inspect alphabet (p.states.option.pair q.states.option) (pairStep p q)
    (some p.initial,some q.initial) (fun x _ => orphan alphabet q x)).map (·.word)

theorem pendingGap_none [DecidableEq Q] [DecidableEq P] :
    pendingGap alphabet p q = none ↔ CoversPending p.source q.source := by
  simp only [pendingGap,Option.map_eq_none_iff,Search.inspect_none,forall_const]
  constructor
  · intro clear w hit
    apply Classical.byContradiction; intro absent
    have yes := (orphan_iff alphabet p q w).mpr ⟨hit,fun h => absent (Or.inl h),fun h => absent (Or.inr h)⟩
    simp [clear w] at yes
  · intro cover w
    rw [← Bool.not_eq_true,orphan_iff]
    rintro ⟨hit,miss,dead⟩
    exact (cover w hit).elim miss dead

theorem pendingGap_some [DecidableEq Q] [DecidableEq P] {w : List A} (hit : pendingGap alphabet p q = some w) :
    q.source.cut w .pending ∧ ¬p.source.cut w .pending ∧ ¬∃ v, q.source.cut (w ++ v) .returned := by
  obtain ⟨d,yes,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact (orphan_iff alphabet p q d.word).mp (Search.inspect_some _ _ _ _ _ yes)

variable (reply : (a : A) → Option (R a))

/-- The flag records whether the observer can answer the entire prefix. A final
    unanswerable request still has graph states at which to test its pending cut. -/
private def literalStep (s : Bool × Option Q × Option P) (a : A) : Bool × Option Q × Option P :=
  if s.1 then ((reply a).isSome,pairStep p q s.2 a) else (false,none,none)

private def offered (w : List A) := w.all fun a => (reply a).isSome

private theorem offered_prefix (w : List A) (ok : offered reply w = true) : offered reply w.dropLast = true := by
  exact List.all_eq_true.mpr fun a ha => (List.all_eq_true.mp ok) a ((List.dropLast_sublist w).subset ha)

private theorem literal_run (w : List A) :
    w.foldl (literalStep p q reply) (true,some p.initial,some q.initial) =
      (offered reply w, if offered reply w.dropLast then (p.reached w,q.reached w) else (none,none)) := by
  induction hw : w.reverse generalizing w with
  | nil =>
    obtain rfl : w = [] := by simpa using congrArg List.reverse hw
    rfl
  | cons a tail ih =>
    obtain rfl : w = tail.reverse ++ [a] := by simpa using congrArg List.reverse hw
    rw [List.foldl_append,ih tail.reverse (by simp)]
    cases h : offered reply tail.reverse with
    | false =>
      simp [literalStep,offered,List.all_append,show tail.reverse.all (fun a => (reply a).isSome) = false from h]
    | true =>
      rw [offered_prefix reply tail.reverse h]
      simp [literalStep,pairStep,offered,reached,List.foldl_append,
        show tail.reverse.all (fun a => (reply a).isSome) = true from h]

private def literalMiss (s : Bool × Option Q × Option P) (b : Boundary) : Bool :=
  (b == .pending || s.1) && q.visible s.2.2 b && !p.visible s.2.1 b

/-- All requests before an observable boundary have supplied replies. At a
    pending boundary, the last request itself is observable without an answer. -/
def Readable (w : List A) (b : Boundary) : Prop :=
  offered reply (if b = .returned then w else w.dropLast) = true

private theorem literalMiss_iff (w : List A) (b : Boundary) :
    literalMiss p q (w.foldl (literalStep p q reply) (true,some p.initial,some q.initial)) b = true ↔
      Readable reply w b ∧ q.source.cut w b ∧ ¬p.source.cut w b := by
  rw [literal_run]
  have prior := offered_prefix reply w
  cases h : offered reply w <;> cases h' : offered reply w.dropLast <;> cases b <;>
    simp_all [literalMiss,Readable,source,visible]

/-- Search all literal request and return tests with replies supplied by this signature. -/
def literalDifference [DecidableEq Q] [DecidableEq P] : Option (Search.Finding A) :=
  let pair := p.states.option.pair q.states.option
  let flags : Enumeration Bool := ⟨[false,true],by intro b; cases b <;> simp⟩
  Search.inspect alphabet (flags.pair pair) (literalStep p q reply) (true,some p.initial,some q.initial) (literalMiss p q)

theorem literalDifference_none [DecidableEq Q] [DecidableEq P] : literalDifference alphabet p q reply = none ↔
    ∀ w b, Readable reply w b → q.source.cut w b → p.source.cut w b := by
  rw [literalDifference,Search.inspect_none]
  apply forall_congr'; intro w; apply forall_congr'; intro b
  rw [← Bool.not_eq_true,literalMiss_iff]
  classical
  exact ⟨fun h r hit => Classical.byContradiction (fun miss => h ⟨r,hit,miss⟩),
    fun inclusion bad => bad.2.2 (inclusion bad.1 bad.2.1)⟩

theorem literalDifference_some [DecidableEq Q] [DecidableEq P] {d : Search.Finding A}
    (hit : literalDifference alphabet p q reply = some d) :
    Readable reply d.word d.boundary ∧ q.source.cut d.word d.boundary ∧ ¬p.source.cut d.word d.boundary :=
  (literalMiss_iff p q reply d.word d.boundary).mp (Search.inspect_some _ _ _ _ _ hit)

theorem literalDifference_witness [DecidableEq A] [DecidableEq Q] [DecidableEq P] {d : Search.Finding A}
    (hit : literalDifference alphabet p q reply = some d) :
    ∃ s, observeCut? reply d.word d.boundary = some s ∧ Allows p.source s ∧ ¬Allows q.source s := by
  obtain ⟨can,after,miss⟩ := literalDifference_some alphabet p q reply hit
  have ne : d.boundary = .pending → d.word ≠ [] := by
    rintro e nil
    exact miss (by rw [e,nil]; exact p.coherent.root)
  obtain ⟨s,yes⟩ := Option.isSome_iff_exists.mp ((observeCut_available reply d.word d.boundary ne).trans can)
  exact ⟨s,yes,(observeCut_spec reply _ _ yes p.source trivial p.coherent).mpr miss,
    fun ok => (observeCut_spec reply _ _ yes q.source trivial q.coherent).mp ok after⟩

/-- If every request has a supplied reply, the literal tests decide preservation
    for every typed installation, including on graphs with no normal returns. -/
theorem literalDifference_complete [DecidableEq A] [DecidableEq Q] [DecidableEq P]
    (allReplies : ∀ a, (reply a).isSome = true) : literalDifference alphabet p q reply = none ↔
      ∀ {Y : Type} (s : TestStack R Unit Y), Allows p.source s → Allows q.source s := by
  constructor
  · intro pass _ s ok
    refine ⟨trivial,fun w b cut => ok.2 w b ((literalDifference_none ..).mp pass w b ?_ cut)⟩
    exact List.all_eq_true.mpr fun a _ => allReplies a
  · intro ref
    cases h : literalDifference alphabet p q reply with
    | none => rfl
    | some d =>
      obtain ⟨s,_,old,bad⟩ := literalDifference_witness alphabet p q reply h
      exact (bad (ref s old)).elim

end Graph
end Koto.OpenHandler.Discard.Recursive
