import Proof.RoundObservation

/-! Derive a single directed message for a mandatory round. Only the
    close test may consult another site. The sender reads its pre-state.
    A failed test leaves all sites in the same state. -/
namespace Koto.Observation.Round
open Koto.OpenHandler.Discard.Recursive (Domain)

structure Route (I : Type) where
  judge : I
  sender : Option I
deriving DecidableEq, Repr

/-- Local steps may refuse. No step has access to a player name. -/
structure Protocol {I : Type} (Y : I → Type) (M : Type) where
  take : ∀ i, Y i → Option (Y i)
  send : ∀ i, Y i → M
  close : ∀ i, Y i → Option M → Option (Y i)

variable {I P M : Type} {Y : I → Type} {watch : I → P → Bool}

def Route.Covers (r : Route I) (watch : I → P → Bool) :=
  ∀ p, watch r.judge p = true ∨ ∃ i, r.sender = some i ∧ watch i p = true

variable [DecidableEq I]

def Route.message (r : Route I) (a : Protocol Y M) (y : ∀ i, Y i) : Option M :=
  r.sender.map fun i => a.send i (y i)

def Route.input (r : Route I) (a : Protocol Y M) (y : ∀ i, Y i) (i : I) :=
  if i = r.judge then r.message a y else none

def Protocol.offer (a : Protocol Y M) (r : Route I) (watch : I → P → Bool)
    (y : ∀ i, Y i) (e : Option P) (i : I) : Option (Y i) :=
  match e with
  | some p => if watch i p then a.take i (y i) else some (y i)
  | none => a.close i (y i) (r.input a y i)

def Protocol.step (a : Protocol Y M) (r : Route I) (watch : I → P → Bool) :
    Action (∀ i, Y i) (Option P) :=
  fun y e z => ∀ i, a.offer r watch y e i = some (z i)

theorem Protocol.deterministic (a : Protocol Y M) (r : Route I) :
    Deterministic (a.step r watch) := by
  intro y e z w u v
  funext i
  exact Option.some.inj ((u i).symm.trans (v i))

/-- Any amount of local storage and any message alphabet. -/
def Implementable (watch : I → P → Bool) (r : Route I) :=
  ∃ (Y : I → Type) (M : Type) (a : Protocol Y M), ∃ R k y n,
    Ranked (play true) (a.step r watch) R k ∧ R none y n

section Lower
variable {r : Route I} {a : Protocol Y M}
  {R : Option P → (∀ i, Y i) → Nat → Prop} {k n : Nat} {y : ∀ i, Y i}
  (sim : Ranked (play true) (a.step r watch) R k) (reset : R none y n)
include sim reset

private theorem enabled (p : P) :
    ∃ z m, a.step r watch y (some p) z ∧ R (some p) z m :=
  sim.forward reset ⟨rfl,rfl⟩

omit reset in
private theorem veto {x : Option P} {z : ∀ i, Y i} {m : Nat} (rel : R x z m)
    (e : Option P) (no : ∀ u, ¬ (play true).act x e u) :
    ∃ i, a.offer r watch z e i = none := by
  apply Classical.byContradiction
  intro pass
  have allowed (i) : ∃ w, a.offer r watch z e i = some w := by
    cases h : a.offer r watch z e i with
    | none => exact False.elim (pass ⟨i,h⟩)
    | some w => exact ⟨w,rfl⟩
  obtain ⟨u,_,weak,_⟩ := sim.lift rel (y' := fun i => (allowed i).choose)
    (e := e) (fun i => (allowed i).choose_spec)
  cases weak with
  | act step => exact no u step
  | silent step _ => exact False.elim step

/-- An end message cannot repair independent claims that never meet. -/
theorem overlap : Intersect watch := by
  intro p q
  obtain ⟨z,_,first,rel⟩ := enabled sim reset p
  obtain ⟨i,refused⟩ := veto sim rel (some q) (by simp [play])
  obtain ⟨_,_,next,_⟩ := enabled sim reset q
  have one := first i
  have two := next i
  cases hp : watch i p with
  | false =>
    simp [Protocol.offer,hp] at one
    rw [show a.offer r watch z (some q) i = a.offer r watch y (some q) i by
      simp [Protocol.offer,one]] at refused
    rw [two] at refused
    contradiction
  | true =>
    refine ⟨i,hp,?_⟩
    cases hq : watch i q with
    | false => simp [Protocol.offer,hq] at refused
    | true => rfl

/-- At every reset, a site must distinguish the empty prefix from
    every successful claim, using its own observation or its inbox. -/
theorem distinguish :
    ∃ i, ∀ p z, a.step r watch y (some p) z →
      watch i p = true ∨ r.input a z i ≠ r.input a y i := by
  obtain ⟨i,no⟩ := veto sim reset none (by simp [play])
  refine ⟨i,?_⟩
  intro p z step
  obtain ⟨w,_,claim,rel⟩ := enabled sim reset p
  obtain rfl := a.deterministic r claim step
  obtain ⟨_,_,finish,_⟩ := sim.forward rel (e := none) (u := none)
    ⟨rfl,.inr (by simp)⟩
  cases hp : watch i p with
  | true => exact .inl rfl
  | false =>
    right
    intro same
    have eq := claim i
    simp [Protocol.offer,hp] at eq
    have ok := finish i
    simp only [Protocol.offer,same,← eq] at ok
    have bad := no.symm.trans ok
    contradiction

/-- With no universal observer the judge must receive different
    messages before and after every claim it cannot see. -/
theorem informative (blind : ¬ Common watch) (p : P) (miss : watch r.judge p = false)
    (step : a.step r watch y (some p) z) : r.message a z ≠ r.message a y := by
  obtain ⟨i,sep⟩ := distinguish sim reset
  by_cases hi : i = r.judge
  · subst i
    simpa [Route.input,miss] using sep p z step
  · apply False.elim
    apply blind
    refine ⟨i,fun q => ?_⟩
    obtain ⟨w,_,claim,_⟩ := enabled sim reset q
    simpa [Route.input,hi] using sep q w claim

/-- In particular the wire needs at least two distinguishable payloads
    at every reset. A fixed acknowledgement is insufficient. -/
theorem two_values (blind : ¬ Common watch) :
    ∃ i p z, r.sender = some i ∧ i ≠ r.judge ∧
      a.step r watch y (some p) z ∧ a.send i (z i) ≠ a.send i (y i) := by
  have missing : ∃ p, watch r.judge p = false := by
    apply Classical.byContradiction
    intro all
    apply blind
    refine ⟨r.judge,fun p => ?_⟩
    cases h : watch r.judge p
    · exact False.elim (all ⟨p,h⟩)
    · rfl
  obtain ⟨p,hp⟩ := missing
  obtain ⟨z,_,step,_⟩ := enabled sim reset p
  have ne := informative sim reset blind p hp step
  cases hs : r.sender with
  | none => simp [Route.message,hs] at ne
  | some i =>
    simp [Route.message,hs] at ne
    refine ⟨i,p,z,rfl,?_,step,ne⟩
    rintro rfl
    have same := step r.judge
    simp [Protocol.offer,hp] at same
    exact ne (congrArg (a.send r.judge) same.symm)

theorem coverage (blind : ¬ Common watch) : r.Covers watch := by
  intro p
  cases hp : watch r.judge p with
  | true => exact .inl rfl
  | false =>
    obtain ⟨z,_,step,_⟩ := enabled sim reset p
    have ne := informative sim reset blind p hp step
    cases hs : r.sender with
    | none => simp [Route.message,hs] at ne
    | some i =>
      refine .inr ⟨i,rfl,?_⟩
      cases hi : watch i p with
      | true => rfl
      | false =>
        have eq := step i
        simp [Protocol.offer,hi] at eq
        simp [Route.message,hs,eq] at ne
end Lower

/-- The sender reports just its bit. The judge combines it with its own.
    A successful close clears every bit together. -/
def Route.table (r : Route I) : Protocol (fun _ : I => Bool) Bool where
  take _ used := if used then none else some true
  send _ used := used
  close i used msg :=
    if i = r.judge then
      if used || msg.getD false then some false else none
    else some false

private theorem evidence (r : Route I) (p : P) (cover : r.Covers watch) :
    (watch r.judge p || (r.message r.table (bits watch (some p))).getD false) = true := by
  rcases cover p with seen | ⟨i,wire,seen⟩
  · simp [seen]
  · simp [Route.message,Route.table,bits,wire,seen]

private theorem advance {r : Route I} (cover : r.Covers watch)
    (ok : (play true).act x e u) :
    r.table.step r watch (bits watch x) e (bits watch u) := by
  obtain ⟨rfl,pre⟩ := ok
  intro i
  cases u with
  | some p =>
    cases (show x = none from pre)
    cases h : watch i p <;> simp [Protocol.offer,Route.table,bits,h]
  | none =>
    cases x with
    | none => simp at pre
    | some p =>
      by_cases hi : i = r.judge
      · subst i
        simp only [Protocol.offer,Route.input]
        change (if r.judge = r.judge then
          (if (watch r.judge p || (r.message r.table (bits watch (some p))).getD false)
          then some false else none) else some false) = some false
        simp [evidence r p cover]
      · simp [Protocol.offer,Route.table,hi,bits]

private theorem justify {r : Route I} (meet : Intersect watch)
    (step : r.table.step r watch (bits watch x) e z) :
    (play true).act x e e := by
  refine ⟨rfl,?_⟩
  cases e with
  | none =>
    right
    intro empty
    subst x
    have seen := step r.judge
    cases wire : r.sender <;>
      simp [Protocol.offer,Route.table,Route.input,Route.message,bits,wire] at seen
  | some p =>
    cases x with
    | none => rfl
    | some q =>
      obtain ⟨i,hp,hq⟩ := meet p q
      have seen := step i
      simp [Protocol.offer,Route.table,bits,hp,hq] at seen

theorem Route.ranked {r : Route I} (meet : Intersect watch) (cover : r.Covers watch) :
    Ranked (play true) (r.table.step r watch) (fun x y n => y = bits watch x ∧ n = 0) 0 := by
  constructor
  · rintro _ _ _ ⟨_,rfl⟩; exact Nat.zero_le _
  · intro _ _ _ _ _ step; exact False.elim step
  · rintro _ _ _ ⟨_,bad⟩; contradiction
  · rintro _ _ _ _ _ ⟨rfl,rfl⟩ step
    exact ⟨_,0,advance cover step,rfl,rfl⟩
  · rintro _ _ e _ ⟨rfl,_⟩ step
    have ok := justify meet step
    exact ⟨e,0,ok,r.table.deterministic r step (advance cover ok),rfl⟩

/-- One end message works exactly when two sites jointly see every claim
    and pairwise exclusion is already possible at claim time. The sites
    may coincide, in which case a local decision suffices. -/
theorem coordinated_iff :
    (∃ r, Implementable watch r) ↔ Intersect watch ∧ ∃ r : Route I, r.Covers watch := by
  constructor
  · rintro ⟨r,_,_,_,_,_,_,_,sim,rel⟩
    refine ⟨overlap sim rel,?_⟩
    by_cases common : Common watch
    · obtain ⟨i,seen⟩ := common
      exact ⟨⟨i,none⟩,fun p => .inl (seen p)⟩
    · exact ⟨r,coverage sim rel common⟩
  · rintro ⟨meet,r,cover⟩
    exact ⟨r,_,_,r.table,_,0,bits watch none,0,Route.ranked meet cover,rfl,rfl⟩

/-- Prefer zero messages. The second search tests existing site pairs
    only after a local decision has been ruled out. -/
def coordinate (sites : Domain I) (players : Domain P) (watch : I → P → Bool) :
    Option (Route I) :=
  let ps := players.enumerate ()
  let is := sites.enumerate ()
  if ps.all fun p => ps.all fun q => is.any fun i => watch i p && watch i q then
    match is.find? (fun i => ps.all (watch i)) with
    | some i => some ⟨i,none⟩
    | none =>
      (((sites.pair sites).enumerate ()).find? fun (i,j) =>
        ps.all fun p => watch i p || watch j p).map fun (i,j) => ⟨i,some j⟩
  else none

section Compiler
variable {sites : Domain I} {players : Domain P} {r : Route I}

omit [DecidableEq I] in
private theorem found (ok : coordinate sites players watch = some r) :
    Intersect watch ∧ r.Covers watch ∧ (r.sender = none ↔ Common watch) := by
  unfold coordinate at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i meet
  refine ⟨by simpa [Intersect,List.all_eq_true,List.any_eq_true,sites.mem,players.mem] using meet,?_⟩
  split at ok
  · rename_i i localSite
    cases ok
    have sees : ∀ p, watch i p = true := by
      simpa [List.all_eq_true,players.mem] using List.find?_some localSite
    exact ⟨fun p => .inl (sees p),fun _ => ⟨i,sees⟩,fun _ => rfl⟩
  · rename_i no
    obtain ⟨⟨i,j⟩,pair,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    have both : ∀ p, watch i p = true ∨ watch j p = true := by
      simpa [List.all_eq_true,players.mem] using List.find?_some pair
    have blind : ¬ Common watch := by
      rintro ⟨u,all⟩
      exact List.find?_eq_none.mp no u (sites.mem u) (List.all_eq_true.mpr fun p _ => all p)
    refine ⟨?_,by simp [blind]⟩
    intro p
    exact (both p).imp_right (fun h => ⟨j,rfl,h⟩)

theorem coordinate_iff (sites : Domain I) (players : Domain P) :
    (coordinate sites players watch).isSome = true ↔ ∃ r, Implementable watch r := by
  rw [coordinated_iff]
  constructor
  · intro accepted
    obtain ⟨r,h⟩ := Option.isSome_iff_exists.mp accepted
    exact ⟨(found h).1,r,(found h).2.1⟩
  · rintro ⟨meet,⟨i,sender⟩,cover⟩
    unfold coordinate
    dsimp only
    split
    · split
      · rfl
      · rename_i no
        cases sender with
        | none =>
          have all : ∀ p, watch i p = true := by simpa [Route.Covers] using cover
          exact False.elim (List.find?_eq_none.mp no i (sites.mem i)
            (List.all_eq_true.mpr fun p _ => all p))
        | some j =>
          rw [Option.isSome_map,List.find?_isSome]
          refine ⟨(i,j),(sites.pair sites).mem _,?_⟩
          simpa [List.all_eq_true,players.mem,Route.Covers] using cover
    · rename_i fail
      apply False.elim
      apply fail
      simpa [Intersect,List.all_eq_true,List.any_eq_true,players.mem,sites.mem] using meet

theorem implements_route (ok : coordinate sites players watch = some r) :
    Ranked (play true) (r.table.step r watch) (fun x y n => y = bits watch x ∧ n = 0) 0 :=
  Route.ranked (found ok).1 (found ok).2.1

omit [DecidableEq I] in
/-- The compiler inserts an edge only if every independent family of
    local monitors fails, even with arbitrary state spaces. -/
theorem sends_iff (ok : coordinate sites players watch = some r) :
    r.sender ≠ none ↔ ¬ ∃ Y k, Distributed (play true) none (read watch) Y k := by
  rw [mandatory]
  exact not_congr (found ok).2.2
end Compiler

/-- Prepare one message before consulting any sites. A claim is local
    to its watchers. Only the judge receives the message on a close. -/
def Protocol.prepare (a : Protocol Y M) (r : Route I) (watch : I → P → Bool)
    (y : ∀ i, Y i) : Option P → Option M × (∀ i, Option (Y i))
  | some p => (none,fun i => if watch i p then a.take i (y i) else some (y i))
  | none =>
    let msg := r.message a y
    (msg,fun i => a.close i (y i) (if i = r.judge then msg else none))

/-- The joint decision either returns all next states or commits none.
    A refusal still records any message sent for this attempt. -/
def Protocol.attempt (a : Protocol Y M) (sites : Domain I) (r : Route I)
    (watch : I → P → Bool) (y : ∀ i, Y i) (e : Option P) :
    Option M × Option (∀ i, Y i) :=
  let (msg,vote) := a.prepare r watch y e
  (msg,if h : (sites.enumerate ()).all (fun i => (vote i).isSome) then
    some fun i => (vote i).get (List.all_eq_true.mp h i (sites.mem i))
  else none)

theorem Protocol.packet (a : Protocol Y M) (sites : Domain I) (r : Route I)
    (watch : I → P → Bool) (y : ∀ i, Y i) (e : Option P) :
    (a.attempt sites r watch y e).1 = if e.isSome then none else r.message a y := by
  cases e <;> rfl

theorem Protocol.attempt_iff (a : Protocol Y M) (sites : Domain I) (r : Route I)
    (watch : I → P → Bool) (y z : ∀ i, Y i) (e : Option P) :
    (a.attempt sites r watch y e).2 = some z ↔ a.step r watch y e z := by
  have same (i : I) : (a.prepare r watch y e).2 i = a.offer r watch y e i := by
    cases e <;> rfl
  simp only [Protocol.step,← same,Protocol.attempt]
  split
  · rename_i pass
    rw [Option.some.injEq]
    constructor
    · rintro rfl i
      exact (Option.some_get _).symm
    · intro agree
      funext i
      exact Option.some.inj ((Option.some_get _).trans (agree i))
  · rename_i rejected
    have no : ¬ ∀ i, (a.prepare r watch y e).2 i = some (z i) := by
      intro yes
      exact rejected (List.all_eq_true.mpr fun i _ => by simp [yes i])
    simp [no]

/-- The result includes the exact successor. If the event is illegal
    no successor can be committed, even at a site that voted yes. -/
theorem attempt_exact {sites : Domain I} {players : Domain P} {r : Route I}
    (ok : coordinate sites players watch = some r) (x e : Option P) (z : I → Bool) :
    (r.table.attempt sites r watch (bits watch x) e).2 = some z ↔
      (play true).act x e e ∧ z = bits watch e := by
  rw [Protocol.attempt_iff]
  have sim := implements_route ok
  constructor
  · intro step
    obtain ⟨u,_,act,eq,_⟩ := sim.backward (x := x) ⟨rfl,rfl⟩ step
    cases act.1
    exact ⟨act,eq⟩
  · rintro ⟨act,rfl⟩
    obtain ⟨_,_,step,rfl,_⟩ := sim.forward ⟨rfl,rfl⟩ act
    exact step

end Koto.Observation.Round
