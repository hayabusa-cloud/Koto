import Proof.Exclusion

/-! A queued authority and an admitted request may both outlive the process
that created them. Exclusive reservations accumulate for one incarnation. -/
namespace Koto.Exclusion

inductive Place where
  | process (pid : Nat)
  | channel (id : Nat)
  | request (key : Lifetime.Key)
  deriving DecidableEq, Repr

abbrev Ref := Entry × Place

structure State where
  refs : List Ref := []
  reserved : List Nat := []
  deriving DecidableEq, Repr

def Valid (es : List Entry) (s : State) : Prop :=
  ∀ r ∈ s.refs, r.1 ∈ es ∧ ∀ p ∈ r.1.pins, p ∉ s.reserved

/-- A new source must take all its ranges before use. Delivery and submission
can copy an existing reference, whose locks continue to belong to the same
description. A physical completion or close can drop a reference. -/
inductive Step (es : List Entry) : State → State → Prop where
  | openClaim (listed : e ∈ es) (free : ∀ p ∈ e.pins, p ∉ s.reserved) :
      Step es s { s with refs := (e,.process pid) :: s.refs }
  | copy (held : (e,src) ∈ s.refs) :
      Step es s { s with refs := (e,dst) :: s.refs }
  | drop : Step es s { s with refs := s.refs.erase r }
  | crash (pid : Nat) : Step es s { s with refs := s.refs.filter fun r => r.2 != .process pid }
  | reserve (free : ∀ r ∈ s.refs, p ∉ r.1.pins) :
      Step es s { s with reserved := p :: s.reserved }

theorem Step.valid {es s t} (step : Step es s t) (valid : Valid es s) : Valid es t := by
  cases step with
  | openClaim listed free =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | h
    · exact ⟨listed,free⟩
    · exact valid r h
  | copy held =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | h
    · obtain ⟨listed,free⟩ := valid _ held
      exact ⟨listed,free⟩
    · exact valid r h
  | drop => exact fun r h => valid r (List.mem_of_mem_erase h)
  | crash pid => exact fun r h => valid r (List.mem_filter.mp h).1
  | reserve free =>
    intro r hr
    obtain ⟨listed,old⟩ := valid r hr
    exact ⟨listed,fun p hp mem => (List.mem_cons.mp mem).elim
      (fun eq => free r hr (eq ▸ hp)) (old p hp)⟩

theorem Step.retains {es s t} (step : Step es s t) : s.reserved ⊆ t.reserved := by
  cases step <;> simp

inductive Run (es : List Entry) : State → State → Prop where
  | refl : Run es s s
  | cons : Step es s m → Run es m t → Run es s t

theorem Run.valid {es s t} (run : Run es s t) (valid : Valid es s) : Valid es t := by
  induction run with
  | refl => exact valid
  | cons step _ ih => exact ih (step.valid valid)

theorem Run.retains {es s t} (run : Run es s t) : s.reserved ⊆ t.reserved := by
  induction run with
  | refl => exact fun _ h => h
  | cons step _ ih => exact fun _ h => ih (step.retains h)

/-- Once every potential borrower conflicts with a retained reservation,
copying, delayed delivery, new grants and process death all preserve exclusion. -/
theorem stable {es s t ps} (valid : Valid es s) (hit : Hits (needs es) ps)
    (kept : ps ⊆ s.reserved) (run : Run es s t) :
    ∀ r ∈ t.refs, r.1.borrows = false := by
  intro r hr
  obtain ⟨listed,free⟩ := run.valid valid r hr
  cases b : r.1.borrows
  · rfl
  · obtain ⟨p,pin,_,probed⟩ := (hits_iff ..).mp hit r.1 listed b
    exact False.elim (free p pin (run.retains (kept probed)))

/-- The host binding identifies every actual live loan with a retained
request reference to the same backing. A successful exclusion justifies
release even if the application did not receive the write result. -/
theorem release {es s t ps loans ledger resource} (valid : Valid es s)
    (hit : Hits (needs es) ps) (kept : ps ⊆ s.reserved) (run : Run es s t)
    (bound : ∀ k ∈ ledger.live, resource ∈ loans k →
      ∃ e, (e,Place.request k) ∈ t.refs ∧ e.borrows = true)
    (fresh : resource ∉ ledger.retired) :
    Lifetime.Step loans ledger (.release resource) { ledger with retired := resource :: ledger.retired } := by
  apply Lifetime.Step.release _ fresh
  intro k live loan
  obtain ⟨e,member,borrows⟩ := bound k live loan
  exact Bool.noConfusion (borrows.symm.trans (stable valid hit kept run _ member))

/-- An unread descriptor remains usable after the process that sent it dies. -/
theorem in_transit {es s} {e : Entry} {pid channel} (held : (e,Place.process pid) ∈ s.refs) :
    ∃ t, Run es s t ∧ (e, Place.channel channel) ∈ t.refs ∧
      ∀ k, ∃ u, Step es t u ∧ (e,Place.request k) ∈ u.refs := by
  let copied : State := { s with refs := (e,Place.channel channel) :: s.refs }
  let crashed : State := { copied with refs := copied.refs.filter fun r => r.2 != .process pid }
  have live : (e,Place.channel channel) ∈ crashed.refs := List.mem_filter.mpr ⟨List.mem_cons_self,by rfl⟩
  exact ⟨crashed,.cons (.copy held) (.cons (.crash pid) .refl),live,
    fun k => ⟨_,.copy (dst := .request k) live,List.mem_cons_self⟩⟩

/-- Without retaining an exclusive acquisition, both ranges can appear free
in succession while there is a borrower at every intermediate state. -/
theorem unretained :
    let a : Ref := (⟨true,[0]⟩,.process 0)
    let b : Ref := (⟨true,[1]⟩,.process 1)
    let es := [a.1,b.1]
    let s : State := ⟨[b],[]⟩
    let m : State := ⟨[a,b],[]⟩
    let t : State := ⟨[a],[]⟩
    minimum es = some [0,1] ∧ Step es s m ∧ Step es m t ∧
      occupied (s.refs.map Prod.fst) 0 = false ∧ occupied (t.refs.map Prod.fst) 1 = false ∧
      [s,m,t].all (fun state => !(clear (state.refs.map Prod.fst))) = true := by
  dsimp only
  exact ⟨rfl,.openClaim (by decide) (by simp),.drop (r := (⟨true,[1]⟩,.process 1)),rfl,rfl,rfl⟩

end Koto.Exclusion
