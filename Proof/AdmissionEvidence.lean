import Proof.AdmissionProtocol

/-! An owner's receipts are compatible with an execution in which no physical
    request has started. Either every borrowing route is excluded or some
    submission can still start after those same receipts. -/
namespace Koto.LoanAuthority
open Lifetime (Key)
open Sequence (Resource)

inductive Receipt where
  | seal (site : Nat) (keys : List Key)
  | disposition (q : Key)
  deriving DecidableEq, Repr

def Op.receipts : Op → List Receipt
  | .site i m => match m with
    | .grant _ | .forget _ | .seal => []
    | .report keys => [.seal i keys]
  | .withdraw _ | .physical _ => []
  | .learn q => [.disposition q]

def View.hear (v : View) : Receipt → View
  | .seal i keys => {v with report := fun j => if j = i then (v.report j).or (some keys) else v.report j}
  | .disposition q => {v with finished := fun k => decide (k = q) || v.finished k}

private theorem gate_receipt {g dst : Gate} {d : List Key} {m : Message} (ok : g.receive d m = some dst) :
    dst.report = match m with
      | .report ks => g.report.or (some ks)
      | .grant _ | .forget _ | .seal => g.report := by
  cases m <;> simp only [Gate.receive] at ok
  all_goals split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | rfl | (rename_i conditions; simp_all [Gate.report])
  all_goals split <;> simp_all

private theorem step_view {f : Resource} {k : Kind} {rs : List Route} {s t : Net} {op : Op}
    (ok : advance f k rs s op = some t) : t.view = op.receipts.foldl View.hear s.view := by
  cases op with
  | site i m =>
    obtain ⟨dst,changed,rfl⟩ := Option.map_eq_some_iff.mp ok
    have local_ := gate_receipt changed
    cases m <;> simp [Op.receipts,View.hear,Net.view,Net.withGate] at local_ ⊢
    all_goals refine ⟨?_,rfl⟩; funext j; by_cases eq : j = i <;> simp [eq,local_]
  | learn q =>
    simp only [advance] at ok; split at ok <;> try contradiction
    cases ok
    simp [Op.receipts,View.hear,Net.view]
  | withdraw q =>
    simp only [advance] at ok; split at ok <;> try contradiction
    cases ok; rfl
  | physical e =>
    cases e <;> simp only [advance] at ok <;> split at ok <;> try contradiction
    all_goals cases ok; rfl

/-- Folding only the owner's received messages reconstructs its exact view,
    including the identity named by a diagnostic when reports are permuted. -/
theorem only_receipts {f : Resource} {k : Kind} {rs : List Route} {s t : Net} {ops : List Op}
    (ok : run f k rs s ops = some t) : t.view = (ops.flatMap Op.receipts).foldl View.hear s.view := by
  induction ops generalizing s with
  | nil => cases ok; rfl
  | cons op rest ih =>
    obtain ⟨mid,one,tail⟩ := Option.bind_eq_some_iff.mp ok
    simp only [List.flatMap_cons,List.foldl_append,← step_view one]
    exact ih tail

theorem received_verdict {f : Resource} {k : Kind} {rs : List Route} {ops : List Op}
    {out : Option (Route × Obstacle)} (ok : evidence f k rs ops = some out) :
    obstruction k ((ops.flatMap Op.receipts).foldl View.hear ({} : Net).view) rs = out := by
  obtain ⟨s,ran,_,_,verdict⟩ := evidence_sound ok
  exact only_receipts ran ▸ verdict

theorem run_append (f : Resource) (k : Kind) (rs : List Route) (s : Net) (xs ys : List Op) :
    run f k rs s (xs ++ ys) = (run f k rs s xs).bind (fun m => run f k rs m ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [run, ih, Option.bind_assoc]

/-- Rows and dispositions are listed most recent first. Gates may seal at
    different times. Every distinct row is an observation of a specific gate. -/
abbrev Rows := List (Nat × List Key)

private def rowAt (i : Nat) : Rows → Option (List Key)
  | [] => none
  | (j,ks) :: rows => if i = j then some ks else rowAt i rows

private theorem absent_row {i : Nat} {rows : Rows} (fresh : i ∉ rows.map Prod.fst) :
    rowAt i rows = none := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp only [List.map_cons,List.mem_cons,not_or] at fresh; simp [rowAt,fresh.1,ih fresh.2]

def gateAt (rows : Rows) (i : Nat) : Gate :=
  match rowAt i rows with
  | none => {}
  | some ks => ⟨.reported,ks⟩

theorem gateAt_map {sites : List Nat} {i : Nat} (keys : Nat → List Key) (member : i ∈ sites) :
    gateAt (sites.map fun j => (j,keys j)) i = ⟨.reported,keys i⟩ := by
  induction sites with
  | nil => simp at member
  | cons j rest ih =>
    by_cases eq : i = j
    · simp [gateAt,rowAt,eq]
    · simpa [gateAt,rowAt,eq] using ih ((List.mem_cons.mp member).resolve_left eq)

def recorded (rows : Rows) (done_ : List Key) : Net :=
  { gates := gateAt rows, disposed := done_, learned := done_ }

def notices (rows : Rows) (done_ : List Key) : List Receipt :=
  done_.reverse.map .disposition ++ rows.reverse.map (fun (i,ks) => .seal i ks)

private theorem record_done (f : Resource) (k : Kind) (rs : List Route) (done_ : List Key) :
    ∃ ops, run f k rs {} ops = some (recorded [] done_) ∧ ops.flatMap Op.receipts = notices [] done_ := by
  induction done_ with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons q rest ih =>
    obtain ⟨ops,ran,seen⟩ := ih
    refine ⟨ops ++ [.withdraw q,.learn q], ?_, ?_⟩
    · simp [run_append, ran, run, advance, recorded]
    · simp [seen, notices, Op.receipts]

private theorem grant_list (f : Resource) (k : Kind) (rs : List Route) (s : Net) (i : Nat)
    (initialGate : s.gates i = {}) (ks : List Key) :
    run f k rs s (ks.reverse.map (fun q => .site i (.grant q))) =
      some (s.withGate i ⟨.openGate,ks⟩) := by
  induction ks with
  | nil =>
    change some s = some (s.withGate i {})
    congr 1
    cases s with | mk gates disposed learned ledger =>
      simp only [Net.withGate, Net.mk.injEq, and_true]
      funext j; by_cases eq : j = i
      · simp [eq]
        exact initialGate
      · simp [eq]
  | cons q rest ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,run_append,ih]
    simp [run,advance,Gate.receive,Net.withGate]
    funext j; by_cases h : j = i <;> simp [h]

private theorem spend_row (f : Resource) (k : Kind) (rs : List Route) (rows : Rows) (done_ : List Key)
    (i : Nat) (ks : List Key) (fresh : i ∉ rows.map Prod.fst) :
    ∃ ops, run f k rs (recorded rows done_) ops = some (recorded ((i,ks)::rows) done_) ∧
      ops.flatMap Op.receipts = [.seal i ks] := by
  have empty : (recorded rows done_).gates i = {} := by
    simp [recorded,gateAt,absent_row fresh]
  let grants_ : List Op := ks.reverse.map fun q => .site i (.grant q)
  refine ⟨grants_ ++ [.site i .seal,.site i (.report ks)], ?_, ?_⟩
  · rw [run_append, grant_list f k rs _ i empty ks]
    simp [run,advance,Gate.receive,Net.withGate,recorded]
    funext j; by_cases eq : j = i
    · simp [gateAt,rowAt,eq]
    · simp [gateAt,rowAt,eq]
  · simp [grants_,List.flatMap_append,Op.receipts]

theorem realize_receipts (f : Resource) (k : Kind) (rs : List Route) (rows : Rows) (done_ : List Key)
    (distinct : (rows.map Prod.fst).Nodup) :
    ∃ ops, run f k rs {} ops = some (recorded rows done_) ∧ ops.flatMap Op.receipts = notices rows done_ := by
  induction rows with
  | nil => exact record_done f k rs done_
  | cons row rows ih =>
    obtain ⟨fresh,tailDistinct⟩ := List.nodup_cons.mp distinct
    obtain ⟨before,ran,seen⟩ := ih tailDistinct
    obtain ⟨after,step,sent⟩ := spend_row f k rs rows done_ row.1 row.2 fresh
    exact ⟨before ++ after, by simp [run_append,ran,step], by simp [seen,sent,notices,List.append_assoc]⟩

/-- The owner may receive dispositions between any two reports. Retransmitted
    reports must name the same outstanding identities, in any order. -/
inductive Received : List Receipt → Rows → List Key → Prop where
  | nil : Received [] [] []
  | disposition (prior : Received word rows done_) :
      Received (word ++ [.disposition q]) rows (q :: done_)
  | first (prior : Received word rows done_) (fresh : i ∉ rows.map Prod.fst) :
      Received (word ++ [.seal i ks]) ((i,ks)::rows) done_
  | repeatReport (prior : Received word rows done_) (atSite : gateAt rows i = ⟨.reported,old⟩)
      (same : (∀ q ∈ ks, q ∈ old) ∧ (∀ q ∈ old, q ∈ ks)) :
      Received (word ++ [.seal i ks]) rows done_

theorem realize_observed {f : Resource} {k : Kind} {rs : List Route} {rows : Rows}
    {done_ : List Key} {word : List Receipt} (received : Received word rows done_) :
    ∃ ops, run f k rs {} ops = some (recorded rows done_) ∧ ops.flatMap Op.receipts = word := by
  induction received with
  | nil => exact ⟨[],rfl,rfl⟩
  | @disposition word rows done_ q _ ih =>
    obtain ⟨xs,ran,seen⟩ := ih
    exact ⟨xs ++ [.withdraw q,.learn q],by simp [run_append,ran,run,advance,recorded],by simp [seen,Op.receipts]⟩
  | @first word rows done_ i ks _ fresh ih =>
    obtain ⟨xs,ran,seen⟩ := ih
    obtain ⟨ys,more,sent⟩ := spend_row f k rs rows done_ i ks fresh
    exact ⟨xs ++ ys,by simp [run_append,ran,more],by simp [seen,sent]⟩
  | @repeatReport word rows done_ i old ks _ atSite same ih =>
    obtain ⟨xs,ran,seen⟩ := ih
    refine ⟨xs ++ [.site i (.report ks)],?_,by simp [seen,Op.receipts]⟩
    simp [run_append,ran,run,advance,Gate.receive,recorded,atSite,Net.withGate]
    refine ⟨same, ?_⟩
    funext j; by_cases eq : j = i <;> simp [eq,atSite]

/-- At an unreported gate the issuer may still acquire a new grant.
    Previously issued grants at reported gates can be delivered at submission. -/
private theorem fill_route (f : Resource) (k : Kind) (rs : List Route) (s : Net) (sites : List Nat)
    (q : Key) (fillable : ∀ i ∈ sites, (s.gates i).phase = .openGate ∨ q ∈ (s.gates i).pins) :
    ∃ ops t, run f k rs s ops = some t ∧ ops.flatMap Op.receipts = [] ∧ t.ledger = s.ledger ∧
      t.disposed = s.disposed ∧ (∀ j, (s.gates j).pins ⊆ (t.gates j).pins) ∧
      (∀ j, (t.gates j).phase = (s.gates j).phase) ∧
      (∀ i ∈ sites, q ∈ (t.gates i).pins) := by
  induction sites with
  | nil => exact ⟨[],s,rfl,rfl,rfl,rfl,fun _ _ h => h,fun _ => rfl,by simp⟩
  | cons i tail ih =>
    obtain ⟨ops,m,ran,seen,ledger,disposed,extends_,phase,held⟩ :=
      ih (fun j mem => fillable j (List.mem_cons_of_mem _ mem))
    by_cases present : q ∈ (m.gates i).pins
    · exact ⟨ops,m,ran,seen,ledger,disposed,extends_,phase,fun j mem =>
        (List.mem_cons.mp mem).elim (fun eq => eq ▸ present) (held j)⟩
    · have opened : (m.gates i).phase = .openGate :=
        (phase i).trans ((fillable i List.mem_cons_self).resolve_right (fun h => present (extends_ i h)))
      let t := m.withGate i {m.gates i with pins := q :: (m.gates i).pins}
      have more : ∀ j, (m.gates j).pins ⊆ (t.gates j).pins := by
        intro j a mem; by_cases eq : j = i <;> simp [t,Net.withGate,eq] at *
        all_goals first | exact Or.inr mem | assumption
      refine ⟨ops ++ [.site i (.grant q)],t,?_,by simp [seen,Op.receipts],ledger,disposed,
        fun j _ h => more j (extends_ j h),?_,?_⟩
      · simp [run_append,ran,run,advance,Gate.receive,opened,t]
      · intro j; by_cases eq : j = i <;> simp [t,Net.withGate,eq,phase]
      · intro j mem
        rcases List.mem_cons.mp mem with eq | mem
        · simp [t,Net.withGate,eq]
        · exact more j (held j mem)

def FreshKinds (k : Kind) (routes : List Route) :=
  ∀ r ∈ routes, ∀ avoid : List Key, ∃ q ∉ avoid, k q = some r.kind

/-- Each obstruction has a physically admissible counterhistory under exactly
    the reported rows and dispositions. The competing prefix has no previous
    admissions, including when the same outstanding identity occurs at several
    gates. A site merely missing from a route is insufficient to block it. -/
private theorem escape_from {f : Resource} {k : Kind} {rs : List Route} {rows : Rows} {done_ : List Key}
    {word : List Receipt} (realized : ∃ ops, run f k rs {} ops = some (recorded rows done_) ∧ ops.flatMap Op.receipts = word) (supply : FreshKinds k rs) {r : Route} {w : Obstacle}
    (blocked : obstruction k (recorded rows done_).view rs = some (r,w)) :
    ∃ before s q t, run f k rs {} before = some s ∧ before.flatMap Op.receipts = word ∧
      s.ledger = {} ∧ k q = some r.kind ∧ (∀ x, w = .named x → x = q) ∧
      advance f k rs s (.physical (.admit q)) = some t := by
  obtain ⟨mem,obstacle⟩ := obstruction_mem blocked
  obtain ⟨q,typed,undone,holds,identity⟩ : ∃ q, k q = some r.kind ∧ q ∉ done_ ∧
      (∀ i ∈ r.sites, ((recorded rows done_).gates i).phase = .openGate ∨
        q ∈ ((recorded rows done_).gates i).pins) ∧ (∀ x, w = .named x → x = q) := by
    cases w with
    | fresh =>
      obtain ⟨q,undone,hk⟩ := supply r mem done_
      have all := (fresh_exact ..).mp obstacle
      refine ⟨q,hk,undone,?_,by simp⟩
      intro i h
      have no := all i h
      cases atI : rowAt i rows with
      | none => simp [recorded,gateAt,atI]
      | some ks => simp [recorded,gateAt,Net.view,Gate.report,atI] at no
    | named q =>
      obtain ⟨hk,undone,held⟩ := (possible_iff ..).mp (named_possible obstacle)
      refine ⟨q,hk,of_decide_eq_false undone,?_,by simp⟩
      intro i h
      cases atI : rowAt i rows with
      | none => simp [recorded,gateAt,atI]
      | some ks =>
        have member := held i h ks (by simp [recorded,gateAt,Net.view,Gate.report,atI])
        exact Or.inr (by simpa [recorded,gateAt,atI] using member)
  obtain ⟨ops,start,seen⟩ := realized
  obtain ⟨extra,s,ran,silent,ledger,disposed,_,_,held⟩ :=
    fill_route f k rs (recorded rows done_) r.sites q holds
  have eligible_ : eligible rs k s.gates q := by
    simp [eligible,typed,grants]; exact ⟨r,mem,rfl,held⟩
  refine ⟨ops ++ extra,s,q,{s with ledger := {s.ledger with issued := q :: s.ledger.issued, live := q :: s.ledger.live}},by simp [run_append,start,ran],by simp [seen,silent],ledger,
    typed,identity,?_⟩
  simp [advance,ledger,disposed,recorded,undone,eligible_]

theorem escaping_admission {f : Resource} {k : Kind} {rs : List Route} {rows : Rows} {done_ : List Key}
    (distinct : (rows.map Prod.fst).Nodup) (supply : FreshKinds k rs) {r : Route} {w : Obstacle}
    (blocked : obstruction k (recorded rows done_).view rs = some (r,w)) :
    ∃ before s q t, run f k rs {} before = some s ∧ before.flatMap Op.receipts = notices rows done_ ∧
      s.ledger = {} ∧ k q = some r.kind ∧ (∀ x, w = .named x → x = q) ∧
      advance f k rs s (.physical (.admit q)) = some t := by
  exact escape_from (realize_receipts f k rs rows done_ distinct) supply blocked

theorem escape_after_receipts {f : Resource} {k : Kind} {rs : List Route} {rows : Rows} {done_ : List Key}
    {word : List Receipt} (seen : Received word rows done_) (supply : FreshKinds k rs) {r : Route} {w : Obstacle}
    (blocked : obstruction k (recorded rows done_).view rs = some (r,w)) :
    ∃ before s q t, run f k rs {} before = some s ∧ before.flatMap Op.receipts = word ∧
      s.ledger = {} ∧ k q = some r.kind ∧ (∀ x, w = .named x → x = q) ∧
      advance f k rs s (.physical (.admit q)) = some t := by
  exact escape_from (realize_observed seen) supply blocked

def twoSites (east west : List Key) : View :=
  (recorded [(0,east),(1,west)] []).view

theorem singleton_probe (east : List Key) (q : Key) :
    obstruction (fun _ => some 0) (twoSites east [q]) [⟨0,[0,1]⟩] = none ↔ q ∉ east := by
  rw [obstruction_exact]
  simp [possible_iff, twoSites,recorded,Net.view,Gate.report,gateAt,rowAt]
  constructor
  · intro all; exact (all q).resolve_right (by simp)
  · intro no x; by_cases eq : x = q
    · exact Or.inl (eq ▸ no)
    · exact Or.inr eq

/-- One independently chosen report must distinguish every membership query
    available to a second site, even though neither site has submitted I/O. -/
theorem distinguish_reports {M : Type} (encode : List Key → M) (release : M → Key → Prop)
    (exact_ : ∀ ks q, release (encode ks) q ↔
      obstruction (fun _ => some 0) (twoSites ks [q]) [⟨0,[0,1]⟩] = none)
    {xs ys : List Key} (same : encode xs = encode ys) (q : Key) : q ∈ xs ↔ q ∈ ys := by
  have no : q ∉ xs ↔ q ∉ ys :=
    (singleton_probe xs q).symm.trans ((exact_ xs q).symm.trans (same ▸ (exact_ ys q).trans (singleton_probe ys q)))
  exact Decidable.not_iff_not.mp no

def exceptions {n : Nat} (bits : Fin n → Bool) : List Key :=
  ((List.finRange n).filter bits).map fun i => ⟨i.val + 1, 1⟩

private theorem member_exception {n : Nat} (bits : Fin n → Bool) (i : Fin n) :
    (Key.mk (i.val + 1) 1) ∈ exceptions bits ↔ bits i = true := by
  simp [exceptions,List.mem_map]
  constructor
  · rintro ⟨j,yes,eq⟩
    exact (Fin.ext eq : j = i) ▸ yes
  · exact fun yes => ⟨i,yes,rfl⟩

theorem independent_bits {M : Type} (encode : List Key → M) (release : M → Key → Prop)
    (correct : ∀ ks q, release (encode ks) q ↔
      obstruction (fun _ => some 0) (twoSites ks [q]) [⟨0,[0,1]⟩] = none)
    {n : Nat} {x y : Fin n → Bool} (same : encode (exceptions x) = encode (exceptions y)) : x = y := by
  funext i
  have h := distinguish_reports encode release correct same ⟨i.val+1,1⟩
  have eq := (member_exception x i).symm.trans (h.trans (member_exception y i))
  cases hx : x i <;> cases hy : y i <;> simp_all

end Koto.LoanAuthority
