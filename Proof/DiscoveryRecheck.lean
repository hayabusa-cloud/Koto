import Proof.DiscoveryInterval

/-! A label belongs to its original table. A new publisher can use
    it if the old reports it still considers possible agree on the
    new question. No agreement between the two layouts is assumed. -/
namespace Koto.Discovery.Recheck
open Batch Rollout Notice Broadcast Replies

/-- The original sender and the new owner's information about one
    report. The owner need only supply the projection of visible on row. -/
structure Query where
  domain : List Event
  groups : List Group
  labels : List Nat
  message : Nat
  row : List Event
  visible : List Event

inductive Answer where
  | impossible
  | ready
  | stale
  | ask
  deriving DecidableEq, Repr

/-- An exact decision about the owner's information, including the case
    of an inconsistent label. The two witnesses at ask can be different. -/
def Meaning (report ready : List Event → Prop) : Answer → Prop
  | .impossible => ¬ ∃ a, report a
  | .ready => (∃ a, report a) ∧ ∀ a, report a → ready a
  | .stale => (∃ a, report a) ∧ ¬ ∃ a, report a ∧ ready a
  | .ask => (∃ a, report a ∧ ready a) ∧ ∃ a, report a ∧ ¬ ready a

namespace Query
variable {q : Query} {rs : List Route} {own a cut : List Event} {u : Event}

def Checked (q : Query) (rs : List Route) (own : List Event) :=
  q.domain = watch rs own ∧ Layout rs own q.groups

def Report (q : Query) (a : List Event) :=
  Includes q.domain a ∧ Seen q.row a q.visible ∧ send q.groups q.labels a = q.message

def upper (q : Query) :=
  q.domain.filter fun e => decide (e ∉ q.row ∨ e ∈ q.visible)

/-- Each bit of missing has a witness. Different bits can have
    different witnesses. Never assume one report lacks them all. -/
def missing (q : Query) :=
  q.row.filter fun e => decide (e ∈ q.visible) &&
    possible q.domain q.groups q.labels [] (q.upper.filter (· != e)) q.message

def pending (q : Query) (cut : List Event) :=
  q.row.filter fun e => decide (e ∈ q.visible ∧ e ∉ cut)

def existsReport (q : Query) :=
  possible q.domain q.groups q.labels [] q.upper q.message

def may (q : Query) (cut : List Event) :=
  possible q.domain q.groups q.labels (q.pending cut) q.upper q.message

def classify (q : Query) (cut : List Event) :=
  if !q.existsReport then Answer.impossible
  else if !q.may cut then .stale
  else if q.missing.all (fun u => cut.contains u) then .ready
  else .ask

private theorem within {lo : List Event} :
    Within q.domain lo q.upper a ↔
      Includes q.domain a ∧ Seen q.row a q.visible ∧ Includes a lo := by
  simp only [Within,Includes,Seen,upper,List.mem_filter,decide_eq_true_eq]
  grind

private theorem keys {lo hi : List Event} (h : q.Checked rs own) :
    possible q.domain q.groups q.labels lo hi q.message = true ↔
      ∃ a, Within q.domain lo hi a ∧ send q.groups q.labels a = q.message := by
  rw [h.1]
  exact possible_iff h.2

theorem exists_iff (h : q.Checked rs own) :
    q.existsReport = true ↔ ∃ a, q.Report a := by
  simp only [existsReport,keys h,within,Report]
  simp [Includes,and_assoc]

theorem missing_iff (h : q.Checked rs own) :
    u ∈ q.missing ↔ u ∈ q.row ∧ u ∈ q.visible ∧ ∃ a, q.Report a ∧ u ∉ a := by
  simp only [missing,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,keys h]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun a => ?_
  have sub : Includes (q.upper.filter (· != u)) a ↔ Includes q.upper a ∧ u ∉ a := by
    simp only [Includes,List.mem_filter,bne_iff_ne]
    grind
  rw [Within,sub]
  have holds := within (q := q) (lo := []) (a := a)
  simp [Within,Includes] at holds
  simp only [Report,Includes]
  grind

theorem outside (h : q.Checked rs own) (here : u ∈ q.row) (seen : u ∈ q.visible)
    (absent : u ∉ q.domain) :
    u ∈ q.missing ↔ q.existsReport = true := by
  rw [missing_iff h,exists_iff h]
  exact ⟨fun ⟨_,_,a,ha,_⟩ => ⟨a,ha⟩,fun ⟨a,ha⟩ =>
    ⟨here,seen,a,ha,fun mem => absent (ha.1 u mem)⟩⟩

theorem in_group {g : Group} (h : q.Checked rs own) (member : g ∈ q.groups)
    (source : u ∈ g.sources) (here : u ∈ q.row) (seen : u ∈ q.visible) :
    u ∈ q.missing ↔ ∃ i, i < width q.groups ∧ label q.labels i = q.message ∧
      fits q.groups [] q.upper i = true ∧ g.digit i < g.count q.upper := by
  have allowed : u ∈ q.upper := List.mem_filter.mpr
    ⟨h.1.symm ▸ h.2.inside g member u source, decide_eq_true (Or.inr seen)⟩
  simp [missing,here,seen,omit_iff h.2 member source allowed]

theorem may_iff (h : q.Checked rs own) (visible : Seen q.row cut q.visible) :
    q.may cut = true ↔ ∃ a, q.Report a ∧ Agree q.row (cut ++ a) q.visible := by
  rw [may,keys h]
  refine exists_congr fun a => ?_
  rw [within]
  simp only [Report,pending,Includes,List.mem_filter,decide_eq_true_eq,Agree,
    List.mem_append,Seen] at *
  grind

/-- The least unconditional refresh. This remains exact if the new
    plan mentions a departure outside the old sender's domain. -/
theorem least (h : q.Checked rs own) (visible : Seen q.row cut q.visible) :
    Includes cut q.missing ↔ ∀ a, q.Report a → Agree q.row (cut ++ a) q.visible := by
  constructor
  · intro all a actual e here
    refine ⟨fun he => (List.mem_append.mp he).elim (visible e here) (actual.2.1 e here),fun seen => ?_⟩
    by_cases known : e ∈ a
    · exact List.mem_append_right _ known
    exact List.mem_append_left _ (all _ ((missing_iff h).mpr ⟨here,seen,a,actual,known⟩))
  intro all e he
  obtain ⟨here,seen,a,report,no⟩ := (missing_iff h).mp he
  exact (List.mem_append.mp ((all _ report _ here).mpr seen)).resolve_right no

theorem classify_spec (h : q.Checked rs own) (visible : Seen q.row cut q.visible) :
    Meaning q.Report (fun a => Agree q.row (cut ++ a) q.visible) (q.classify cut) := by
  have live := exists_iff h
  have positive := may_iff h visible
  have every := least h visible
  have all : (q.missing.all fun u => cut.contains u) = true ↔ Includes cut q.missing := by
    simp [Includes]
  unfold classify
  split
  · rename_i bad
    exact fun ex => by simp [live.mpr ex] at bad
  rename_i someKey
  have actual := live.mp (by simpa using someKey)
  split
  · rename_i no
    exact ⟨actual,fun ex => by simp [positive.mpr ex] at no⟩
  rename_i ok
  split
  · rename_i yes
    exact ⟨actual,every.mp (all.mp yes)⟩
  rename_i no
  refine ⟨positive.mp (by simpa using ok),?_⟩
  apply Classical.byContradiction
  intro none
  exact no (all.mpr (every.mpr fun a ha => Classical.byContradiction fun bad => none ⟨a,ha,bad⟩))

/-- One predicate on the original report suffices when the decision
    is ambiguous. Its answer costs one bit. The question and the
    handoff binding must be available separately. -/
def confirm (q : Query) (cut a : List Event) :=
  q.missing.all fun u => cut.contains u || a.contains u

theorem confirm_iff (h : q.Checked rs own) (visible : Seen q.row cut q.visible)
    (actual : q.Report a) :
    q.confirm cut a = true ↔ Agree q.row (cut ++ a) q.visible := by
  simp only [confirm,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem]
  constructor
  · intro all e here
    refine ⟨fun he => (List.mem_append.mp he).elim (visible _ here) (actual.2.1 e here),fun seen => ?_⟩
    by_cases known : e ∈ a
    · exact List.mem_append_right _ known
    exact List.mem_append.mpr (all _ ((missing_iff h).mpr ⟨here,seen,a,actual,known⟩))
  intro same e he
  obtain ⟨here,seen,_⟩ := (missing_iff h).mp he
  exact List.mem_append.mp ((same _ here).mpr seen)

theorem necessary {α : Type} {reply : List Event → α} {accept : α → Prop}
    (h : q.Checked rs own) (visible : Seen q.row cut q.visible)
    (ask : q.classify cut = .ask)
    (works : ∀ a, q.Report a → (accept (reply a) ↔ Agree q.row (cut ++ a) q.visible)) :
    ∃ a c, q.Report a ∧ q.Report c ∧ reply a ≠ reply c := by
  have result := classify_spec h visible
  rw [ask] at result
  obtain ⟨⟨a,ha,yes⟩,c,hc,no⟩ := result
  refine ⟨a,c,ha,hc,fun same => no ((works _ hc).mp ?_)⟩
  rw [← same]
  exact (works _ ha).mpr yes

/-- The new plan family supplies the row. Only the original table
    interprets the message, even if a new table uses the same number. -/
theorem future {b : Batch} {gs : List Gate} {es log target : List Event}
    (h : q.Checked rs own) (wf : WellFormed b es gs)
    (row : q.row = Receipt.table gs es log target) (visible : Seen q.row cut q.visible) :
    Meaning q.Report (fun a => Same gs es log target (cut ++ a) q.visible) (q.classify cut) := by
  have same : (fun a => Same gs es log target (cut ++ a) q.visible) =
      (fun a => Agree q.row (cut ++ a) q.visible) := by
    funext a
    rw [row,propext (same_iff wf)]
  rw [same]
  exact classify_spec h visible

/-- A positive answer remains sufficient as the bound replica grows
    with genuine events. The caller still serializes the switch. -/
theorem install {b : Batch} {gs : List Gate} {es log target next : List Event}
    (h : q.Checked rs own) (wf : WellFormed b es gs)
    (row : q.row = Receipt.table gs es log target) (visible : Seen q.row cut q.visible)
    (actual : q.Report a) (prior : Seen q.row a next) (honest : Seen q.row next q.visible)
    (yes : q.classify cut = .ready ∨ q.confirm cut a = true) :
    Same gs es log target (cut ++ next) q.visible := by
  have agrees : Agree q.row (cut ++ a) q.visible := by
    rcases yes with ready|confirmed
    · have result := classify_spec h visible
      rw [ready] at result
      exact result.2 _ actual
    exact (confirm_iff h visible actual).mp confirmed
  rw [same_iff wf,← show q.row = watch (routes gs es log) target from row]
  intro e he
  rw [List.mem_append]
  exact ⟨fun hx => hx.elim (visible _ he) (honest _ he),fun hv =>
    (List.mem_append.mp ((agrees _ he).mpr hv)).imp_right (prior _ he)⟩

end Query
end Koto.Discovery.Recheck
