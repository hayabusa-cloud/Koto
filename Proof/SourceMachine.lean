import Proof.SourceExecution

/-! Source configurations carry annotated bodies and source contexts.
    Polling, saving and resuming work on these objects before lowering. -/
namespace Koto.SourceEntry
open Kernel
open Installed (Host Slots observe)
open Sequence (Resource Action State)
variable {V W : Type} {I : Interface V} {D : Definitions V} {X : Port V}
  {g : Gate V W} {ambient : W → Prop} {slots : Slots} {loans : Lifetime.Loans}
  {initial : List Resource}

inductive Control (V : Type) where
  | active (p : Body V)
  | saved (o : Op) (v : V) (ks : List (Wrapper V))

def Control.lower : Control V → Focus V
  | .active p => .active p.lower
  | .saved o v ks => .parked o v (ks.map Wrapper.lower)

structure Config (V W : Type) where
  control : Control V
  time : Clock W
  host : Host

def Config.lower (m : Config V W) : Node V W := ⟨m.control.lower,m.time,m.host⟩

def Position (I : Interface V) (X : Port V) (s : State) : Control V → Prop
  | .active p => AtPort I [] s p X
  | .saved o v ks => I.input o v ∧ X.effects o s ∧ Open I ks (I.answer o) s X

def Ready (I : Interface V) (ambient : W → Prop) (slots : Slots) (loans : Lifetime.Loans)
    (initial : List Resource) (X : Port V) (m : Config V W) :=
  ambient m.time.world ∧ ∃ s, Physical slots loans initial s m.host ∧ Position I X s m.control

theorem Ready.safe (ok : Ready I ambient slots loans initial X m) :
    Safe I ambient slots loans initial X m.lower := by
  obtain ⟨w,s,physical,typed⟩ := ok
  refine ⟨w,s,physical,?_⟩
  change At I X s m.control.lower
  generalize m.control = ctl at typed ⊢
  cases ctl with
  | active => exact AtPort.lower (by assumption)
  | saved =>
    obtain ⟨arg,row,hole⟩ := typed
    refine ⟨arg,row,fun Γ x a => ?_⟩
    simpa only [surround_lower,Body.lower] using (hole Γ x a).lower

def poll (I : Interface V) (D : Definitions V) (p : Body V) (a : Action)
    (ks : List (Wrapper V)) (r : Branch.Reply) :=
  if r.observation.control = .ok then
    surround ks (.pure (.lit (D.reply a r.value)) (I.reply a))
  else p

inductive Change (I : Interface V) (D : Definitions V) (g : Gate V W)
    (loans : Lifetime.Loans) : Config V W → Label V W → Config V W → Prop where
  | contract : Contract I D p q → Change I D g loans ⟨.active p,t,h⟩ .silent ⟨.active q,t,h⟩
  | save : Seen I D p (.question o v) ks →
      Change I D g loans ⟨.active p,t,h⟩ .save ⟨.saved o v ks,t,h⟩
  | answer : g.extendsTo w u = true → g.permits u o a v = true →
      Change I D g loans ⟨.saved o a ks,⟨w,n,k+1⟩,h⟩ (.resume n u v)
        ⟨.active (surround ks (.pure (.lit v) (I.answer o))),⟨u,n+1,k⟩,h⟩
  | host : observe loans h (.host e) = some j →
      Change I D g loans ⟨f,t,h⟩ (.io (.host e)) ⟨f,t,j⟩
  | poll : Seen I D p (.io a) ks → observe loans h (.poll a r) = some j →
      Change I D g loans ⟨.active p,t,h⟩ (.io (.poll a r))
        ⟨.active (SourceEntry.poll I D p a ks r),t,j⟩

theorem Change.preserves (wf : WellFormed I D) (gate : g.Valid I ambient)
    (ok : Ready I ambient slots loans initial X m) (step : Change I D g loans m l n) :
    Ready I ambient slots loans initial X n := by
  obtain ⟨world,s,phys,typed⟩ := ok
  cases step with
  | contract r =>
    obtain ⟨_,d,inc⟩ := typed
    exact ⟨world,s,phys,(r.preserves wf d).widen inc⟩
  | save seen =>
    obtain ⟨_,d,inc⟩ := typed
    obtain ⟨_,allowed,hole⟩ := seen.cut wf d
    cases allowed with
    | question arg row =>
      exact ⟨world,s,phys,arg,inc _ _ row,fun Γ x a => (hole Γ x a).widen inc⟩
  | answer ext pass =>
    obtain ⟨arg,_,hole⟩ := typed
    have now := gate.extend _ _ world ext
    exact ⟨now,s,phys,hole [] _ (.lit (gate.answer _ _ _ _ now arg pass))⟩
  | host obs => exact ⟨world,s,phys.host obs,typed⟩
  | poll seen obs =>
    rename_i r _ _
    rcases r with ⟨⟨progress,ctrl⟩,b⟩
    by_cases eq : ctrl = .ok
    · subst ctrl
      obtain ⟨_,d,inc⟩ := typed
      obtain ⟨t,allowed,hole⟩ := seen.cut wf d
      cases allowed with
      | io valid =>
        exact ⟨world,t,phys.commit valid obs,(hole [] _ (.lit (wf.reply _ b))).widen inc⟩
    · simp [observe,eq] at obs
      subst_vars
      exact ⟨world,s,phys,by simpa [Position,SourceEntry.poll,eq] using typed⟩

theorem poll_lower (I : Interface V) (D : Definitions V) (p : Body V) (a : Action)
    (ks : List (Wrapper V)) (r : Branch.Reply) :
    (poll I D p a ks r).lower = deliver D.lower p.lower a (ks.map Wrapper.lower) r := by
  simp only [poll,deliver,apply_ite Body.lower,surround_lower,Body.lower]
  rfl

theorem Change.lower (step : Change I D g loans m l n) :
    Move D.lower g loans m.lower l n.lower := by
  cases step with
  | contract r => exact .reduce r.lower
  | save r => exact .save r.lower
  | answer ext pass =>
    simp only [Config.lower,Control.lower,surround_lower,Body.lower]
    exact .resume ext pass
  | host obs => exact .host obs
  | poll seen obs =>
    simp only [Config.lower,Control.lower,poll_lower]
    exact .poll seen.lower obs

theorem reflect_move (ok : Ready I ambient slots loans initial X m)
    (step : Move D.lower g loans m.lower l y) :
    ∃ n, Change I D g loans m l n ∧ n.lower = y := by
  obtain ⟨_,s,_,typed⟩ := ok
  rcases m with ⟨ctl,t,h⟩
  cases ctl with
  | saved o v ks =>
    cases step with
    | host obs => exact ⟨_,.host obs,rfl⟩
    | resume ext pass =>
      refine ⟨_,.answer ext pass,?_⟩
      simp only [Config.lower,Control.lower,surround_lower,Body.lower]
  | active p =>
    obtain ⟨_,d,_⟩ := typed
    cases step with
    | host obs => exact ⟨_,.host obs,rfl⟩
    | reduce r =>
      obtain ⟨_,src,rfl⟩ := (reflects (D := D) d).mp r
      exact ⟨_,.contract src,rfl⟩
    | save r =>
      cases (inspect_iff (D := D) d).mp r.inspect with
      | save seen => exact ⟨_,.save seen,rfl⟩
    | poll r obs =>
      cases (inspect_iff (D := D) d).mp (r.inspect (P := D.lower)) with
      | io seen =>
        refine ⟨_,.poll seen obs,?_⟩
        simp only [Config.lower,Control.lower,poll_lower]

inductive History (I : Interface V) (D : Definitions V) (g : Gate V W)
    (loans : Lifetime.Loans) : Config V W → List (Label V W) → Config V W → Prop where
  | nil : History I D g loans m [] m
  | cons : Change I D g loans m l n → History I D g loans n ls y →
      History I D g loans m (l :: ls) y

theorem History.lower (h : History I D g loans m ls n) :
    Run D.lower g loans m.lower ls n.lower := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons r.lower ih

theorem History.preserves (wf : WellFormed I D) (gate : g.Valid I ambient)
    (ok : Ready I ambient slots loans initial X m) (run : History I D g loans m ls n) :
    Ready I ambient slots loans initial X n := by
  induction run with
  | nil => exact ok
  | cons r _ ih => exact ih (r.preserves wf gate ok)

/-- Every prefix, including one ending with a saved hole or a refused
    poll, uses the same port. An unavailable history has no witness. -/
theorem machine_iff (wf : WellFormed I D) (gate : g.Valid I ambient)
    (ok : Ready I ambient slots loans initial X m) :
    execute D.lower g loans m.lower ls = some y ↔ ∃ n, History I D g loans m ls n ∧ n.lower = y := by
  rw [execute_iff wf.checked gate ok.safe]
  constructor
  · intro run
    induction ls generalizing m with
    | nil => cases run; exact ⟨_,.nil,rfl⟩
    | cons l ls ih =>
      cases run with
      | cons step rest =>
        obtain ⟨n,src,rfl⟩ := reflect_move ok step
        obtain ⟨_,run,last⟩ := ih (src.preserves wf gate ok) rest
        exact ⟨_,.cons src run,last⟩
  · rintro ⟨_,run,rfl⟩; exact run.lower

theorem History.no_reuse (first : Change I D g loans m (.resume token w v) n)
    (later : History I D g loans n ls t) :
    ¬ Change I D g loans t (.resume token u x) z :=
  fun r => Run.no_reuse first.lower later.lower r.lower

end Koto.SourceEntry
