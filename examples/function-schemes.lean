import Proof.Audit

/-! A constraint scheme for the annotated pure language. The compiler
    traverses the syntax once and allocates slots for missing types and
    local evidence. A solution determines its own result type. -/
namespace Koto.SourceType.Schemes
open RecursiveFunctions.Usage (Mode modes in_modes)
open RecursiveFunctions.Usage.Mode

/-- A finite path of conversions. The checker recomputes the binder
    obligations and checks both endpoints of every path. -/
inductive Route where
  | same
  | back (p : Route)
  | via (t : Ty) (p q : Route)
  | expand
  | one (p : Route)
  | two (p q : Route)
  | quant (l r : Mode → Route)
  | mu (p : Mode → Route)

variable {rows : Rows} {Ξ : Context} {a b : Ty} {δ : Facts}

def all (p : Mode → Bool) := modes.all p

theorem all_iff (p : Mode → Bool) : all p = true ↔ ∀ u, p u = true := by
  simp [all,List.all_eq_true,in_modes]

def Route.check (rows : Rows) : Route → Context → Ty → Ty → Bool
  | .same, _, a, b => decide (a = b)
  | .back p, Ξ, a, b => p.check rows Ξ b a
  | .via t p q, Ξ, a, b => p.check rows Ξ a t && q.check rows Ξ t b
  | .expand, Ξ, .mu a, b =>
      (usage (classify rows (.mu a) Ξ)).isSome && decide (a.inst (.mu a) = b)
  | .one p, Ξ, .one op a, .one op' b => decide (op = op') && p.check rows Ξ a b
  | .two p q, Ξ, .two op a b, .two op' c d =>
      decide (op = op') && p.check rows Ξ a c && q.check rows Ξ b d
  | .quant p q, Ξ, .quant a b, .quant c d =>
      all fun u => (p u).check rows (push u Ξ) a c && (q u).check rows (push u Ξ) b d
  | .mu p, Ξ, .mu a, .mu b =>
      decide (a.guarded = b.guarded) && all fun u => (p u).check rows (push u Ξ) a b
  | _, _, _, _ => false

theorem Route.sound (p : Route) (ok : p.check rows Ξ a b = true) : Convert rows Ξ a b := by
  induction p generalizing Ξ a b with
  | same => cases of_decide_eq_true ok; exact .refl
  | back _ ih => exact .symm (ih ok)
  | via _ _ _ l r =>
    rw [check,Bool.and_eq_true] at ok
    exact .trans (l ok.1) (r ok.2)
  | expand =>
    cases a <;> simp only [check,Bool.false_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      Option.isSome_iff_exists,usage_iff,formed] at ok
    obtain ⟨⟨_,h⟩,rfl⟩ := ok
    exact .expand h
  | one _ ih =>
    cases a <;> cases b <;> simp [check] at ok
    obtain ⟨rfl,p⟩ := ok
    exact .one (ih p)
  | two _ _ l r =>
    cases a <;> cases b <;> simp [check] at ok
    obtain ⟨⟨rfl,p⟩,q⟩ := ok
    exact .two (l p) (r q)
  | quant _ _ l r =>
    cases a <;> cases b <;> simp [check,all_iff] at ok
    exact .quant (fun u => l u (ok u).1) fun u => r u (ok u).2
  | mu _ ih =>
    cases a <;> cases b <;> simp [check,all_iff] at ok
    exact .mu ok.1 fun u => ih u (ok.2 u)

theorem Route.complete (eq : Convert rows Ξ a b) : ∃ p : Route, p.check rows Ξ a b = true := by
  induction eq with
  | refl => exact ⟨.same,by simp [check]⟩
  | symm _ ih => exact ⟨.back ih.choose,ih.choose_spec⟩
  | trans _ _ l r =>
    obtain ⟨p,h⟩ := l
    obtain ⟨q,k⟩ := r
    exact ⟨.via _ p q,by rw [check,h,k]; rfl⟩
  | expand h =>
    exact ⟨.expand,by simp [check,(formed ..).mpr h,usage]⟩
  | one _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.one p,by simp [check,h]⟩
  | two _ _ l r =>
    obtain ⟨p,h⟩ := l
    obtain ⟨q,k⟩ := r
    exact ⟨.two p q,by simp [check,h,k]⟩
  | quant _ _ l r =>
    refine ⟨.quant (fun u => (l u).choose) (fun u => (r u).choose),?_⟩
    rw [check,all_iff]
    exact fun u => (Bool.and_eq_true ..).mpr ⟨(l u).choose_spec,(r u).choose_spec⟩
  | mu same _ ih =>
    refine ⟨.mu (fun u => (ih u).choose),?_⟩
    simp only [check,same,decide_true,Bool.true_and,all_iff]
    exact fun u => (ih u).choose_spec

structure Evidence where
  subject : Ty
  family : Ty
  left : Route
  right : Route

def Evidence.test (h : Evidence) (rows : Rows) (Ξ : Context) (δ : Facts) (a f : Ty) :=
  decide ((h.subject,h.family) ∈ δ ∨ h.family = .base .unbounded) &&
  h.left.check rows Ξ h.subject a && h.right.check rows Ξ h.family f

theorem Evidence.exact :
    (∃ h : Evidence, h.test rows Ξ δ a f = true) ↔ Meets rows Ξ δ a f := by
  constructor
  · rintro ⟨⟨x,y,p,q⟩,ok⟩
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine .via ?_ (p.sound ok.1.2) (q.sound ok.2)
    rcases ok.1.1 with mem | rfl
    · exact .given mem
    · exact .any
  · intro h
    induction h with
    | @given a f mem => exact ⟨⟨a,f,.same,.same⟩,by simp [test,Route.check,mem]⟩
    | @any a => exact ⟨⟨a,.base .unbounded,.same,.same⟩,by simp [test,Route.check]⟩
    | @via a f b g _ l r ih =>
      obtain ⟨⟨x,y,p,q⟩,ok⟩ := ih
      obtain ⟨s,l⟩ := Route.complete l
      obtain ⟨t,r⟩ := Route.complete r
      exact ⟨⟨x,y,.via a p s,.via f q t⟩,by simpa [test,Route.check,l,r] using ok⟩

structure Input where
  rows : Rows
  scope : Context
  facts : Facts
  vars : List Ty

/-- Each instruction has a finite product of type and evidence
    slots. Conversion is optional at every output, including the root. -/
structure Plan where
  Holes : Type
  build : Input → Holes → Option Ty

namespace Plan

def Solution (p : Plan) := p.Holes × Option (Ty × Route)

def run (p : Plan) (i : Input) (s : p.Solution) : Option Ty := do
  let a ← p.build i s.1
  match s.2 with
  | none => some a
  | some (b,r) => if r.check i.rows i.scope a b then some b else none

def Gives (p : Plan) (i : Input) (t : Ty) := ∃ s, p.run i s = some t

theorem gives {p : Plan} {i : Input} : p.Gives i b ↔
    ∃ h a, p.build i h = some a ∧ Convert i.rows i.scope a b := by
  constructor
  · rintro ⟨⟨h,_ | ⟨c,r⟩⟩,ok⟩
    · exact ⟨h,b,by simpa [run] using ok,.refl⟩
    · obtain ⟨a,v,q⟩ := Option.bind_eq_some_iff.mp ok
      change (if r.check i.rows i.scope a c then some c else none) = some b at q
      split at q
      · cases Option.some.inj q
        exact ⟨h,a,v,r.sound (by assumption)⟩
      · contradiction
  · rintro ⟨h,a,ok,via⟩
    obtain ⟨r,c⟩ := Route.complete via
    exact ⟨⟨h,some (b,r)⟩,by simp [run,ok,c]⟩

theorem direct {p : Plan} {i : Input} (h : p.Holes) (ok : p.build i h = some a) :
    p.Gives i a := gives.mpr ⟨_,_,ok,.refl⟩

theorem Gives.conv {p : Plan} {i : Input} (h : p.Gives i a)
    (eq : Convert i.rows i.scope a b) : p.Gives i b := by
  obtain ⟨x,y,v,p⟩ := gives.mp h
  exact gives.mpr ⟨x,y,v,p.trans eq⟩

end Plan

def Input.kind (i : Input) (t : Ty) := usage (classify i.rows t i.scope)

def Input.enter (i : Input) (u : Mode) (f : Ty) : Input :=
  ⟨i.rows,push u i.scope,i.facts.enter f,raise i.vars⟩

def Input.arg (i : Input) (a : Ty) := {i with vars := a::i.vars}

def Input.admits (i : Input) (f b : Ty) (u : Mode) :=
  decide (classify i.rows f (push u i.scope) = some .family) &&
    ((i.enter u f).kind b).isSome

def allowed (u : Mode) (e : Expr) :=
  decide (u = unrestricted ∨ RecursiveFunctions.Usage.demand e.raw
    (RecursiveFunctions.Usage.mark 0) = .once)

def value : Expr → Bool
  | .tabs _ e => value e
  | .app .. | .inst .. => false
  | _ => true

theorem value_iff : value e = true ↔ Val e := by
  induction e with
  | tabs _ _ ih =>
    rw [value,ih]
    exact ⟨fun h => .tabs h,fun h => by cases h; assumption⟩
  | _ => constructor <;> intro h <;> first | contradiction | rfl | constructor | cases h

theorem allowed_iff : allowed u e = true ↔ Parameter u e := by
  cases u <;> simp [allowed,Parameter]

theorem kind_iff : Input.kind i a = some u ↔ Forms i.rows i.scope a (.value u) := by
  rw [Input.kind,usage_iff,formed]

theorem admits_iff : Input.admits i f b u = true ↔ Admits i.rows i.scope f b u := by
  simp only [Input.admits,Bool.and_eq_true,decide_eq_true_eq,formed,
    Option.isSome_iff_exists,kind_iff,Input.enter,Admits]

def accept (p : Bool) (t : Ty) := if p then some t else none

theorem accept_iff : accept b' a = some b ↔ b' = true ∧ a = b := by
  cases b' <;> simp [accept]

def lambda (a : Ty) (body : Expr) (p : Plan) : Plan :=
  ⟨p.Solution,fun i s => do
    let u ← i.kind a
    let b ← p.run (i.arg a) s
    accept (allowed u body) (.arrow a b)⟩

def recursive (a : Ty) (body : Expr) (p : Plan) : Plan :=
  ⟨Ty × p.Solution,fun i (b,s) => do
    let u ← i.kind a
    let t ← p.run ((i.arg (.arrow a b)).arg a) s
    accept (allowed u body && decide (t = b)) (.arrow a b)⟩

def application (l r : Plan) : Plan :=
  ⟨l.Solution × r.Solution,fun i (s,t) => do
    let .two .arrow a b ← l.run i s | none
    let x ← r.run i t
    accept (decide (x = a)) b⟩

def abstraction (f : Ty) (body : Expr) (p : Plan) : Plan :=
  ⟨Ty × (Mode → p.Solution),fun i (b,s) =>
    accept (value body && (i.kind (.quant f b)).isSome &&
      all fun u => !i.admits f b u || decide (p.run (i.enter u f) (s u) = some b)) (.quant f b)⟩

def instanceOf (p : Plan) (a : Ty) : Plan :=
  ⟨p.Solution × Evidence,fun i (s,h) => do
    let .quant f b ← p.run i s | none
    let u ← i.kind a
    accept (i.admits f b u && h.test i.rows i.scope i.facts a (f.inst a)) (b.inst a)⟩

def synthesize : Expr → Plan
  | .var n => ⟨Unit,fun i _ => do
      let t ← i.vars[n]?
      accept (i.kind t).isSome t⟩
  | .unit => ⟨Unit,fun _ _ => some (.base .unit)⟩
  | .lam a e => lambda a e (synthesize e)
  | .recFun a e => recursive a e (synthesize e)
  | .app f x => application (synthesize f) (synthesize x)
  | .tabs f e => abstraction f e (synthesize e)
  | .inst e a => instanceOf (synthesize e) a

theorem all_admitted {p : Plan} {i : Input} {s : Mode → p.Solution} :
    (all fun u => !i.admits f b u || decide (p.run (i.enter u f) (s u) = some b)) = true ↔
      ∀ u, Admits i.rows i.scope f b u → p.run (i.enter u f) (s u) = some b := by
  simp only [all_iff]
  apply forall_congr'
  intro u
  rw [← admits_iff]
  cases i.admits f b u <;> simp

theorem raw_sound {e : Expr} {i : Input} (ok : (synthesize e).Gives i t) :
    Has i.rows i.scope i.facts i.vars e t := by
  induction e generalizing t i with
  | var n =>
    rw [synthesize,Plan.gives] at ok
    obtain ⟨_,a,raw,via⟩ := ok
    obtain ⟨_,hit,h⟩ := Option.bind_eq_some_iff.mp raw
    obtain ⟨ok,rfl⟩ := accept_iff.mp h
    obtain ⟨_,arg⟩ := Option.isSome_iff_exists.mp ok
    exact .conv (.var hit (kind_iff.mp arg)) via
  | unit =>
    rw [synthesize,Plan.gives] at ok
    obtain ⟨_,a,raw,via⟩ := ok
    cases Option.some.inj raw
    exact .conv .unit via
  | lam a e ih =>
    rw [synthesize,Plan.gives] at ok
    obtain ⟨s,t,raw,via⟩ := ok
    obtain ⟨u,arg,h⟩ := Option.bind_eq_some_iff.mp raw
    obtain ⟨_,body,ok⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p,rfl⟩ := accept_iff.mp ok
    exact .conv (.lam (kind_iff.mp arg) (allowed_iff.mp p) (ih (i := i.arg a) ⟨s,body⟩)) via
  | recFun a e ih =>
    rw [synthesize,Plan.gives] at ok
    obtain ⟨⟨b,s⟩,t,raw,via⟩ := ok
    obtain ⟨u,arg,h⟩ := Option.bind_eq_some_iff.mp raw
    obtain ⟨y,body,ok⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p,rfl⟩ := accept_iff.mp ok
    obtain ⟨allowed,eq⟩ := (Bool.and_eq_true ..).mp p
    cases of_decide_eq_true eq
    exact .conv (.recFun (kind_iff.mp arg) (allowed_iff.mp allowed) (ih (i := (i.arg (.arrow a b)).arg a) ⟨s,body⟩)) via
  | app f x l r =>
    rw [synthesize,Plan.gives] at ok
    obtain ⟨⟨s,t⟩,b,raw,via⟩ := ok
    obtain ⟨a,fn,next⟩ := Option.bind_eq_some_iff.mp raw
    cases a <;> try contradiction
    rename_i op a y
    cases op <;> try contradiction
    obtain ⟨_,p,h⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨eq,rfl⟩ := accept_iff.mp h
    cases of_decide_eq_true eq
    exact .conv (.app (l ⟨s,fn⟩) (r ⟨t,p⟩)) via
  | tabs f e ih =>
    rw [synthesize,Plan.gives] at ok
    obtain ⟨⟨b,s⟩,t,raw,via⟩ := ok
    simp only [abstraction,accept_iff,Bool.and_eq_true,Option.isSome_iff_exists,kind_iff,
      all_admitted,value_iff] at raw
    obtain ⟨⟨⟨val,_,ty⟩,each⟩,rfl⟩ := raw
    exact .conv (.tabs val ty fun u h => ih (i := i.enter u f) ⟨s u,each u h⟩) via
  | inst e a ih =>
    rw [synthesize,Plan.gives] at ok
    obtain ⟨⟨s,h⟩,t,raw,via⟩ := ok
    obtain ⟨q,fn,next⟩ := Option.bind_eq_some_iff.mp raw
    cases q <;> try contradiction
    obtain ⟨u,arg,test⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨ok,rfl⟩ := accept_iff.mp test
    obtain ⟨adm,grant⟩ := (Bool.and_eq_true ..).mp ok
    exact .conv (.inst (ih ⟨s,fn⟩) (kind_iff.mp arg) (admits_iff.mp adm)
      (Evidence.exact.mp ⟨h,grant⟩)) via

private theorem choices {p : Plan} {i : Input}
    (ok : Forms i.rows i.scope (.quant f b) (.value g))
    (h : ∀ u, Admits i.rows i.scope f b u → p.Gives (i.enter u f) b) :
    ∃ s : Mode → p.Solution,
      ∀ u, Admits i.rows i.scope f b u → p.run (i.enter u f) (s u) = some b := by
  rw [Forms] at ok
  obtain ⟨v,bound,form⟩ := ok.1
  obtain ⟨fallback,_⟩ := h v ⟨bound,_,form⟩
  have one (u) : ∃ x, Admits i.rows i.scope f b u → p.run (i.enter u f) x = some b := by
    by_cases adm : Admits i.rows i.scope f b u
    · obtain ⟨x,hx⟩ := h u adm
      exact ⟨x,fun _ => hx⟩
    · exact ⟨fallback,fun yes => (adm yes).elim⟩
  exact ⟨fun u => (one u).choose,fun u => (one u).choose_spec⟩

theorem raw_complete (d : Has rows Ξ δ Γ e t) :
    (synthesize e).Gives ⟨rows,Ξ,δ,Γ⟩ t := by
  induction d with
  | var look arg =>
    rw [synthesize]
    apply Plan.direct ()
    apply Option.bind_eq_some_iff.mpr
    exact ⟨_,look,accept_iff.mpr ⟨Option.isSome_iff_exists.mpr ⟨_,kind_iff.mpr arg⟩,rfl⟩⟩
  | unit => rw [synthesize]; exact Plan.direct () rfl
  | lam h par _ ih =>
    rw [synthesize]
    obtain ⟨s,run⟩ := ih
    apply Plan.direct s
    exact Option.bind_eq_some_iff.mpr ⟨_,kind_iff.mpr h,Option.bind_eq_some_iff.mpr
      ⟨_,run,accept_iff.mpr ⟨allowed_iff.mpr par,rfl⟩⟩⟩
  | recFun h par _ ih =>
    rw [synthesize]
    obtain ⟨s,run⟩ := ih
    apply Plan.direct (_,s)
    exact Option.bind_eq_some_iff.mpr ⟨_,kind_iff.mpr h,Option.bind_eq_some_iff.mpr
      ⟨_,run,accept_iff.mpr ⟨(Bool.and_eq_true ..).mpr
        ⟨allowed_iff.mpr par,decide_eq_true rfl⟩,rfl⟩⟩⟩
  | app _ _ l r =>
    rw [synthesize]
    obtain ⟨s,fn⟩ := l
    obtain ⟨t,arg⟩ := r
    apply Plan.direct (s,t)
    exact Option.bind_eq_some_iff.mpr ⟨_,fn,Option.bind_eq_some_iff.mpr
      ⟨_,arg,accept_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩⟩
  | @tabs e Ξ f b g Γ δ val ok _ ih =>
    rw [synthesize]
    obtain ⟨s,yes⟩ := choices (p := synthesize e) (i := ⟨rows,Ξ,δ,Γ⟩) ok ih
    apply Plan.direct (b,s)
    apply accept_iff.mpr
    exact ⟨(Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr
      ⟨value_iff.mpr val,Option.isSome_iff_exists.mpr ⟨_,kind_iff.mpr ok⟩⟩,
      all_admitted.mpr yes⟩,rfl⟩
  | inst _ arg adm sat ih =>
    rw [synthesize]
    obtain ⟨s,fn⟩ := ih
    obtain ⟨h,yes⟩ := Evidence.exact.mpr sat
    apply Plan.direct (s,h)
    exact Option.bind_eq_some_iff.mpr ⟨_,fn,Option.bind_eq_some_iff.mpr
      ⟨_,kind_iff.mpr arg,accept_iff.mpr ⟨(Bool.and_eq_true ..).mpr ⟨admits_iff.mpr adm,yes⟩,rfl⟩⟩⟩
  | conv _ via ih => exact ih.conv via


open RecursiveFunctions.Usage (demand mark)

def owner (i : Input) (j : Nat) := ((i.vars[j]?).bind i.kind).any (fun u => decide (u ≠ unrestricted))

def room (i : Input) (e : Expr) := (List.range i.vars.length).all fun j =>
  !owner i j || decide (demand e.raw (mark j) ≠ .shared)

theorem owner_iff : owner i j = true ↔ Owner i.rows i.scope i.vars j := by
  have any (x : Option Mode) : x.any (fun u => decide (u ≠ unrestricted)) = true ↔
      ∃ u, x = some u ∧ u ≠ unrestricted := by cases x <;> simp
  simp only [owner,any,Option.bind_eq_some_iff,kind_iff]
  constructor
  · rintro ⟨u,⟨a,look,h⟩,neq⟩
    exact ⟨a,u,look,h,neq⟩
  · rintro ⟨a,u,look,h,neq⟩
    exact ⟨u,⟨a,look,h⟩,neq⟩

theorem room_iff : room i e = true ↔ Room i.rows i.scope i.vars e := by
  have test (j : Nat) :
      (!owner i j || decide (demand e.raw (mark j) ≠ .shared)) = true ↔
      Owner i.rows i.scope i.vars j → demand e.raw (mark j) ≠ .shared := by
    rw [← owner_iff]
    cases owner i j <;> simp
  simp only [room,List.all_eq_true,List.mem_range,test]
  constructor
  · intro clear j h
    have lt : j < i.vars.length := by
      obtain ⟨_,_,hit,_⟩ := h
      exact (List.getElem?_eq_some_iff.mp hit).choose
    exact clear j lt h
  · exact fun h j _ => h j

/-- Synthesis fixes all slot positions. The consumer supplies only
    the chosen instance and its evidence. -/
def instantiate (e : Expr) (i : Input) (s : (synthesize e).Solution) :=
  if room i e then (synthesize e).run i s else none

theorem principal :
    (∃ s, instantiate e i s = some t) ↔ Checked i.rows i.scope i.facts i.vars e t := by
  constructor
  · rintro ⟨s,h⟩
    rw [instantiate] at h
    split at h
    · exact ⟨raw_sound ⟨s,h⟩,room_iff.mp (by assumption)⟩
    · contradiction
  · rintro ⟨d,clear⟩
    obtain ⟨s,h⟩ := raw_complete d
    exact ⟨s,by rw [instantiate,room_iff.mpr clear]; exact h⟩

open Calls (fd unit closed schema pass identity bounded poly)

/-- The erased code is identical with and without a bound. The
    instance that omits a required grant cannot be repaired by choosing
    a different intermediate conversion. -/
def exampleInput : Input := ⟨Calls.rows,closed,[],handles schema⟩

def passInstance : (synthesize pass).Solution :=
  let variableProof := ((),none)
  let body := (variableProof,none)
  let universal := ((identity,fun _ : Mode => body),none)
  let ev : Evidence := ⟨fd,.base .unbounded,.same,.same⟩
  let fn := ((universal,ev),none)
  ((fn,variableProof),none)

theorem executable :
    instantiate pass exampleInput passInstance = some fd ∧
    predict schema pass = some 2 ∧
    ¬ ∃ s t, instantiate (.inst (poly bounded) fd) ⟨Calls.rows,closed,[],[]⟩ s = some t := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨s,t,ok⟩
  exact Calls.rejected.2 ⟨t,(principal.mp ⟨s,ok⟩).derivation⟩

theorem capture :
    ¬ ∃ s t, instantiate (.lam unit (.var 3)) exampleInput s = some t := by
  rintro ⟨s,t,ok⟩
  exact Calls.capture_rejected.2 ⟨t,principal.mp ⟨s,ok⟩⟩

theorem admission {q : Consumer C A V} {i : Input} {s : LexicalOwnership.Schema}
    (ok : instantiate e i sol = some (handle k)) (shape : i.vars = handles s)
    (inspect : SourceEntry.Reads q.inspect)
    (body : SourceEntry.Derive I ((fun v => ∃ obs, q.encode obs = v)::Γ) ⟨[],session⟩
      (SourceEntry.surround q.frames q.body) Z)
    (exit : Z.finish.owned = []) :
    Transfer i.rows i.scope i.facts I Γ s session k e q Z :=
  ⟨shape ▸ (principal.mp ⟨_,ok⟩),inspect,body,exit⟩

theorem execution {i : Input} {s : LexicalOwnership.Schema}
    (ok : instantiate e i sol = some (handle k)) (shape : i.vars = handles s)
    (run : RecursiveFunctions.TargetRun n (RecursiveFunctions.erase e.raw) y) :
    (∃ z, RecursiveFunctions.Step y z) ∨
    ∃ j x, PathOf n e (.var j) ∧ y = .var j ∧ s[j]? = some (x,k) ∧ predict s e = some j := by
  have d : Checked i.rows i.scope i.facts (handles s) e (handle k) :=
    shape ▸ (principal.mp ⟨_,ok⟩)
  obtain ⟨_,_,h,stop⟩ := d.reflect (handles_opaque _) run
  rcases stop with val | ⟨_,_,_,step⟩
  · apply Or.inr
    apply (erased_origin d).mp
    refine ⟨run,?_⟩
    rw [← h]; exact RecursiveFunctions.erase_value val
  · exact Or.inl ⟨_,step⟩

#koto_audit all_iff
#koto_audit Route.sound
#koto_audit Route.complete
#koto_audit Evidence.exact
#koto_audit Plan.gives
#koto_audit Plan.direct
#koto_audit Plan.Gives.conv
#koto_audit value_iff
#koto_audit allowed_iff
#koto_audit kind_iff
#koto_audit admits_iff
#koto_audit accept_iff
#koto_audit all_admitted
#koto_audit raw_sound
#koto_audit raw_complete
#koto_audit owner_iff
#koto_audit room_iff
#koto_audit principal
#koto_audit executable
#koto_audit capture
#koto_audit admission
#koto_audit execution

end Koto.SourceType.Schemes
