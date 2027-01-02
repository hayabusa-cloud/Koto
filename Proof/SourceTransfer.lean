import Proof.SourceOrigin

/-! From an open higher-order argument to a guarded lexical entry.
    Prediction determines wiring. Only a return transfers the claim.
    A divergent argument continues to execute with the original inputs. -/
namespace Koto.SourceType
open Kernel (Interface Gate Port)
open Sequence (Resource Kind)
open LexicalOwnership (Schema names)
open OwnershipPlan (origins row)
open RecursiveFunctions (Term SourceRun TargetRun Step erase)
open SourceEntry (Use Take Source Inputs Start Enter Definitions WellFormed Linked)

structure Consumer (C A V : Type) where
  policy : C → A
  inspect : GuardRead.Body C A Resource
  encode : List A → V
  body : SourceEntry.Body V
  frames : List (SourceEntry.Wrapper V)

def Consumer.atName (q : Consumer C A V) (k : Kind) (x : Nat) : Source C A V k :=
  ⟨.get x,q.policy,q.inspect,q.encode,q.body,q.frames⟩

def Consumer.enter (q : Consumer C A V) (s : Schema) (u : Inputs V W)
    (k : Kind) (x i : Nat) : Start A V W :=
  let r : Resource := ⟨k,u.owners k x⟩
  SourceEntry.make (q.atName k x) u (q.inspect.run ⟨q.policy,r⟩).1 r
    (row u.owners (origins (s.eraseIdx i)))

structure Transfer (rows : Rows) (Ξ : Context) (δ : Facts) (I : Interface V)
    (Γ : Kernel.Context V) (s : Schema) (session : Option Sequence.Session)
    (k : Kind) (e : Expr) (q : Consumer C A V) (Z : Port V) : Prop where
  argument : Checked rows Ξ δ (handles s) e (handle k)
  inspection : SourceEntry.Reads q.inspect
  body : SourceEntry.Derive I ((fun v => ∃ obs, q.encode obs = v)::Γ) ⟨[],session⟩
    (SourceEntry.surround q.frames q.body) Z
  exit : Z.finish.owned = []

variable {C A V W : Type} {rows : Rows} {Ξ : Context} {δ : Facts} {Γ : Kernel.Context V}
  {I : Interface V} {s : Schema} {k : Kind} {e : Expr} {q : Consumer C A V} {Z : Port V}
  {D : Definitions V} {g : Gate V W} {ambient : W → Prop} {u : Inputs V W}
  {slots : Installed.Slots} {loans : Lifetime.Loans}

private theorem split (take : Take x k s out) :
    ∃ pre post, s = pre ++ (x,k)::post ∧ out = pre ++ post ∧ x ∉ pre.map Prod.fst := by
  induction take with
  | here => exact ⟨[],_,rfl,rfl,by simp⟩
  | @there y s out j ne _ ih =>
    obtain ⟨pre,post,rfl,rfl,h⟩ := ih
    exact ⟨(y,j)::pre,post,rfl,rfl,by simp [ne,h]⟩

theorem get_origin (take : Take x k s out) :
    OwnershipPlan.compile (.get (k := k) x) s = some ⟨.token x,origins out,[]⟩ := by
  obtain ⟨pre,post,rfl,rfl,h⟩ := split take
  apply (OwnershipPlan.compile_spec ..).mpr
  simpa only [origins,List.map_append,List.map_cons] using
    LexicalOwnership.Eval.get (sc := .lexical) (origins pre) (origins post) x x k
      (by simpa [names,origins,List.map_map,Function.comp_def] using h)

private theorem distinct (supply : SourceEntry.Supplies Γ s slots u) :
    (s.map Prod.fst).Nodup := by
  have p := supply.fresh
  simp only [names,Inputs.row,row,origins,List.map_append,List.map_map,Function.comp_def] at p
  exact (List.nodup_append.mp p).1

theorem Transfer.ready (d : Transfer rows Ξ δ I Γ s session k e q Z)
    (wf : WellFormed I D) (supply : SourceEntry.Supplies Γ s slots u)
    (gate : g.Valid I ambient) (world : ambient u.clock.world) (loans : Lifetime.Loans)
    (hit : s[i]? = some (x,k)) :
    let a := q.enter s u k x i
    (∀ b, Enter s (q.atName k x) u b ↔ b = a) ∧
      (SourceEntry.start (q.atName k x) u a).lower = a.node ∧
      Linked I D g ambient slots loans Z a (SourceEntry.start (q.atName k x) u a) := by
  have take := take_slot (distinct supply) hit
  have decl : SourceEntry.Judgment I Γ s session (q.atName k x) (s.eraseIdx i) Z :=
    .letOwner (.var take) d.inspection d.body d.exit
  obtain ⟨a,unique,_,_,_,start,linked⟩ := SourceEntry.soundness loans decl wf supply gate world
  have choose := SourceEntry.begin_unique (e := q.atName k x) d.inspection (get_origin take) u
  have eq : a = q.enter s u k x i := (choose a).mp ((unique a).mpr rfl)
  rw [eq] at unique start linked
  exact ⟨unique,start,linked⟩

/-- Independent source reduction first obtains a value. The static
    choice is absent from this relation. -/
def Starts (q : Consumer C A V) (s : Schema) (u : Inputs V W)
    (k : Kind) (e : Expr) (n : Nat) (b : Start A V W) :=
  ∃ i x, PathOf n e (.var i) ∧ s[i]? = some (x,k) ∧ Enter s (q.atName k x) u b

/-- A predicted index can be used only after the erased argument
    returns. In particular, a prediction is never evidence of progress. -/
theorem Transfer.starts (d : Transfer rows Ξ δ I Γ s session k e q Z)
    (supply : SourceEntry.Supplies Γ s slots u) :
    Starts q s u k e n b ↔
      (∃ v, TargetRun n (erase e.raw) v ∧ RecursiveFunctions.Value v) ∧
      ∃ i x, predict s e = some i ∧ s[i]? = some (x,k) ∧ b = q.enter s u k x i := by
  constructor
  · rintro ⟨i,x,run,hit,entered⟩
    obtain ⟨j,_,_,eq,pr,_⟩ := origin d.argument run .var
    cases eq
    have chosen := SourceEntry.begin_unique (e := q.atName k x) d.inspection
      (get_origin (take_slot (distinct supply) hit)) u
    exact ⟨⟨_,(path_iff.mpr ⟨_,run,rfl⟩).erase_exact,.var⟩,i,x,pr,hit,(chosen _).mp entered⟩
  · rintro ⟨⟨v,run,val⟩,i,x,pr,hit,rfl⟩
    obtain ⟨j,_,steps,_,_,eq⟩ := (erased_origin d.argument).mp ⟨run,val⟩
    cases Option.some.inj (eq.symm.trans pr)
    have chosen := SourceEntry.begin_unique (e := q.atName k x) d.inspection
      (get_origin (take_slot (distinct supply) hit)) u
    exact ⟨_,_,steps,hit,(chosen _).mpr rfl⟩

/-- For every target prefix either a further call is possible or the
    unique transfer is ready. No terminating execution is a premise. -/
theorem Transfer.sound (d : Transfer rows Ξ δ I Γ s session k e q Z)
    (wf : WellFormed I D) (supply : SourceEntry.Supplies Γ s slots u)
    (gate : g.Valid I ambient) (world : ambient u.clock.world) (loans : Lifetime.Loans) :
    ∀ {n y}, TargetRun n (erase e.raw) y →
      (∃ z w, PathOf n e z ∧ erase z.raw = y ∧
        Checked rows Ξ δ (handles s) z (handle k) ∧ predict s z = predict s e ∧ Step y w) ∨
      (∃ i x, y = .var i ∧ predict s e = some i ∧ s[i]? = some (x,k) ∧
        let a := q.enter s u k x i
        (∀ b, Starts q s u k e n b ↔ b = a) ∧
        a.owner = ⟨k,u.owners k x⟩ ∧
        a.caller = row u.owners (origins (s.eraseIdx i)) ++ u.frame ∧
        (SourceEntry.start (q.atName k x) u a).lower = a.node ∧
        Linked I D g ambient slots loans Z a (SourceEntry.start (q.atName k x) u a)) := by
  intro n y run
  obtain ⟨z,steps,eq,next⟩ := d.argument.reflect (handles_opaque _) run
  rcases next with val | ⟨w,_,_,step⟩
  · obtain ⟨i,x,hit,rfl,pr,_⟩ := origin d.argument steps val
    obtain ⟨_,same,linked⟩ := d.ready wf supply gate world loans hit
    refine Or.inr ⟨i,x,eq.symm,pr,hit,?_,rfl,rfl,same,linked⟩
    intro b
    rw [d.starts supply]
    constructor
    · rintro ⟨_,j,y,h,p,rfl⟩
      cases Option.some.inj (pr.symm.trans h)
      cases Option.some.inj (hit.symm.trans p)
      rfl
    · rintro rfl
      exact ⟨⟨_,(path_iff.mpr ⟨_,steps,rfl⟩).erase_exact,.var⟩,_,_,pr,hit,rfl⟩
  · exact Or.inl ⟨z,_,steps,eq,(d.argument.run steps).1,predict_prefix d.argument steps,step⟩

/-- Two admissible specializations with the same erased code choose
    exactly the same start, including its caller frame, at every call
    count. This law also covers a call count at which neither returns. -/
theorem coherent {rows' Ξ' δ' e'}
    (p : Checked rows Ξ δ (handles s) e (handle k))
    (p' : Checked rows' Ξ' δ' (handles s) e' (handle k))
    (eq : erase e.raw = erase e'.raw) :
    Starts q s u k e n b ↔ Starts q s u k e' n b := by
  have transport {rows₁ rows₂ Ξ₁ Ξ₂ δ₁ δ₂ a c}
      (l : Checked rows₁ Ξ₁ δ₁ (handles s) a (handle k))
      (r : Checked rows₂ Ξ₂ δ₂ (handles s) c (handle k))
      (same : erase a.raw = erase c.raw) :
      Starts q s u k a n b → Starts q s u k c n b := by
    rintro ⟨i,x,path,hit,entered⟩
    have run := (l.exact path).2.1
    rw [same] at run
    obtain ⟨j,_,other,h,_,_⟩ := (erased_origin r).mp ⟨run,.var⟩
    cases h
    exact ⟨_,_,other,hit,entered⟩
  exact ⟨transport p p' eq,transport p' p eq.symm⟩

end Koto.SourceType
