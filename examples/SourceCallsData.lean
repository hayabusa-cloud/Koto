import SourcePartition

/-! Higher-order calls on opaque data in a ground program. -/
namespace Koto.SourceData
variable {Γ Δ Ω : Scope} {e : Term} {a t : Ty} {i : Nat}


open SourceType (Rows Context Facts Expr PathOf Checked)
open RecursiveFunctions (TargetRun erase)

/-- A call sees one opaque owned argument. No eliminator for its
    internals is available inside the pure function language. -/
structure Call (rows : Rows) (Ξ : Context) (δ : Facts) (a : Ty) (e : Expr) : Prop where
  owned : a.free = false
  use : SourceType.Parameter .linear e
  typed : Checked rows Ξ δ [a.source] e a.source

variable {rows : Rows} {Ξ : Context} {δ : Facts} {f : Expr} {n : Nat}

theorem plain (t : Ty) : SourceType.Opaque [t.source] := by
  intro i a look
  cases i with
  | zero =>
    cases look
    cases t <;> try rfl
    rename_i k; cases k <;> rfl
  | succ i => simp at look

private theorem canonical (h : SourceType.Has rows Ξ δ Γ' v t')
    (eq : Γ' = [a.source]) (owned : a.free = false)
    (conv : SourceType.Convert rows Ξ t' a.source) (val : SourceType.Val v) :
    v = .var 0 := by
  induction h with
  | @var _ i _ _ _ _ _ =>
    subst_vars
    cases i with
    | zero => rfl
    | succ => simp_all
  | unit =>
    have same := conv.expose (kind := .value .unrestricted) rfl
    cases a with
    | token k => cases k <;> cases same
    | _ => first | contradiction | cases same
  | lam arg _ body | recFun arg _ body =>
    have same := conv.expose (arg.arr body.forms.choose_spec)
    cases a with
    | token k => cases k <;> cases same
    | _ => first | contradiction | cases same
  | app | inst => cases val
  | tabs _ form _ =>
    have same := conv.expose form
    cases a with
    | token k => cases k <;> cases same
    | _ => first | contradiction | cases same
  | conv _ via ih => exact ih eq (via.trans conv) val

theorem Call.returned (h : Call rows Ξ δ a f) (steps : PathOf n f z) (v : SourceType.Val z) :
    z = .var 0 := canonical (h.typed.run steps).1.derivation rfl h.owned .refl v

open RecursiveFunctions.Usage (demand)

def Safe (p : RecursiveFunctions.Term) :=
  ∀ {n z}, TargetRun n p z → demand z (RecursiveFunctions.Usage.mark 0) = .once ∧
    (z = .var 0 ∨ ∃ w, RecursiveFunctions.Step z w)

theorem Call.safe (h : Call rows Ξ δ a f) : Safe (erase f.raw) := by
  intro i y path
  obtain ⟨z,steps,eq,front⟩ := h.typed.reflect (plain _) path
  have kind : SourceType.Forms rows Ξ a.source (.value .linear) := by
    simpa only [h.owned,Bool.false_eq_true,ite_false] using formation (rows := rows) (Ξ := Ξ) a
  have owns : SourceType.Owner rows Ξ [a.source] 0 := ⟨_,_,rfl,kind,by decide⟩
  have use := (h.typed.exact steps).2.2 0 owns
  rw [eq] at use
  refine ⟨use.trans (h.use (by decide)),?_⟩
  rcases front with val | ⟨_,_,_,step⟩
  · cases h.returned steps val
    exact .inl eq.symm
  · exact .inr ⟨_,step⟩

def Done (p : RecursiveFunctions.Term) (n : Nat) :=
  ∃ z, TargetRun n p z ∧ RecursiveFunctions.Value z

theorem Call.done (h : Call rows Ξ δ a f) :
    Done (erase f.raw) n ↔ PathOf n f (.var 0) := by
  constructor
  · rintro ⟨_,r,v⟩
    obtain ⟨_,path,val,_⟩ := (h.typed.returns (plain _)).mp ⟨r,v⟩
    cases h.returned path val
    exact path
  · intro path
    exact ⟨_,(h.typed.exact path).2.1,.var⟩

/-- The skeleton describes the data result if the reached calls
    return. Nested calls can depend on earlier local data. -/
inductive Program where
  | ground (e : Term)
  | call (arg : Term) (f : Expr) (body : Program)
  | branch (guard : Term) (l r : Program)

def Program.data : Program → Term
  | .ground e => e
  | .call arg _ body => .letIn arg body.data
  | .branch c l r => .branch c l.data r.data

inductive Derive (rows : Rows) (Ξ : Context) (δ : Facts) :
    Scope → Program → Ty → Scope → Prop where
  | ground : Has start x out rest → Derive rows Ξ δ start (.ground x) out rest
  | call : Has start x param mid → Call rows Ξ δ param g →
      Derive rows Ξ δ (some param :: mid) body out (leave param :: rest) →
      Derive rows Ξ δ start (.call x g body) out rest
  | branch : Has start c .bool mid →
      Derive rows Ξ δ mid l out rest → Derive rows Ξ δ mid r out rest →
      Derive rows Ξ δ start (.branch c l r) out rest

variable {p : Program} {ρ : List Val}

theorem Derive.data (d : Derive rows Ξ δ Γ p a Δ) : Has Γ p.data a Δ := by
  induction d with
  | ground h => exact h
  | call h _ _ ih => exact .letIn h ih
  | branch c _ _ l r => exact .branch c l r

def decode (input : Val) : Expr → Option Val
  | .var 0 => some input
  | .unit => some .unit
  | _ => none

/-- Run the source argument first. Decode the returned value before
    entering the rest of the binding. The index counts pure calls. -/
inductive Run : List Val → Program → Nat → Val → Prop where
  | ground : eval vs x = some v → Run vs (.ground x) 0 v
  | call : eval vs arg = some input → PathOf steps g z → SourceType.Val z →
      decode input z = some v → Run (v :: vs) body j w →
      Run vs (.call arg g body) (steps+j) w
  | left : eval vs c = some (.bool true) → Run vs l cost w → Run vs (.branch c l r) cost w
  | right : eval vs c = some (.bool false) → Run vs r cost w → Run vs (.branch c l r) cost w

abbrev Calls := List RecursiveFunctions.Term

/-- Compile a sequence of pure calls for the supplied inputs. This
    does not evaluate a single recursive call. -/
def schedule (ρ : List Val) : Program → Option Calls
  | .ground _ => some []
  | .call arg g body => do
    let input ← eval ρ arg
    return erase g.raw :: (← schedule (input :: ρ) body)
  | .branch c l r => do
    let .bool b ← eval ρ c | none
    if b then schedule ρ l else schedule ρ r

inductive Finished : Calls → Nat → Prop where
  | nil : Finished [] 0
  | next : Done g cnt → Finished more j → Finished (g :: more) (cnt+j)

theorem Derive.prepare (d : Derive rows Ξ δ Γ p a Δ) (env : Fits Γ ρ) :
    ∃ steps, SourceData.schedule ρ p = some steps ∧ ∀ x ∈ steps, Safe x := by
  induction d generalizing ρ with
  | ground => exact ⟨[],rfl,by simp⟩
  | @call _ _ _ _ g _ _ _ arg valid _ ih =>
    obtain ⟨mid,v,ev,typed,_⟩ := arg.sound env
    obtain ⟨tail,ok,safe⟩ := ih (Fits.cons typed mid)
    refine ⟨erase g.raw::tail,?_,?_⟩
    · simp [SourceData.schedule,ev,ok]
    · exact List.forall_mem_cons.mpr ⟨valid.safe,safe⟩
  | branch c _ _ l r =>
    obtain ⟨mid,v,ev,typed,_⟩ := c.sound env
    cases typed with
    | @bool x =>
      cases x
      · obtain ⟨tail,ok,safe⟩ := r mid
        exact ⟨tail,by simp [SourceData.schedule,ev,ok],safe⟩
      · obtain ⟨tail,ok,safe⟩ := l mid
        exact ⟨tail,by simp [SourceData.schedule,ev,ok],safe⟩

theorem Derive.exact (d : Derive rows Ξ δ Γ p a Δ) (env : Fits Γ ρ)
    (plan : schedule ρ p = some steps) :
    Run ρ p n v ↔ Finished steps n ∧ eval ρ p.data = some v := by
  induction d generalizing ρ steps n v with
  | ground =>
    cases plan
    constructor
    · intro run; cases run with | ground ev => exact ⟨.nil,ev⟩
    · rintro ⟨h,ev⟩; cases h; exact .ground ev
  | call arg typed body ih =>
    obtain ⟨mid,x,hx,val,_⟩ := arg.sound env
    have inside := Fits.cons val mid
    obtain ⟨tail,chosen,_⟩ := body.prepare inside
    simp [SourceData.schedule,hx,chosen] at plan
    subst steps
    simp [Program.data,eval,hx]
    constructor
    · intro run
      cases run with
      | call observed path value read later =>
        cases Option.some.inj (hx.symm.trans observed)
        cases typed.returned path value
        cases read
        obtain ⟨done,eq⟩ := (ih inside chosen).mp later
        exact ⟨.next (typed.done.mpr path) done,eq⟩
    · rintro ⟨ok,ev⟩
      cases ok with
      | next first rest =>
        exact .call hx (typed.done.mp first) .var rfl ((ih inside chosen).mpr ⟨rest,ev⟩)
  | branch c _ _ l r =>
    obtain ⟨mid,x,ev,val,_⟩ := c.sound env
    cases val with
    | @bool b =>
      cases b
      · simp [SourceData.schedule,ev] at plan
        simp [Program.data,eval,ev]
        rw [← r mid plan]
        constructor
        · intro run
          cases run with
          | left h _ => rw [ev] at h; contradiction
          | right _ tail => exact tail
        · exact .right ev
      · simp [SourceData.schedule,ev] at plan
        simp [Program.data,eval,ev]
        rw [← l mid plan]
        constructor
        · intro run
          cases run with
          | right h _ => rw [ev] at h; contradiction
          | left _ tail => exact tail
        · exact .left ev

open SourceType (Consumer)
open Sequence (Kind)
open LexicalOwnership (Schema)
open SourceEntry (Supplies Inputs Enter Definitions WellFormed Linked start Start)
open Kernel (Interface Port Gate)

def Begins (p : Program) (s : Schema) (u : Inputs V W) (xs : List Bool)
    (q : Consumer C A V) (k : Kind) (count : Nat) (a : Start A V W) :=
  ∃ x, (x,k) ∈ s ∧ Run (args u.owners s xs) p count (.token ⟨k,u.owners k x⟩) ∧
    Enter s (q.atName k x) u a

variable {C A V W : Type} {I : Interface V} {D : Definitions V} {X : Kernel.Context V}
  {g : Gate V W} {ambient : W → Prop} {u : Inputs V W} {Z : Port V}
  {slots : Installed.Slots} {q : Consumer C A V} {session : Option Sequence.Session}
  {s : Schema} {k : Kind}

/-- Fix the lookup before evaluating the ordinary inputs. The selected
    path can still contain arbitrarily many calls that must return
    before the lookup may deliver the handle. -/
theorem Derive.execution (d : Derive rows Ξ δ (inputs s n) p (.token k) Δ)
    (read : SourceEntry.Reads q.inspect)
    (body : SourceEntry.Derive I ((fun v => ∃ obs, q.encode obs = v)::X) ⟨[],session⟩
      (SourceEntry.surround q.frames q.body) Z)
    (exit : Z.finish.owned = []) (wf : WellFormed I D) (gate : g.Valid I ambient)
    (loans : Lifetime.Loans) :
    ∃ (j x : Nat), s[j]? = some (x,k) ∧ pick s n p.data = some ⟨k,x⟩ ∧
      ∀ {u : Inputs V W}, Supplies X s slots u → ambient u.clock.world →
        ∀ xs : List Bool, xs.length = n →
        let a := q.enter s u k x j
        ∃ steps, schedule (args u.owners s xs) p = some steps ∧
          (∀ g ∈ steps, Safe g) ∧
          (∀ count b, Begins p s u xs q k count b ↔ Finished steps count ∧ b = a) ∧
          (∀ count b, Begins p s u xs q k count b →
            b.caller = OwnershipPlan.row u.owners (OwnershipPlan.origins (s.eraseIdx j)) ++ u.frame ∧
            Linked I D g ambient slots loans Z b (start (q.atName k x) u b)) := by
  obtain ⟨j,x,hit,which,boot⟩ := entry (slots := slots) d.data read body exit wf gate loans
  refine ⟨j,x,hit,which,?_⟩
  intro u sup world xs len a
  obtain ⟨ready,caller,linked⟩ := boot sup world xs len
  have env : Fits (inputs s n) (args u.owners s xs) := by
    rw [← len]; exact inputs_fit _ _ _
  obtain ⟨steps,plan,safe⟩ := d.prepare env
  have exactEntry (count b) :
      Begins p s u xs q k count b ↔ Finished steps count ∧ b = a := by
    rw [← ready]
    constructor
    · rintro ⟨_,mem,run,go⟩
      obtain ⟨ok,result⟩ := (d.exact env plan).mp run
      exact ⟨ok,_,mem,result,go⟩
    · rintro ⟨ok,_,mem,result,go⟩
      exact ⟨_,mem,(d.exact env plan).mpr ⟨ok,result⟩,go⟩
  refine ⟨steps,plan,safe,exactEntry,?_⟩
  intro count b run
  rw [((exactEntry count b).mp run).2]
  exact ⟨caller,linked⟩

#koto_audit plain
#koto_audit Call.returned
#koto_audit Call.safe
#koto_audit Call.done
#koto_audit Derive.data
#koto_audit Derive.prepare
#koto_audit Derive.exact
#koto_audit Derive.execution

end Koto.SourceData
