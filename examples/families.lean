import Proof.Audit

/-! Specialization of pure recursive values constrained by a self family.
    The method type and result type both bind Self at index zero. -/
namespace Koto.RecursiveFunctions.Usage.Families

structure Family where
  admits : Mode → Bool
  method : Ty

def Family.sub (F : Family) (σ : Nat → Ty) : Family :=
  ⟨F.admits,F.method.sub (Ty.liftSub σ)⟩

def uses (F : Family) (b : Ty) (κ : Scope) (u : Mode) :=
  let θ := extend (some u) κ
  if F.admits u && (kind F.method θ).isSome then kind b θ else none

structure Bound (F : Family) (κ : Scope) {Γ b} (d : Code (shift Γ) b) (m : Mode) : Prop where
  value : Value d.term
  capture : Available κ Γ (.tabs d.term)
  stable : common (uses F b κ) = some m
  body : ∀ u, (uses F b κ u).isSome = true → Valid (extend (some u) κ) d

structure Member (F : Family) (κ : Scope) (a : Ty) where
  use : Mode
  formed : kind a κ = some use
  admitted : F.admits use = true
  method : Code [] (Ty.inst F.method a)
  valid : Valid κ method
  value : Value method.term

variable {Γ : Context} {κ : Scope} {F : Family} {b a : Ty} {m : Mode}
  {d : Code (shift Γ) b}

theorem uses_sub (σ : Nat → Ty) :
    uses (F.sub σ) (b.sub (Ty.liftSub σ)) κ = uses F b (pulled σ κ) := by
  funext u
  unfold uses Family.sub
  have under (t : Ty) : kind (t.sub (Ty.liftSub σ)) (extend (some u) κ) =
      kind t (extend (some u) (pulled σ κ)) := by
    rw [← pulled_lift,kind_sub]
  simp only [under]

theorem Bound.sub (σ : Nat → Ty) (h : Bound F (pulled σ κ) d m) :
    ∃ c : Code (shift (Γ.map (Ty.sub σ))) (b.sub (Ty.liftSub σ)),
      c.term = d.term ∧ Bound (F.sub σ) κ c m := by
  have image := d.types (Ty.liftSub σ)
  have ctx : (shift Γ).map (Ty.sub (Ty.liftSub σ)) = shift (Γ.map (Ty.sub σ)) := by
    simp [shift,List.map_map,Function.comp_def,Ty.lift_shift]
  rw [ctx] at image
  refine ⟨image.code,image.term,?_,?_,?_,?_⟩
  · rw [image.term]; exact h.value
  · intro i owns
    rw [image.term]
    apply h.capture i
    simp only [owner,List.getElem?_map] at owns ⊢
    cases hi : Γ[i]? with
    | none => simp [hi] at owns
    | some t => simpa [hi,kind_sub,pulled] using owns
  · rw [uses_sub]; exact h.stable
  · intro u hu
    rw [uses_sub] at hu
    apply image.valid
    rw [pulled_lift]
    exact h.body u hu

theorem Member.sub (σ : Nat → Ty) (x : Member F (pulled σ κ) a) :
    ∃ y : Member (F.sub σ) κ (a.sub σ), y.use = x.use ∧ y.method.term = x.method.term := by
  have image := x.method.types σ
  rw [Ty.sub_inst] at image
  refine ⟨⟨x.use,?_,x.admitted,image.code,image.valid _ x.valid,?_⟩,rfl,image.term⟩
  · rw [kind_sub]; exact x.formed
  · exact image.term.symm ▸ x.value

/-- Check the open body at the actual use. Instantiating the annotations
    preserves its code and never changes the result's ownership class. -/
theorem specialize (h : Bound F κ d m) (x : Member F κ a)
    (formed : (kind (Ty.inst b a) κ).isSome = true) :
    kind (Ty.inst b a) κ = some m ∧
    (∃ out : Code Γ (Ty.inst b a), out.term = d.term ∧ Valid κ out) ∧
    Step (.inst (.tabs d.term)) d.term ∧ SameOwners κ Γ (.inst (.tabs d.term)) d.term := by
  have method := x.valid.formed
  rw [kind_inst,x.formed] at method
  have eq : uses F b κ x.use = kind (Ty.inst b a) κ := by
    simp [uses,x.admitted,method,kind_inst,x.formed]
  have ok := h.body x.use (eq.symm ▸ formed)
  refine ⟨?_,?_,.typeBeta h.value,?_⟩
  · cases choice : kind (Ty.inst b a) κ with
    | none => rw [choice] at formed; contradiction
    | some v => exact congrArg some ((common_iff _ _).mp h.stable |>.2 _ v (eq.trans choice))
  · have image := d.types (Ty.head a)
    have cancel : Ty.sub (Ty.head a) ∘ Ty.rename Nat.succ = id := funext fun t => Ty.inst_shift t a
    have scope : pulled (Ty.head a) κ = extend (kind a κ) κ := by funext i; cases i <;> rfl
    have valid := image.valid κ (by rw [scope,x.formed]; exact ok)
    have out := show ∃ c : Code ((shift Γ).map (Ty.sub (Ty.head a))) (Ty.inst b a),
        c.term = d.term ∧ Valid κ c from ⟨image.code,image.term,valid⟩
    have back : (shift Γ).map (Ty.sub (Ty.head a)) = Γ := by simp [shift,List.map_map,cancel]
    rw [back] at out
    exact out
  · intro i owns
    have none := sealed_empty (show Demand.mul .shared (demand d.term (mark i)) ≠ .shared
      from h.capture i owns)
    simp [demand,none]

theorem every_run (h : Bound F κ d m) (x : Member F κ a)
    (formed : (kind (Ty.inst b a) κ).isSome = true) (run : SourceRun n d.term z) :
    (∃ out : Code Γ (Ty.inst b a), out.term = z ∧ Valid κ out) ∧
    SameOwners κ Γ (.inst (.tabs d.term)) z := by
  obtain ⟨_,⟨out,raw,ok⟩,_,same⟩ := specialize h x formed
  obtain ⟨next,keep⟩ := preservation_run out ok (raw.symm ▸ run : SourceRun n out.term z)
  rw [raw] at keep
  exact ⟨next,fun i owns => (keep i owns).trans (same i owns)⟩

section Closed
variable {d : Code (shift []) b}

def accepts (F : Family) (κ : Scope) (d : Code (shift []) b) (m : Mode) :=
  isValue d.term && common (uses F b κ) == some m && modes.all fun u =>
    !(uses F b κ u).isSome || check (extend (some u) κ) d

theorem accepts_iff : accepts F κ d m = true ↔ Bound F κ d m := by
  simp only [accepts,Bool.and_eq_true,value_iff,beq_iff_eq,List.all_eq_true,in_modes,true_implies]
  constructor
  · rintro ⟨⟨val,same⟩,all⟩
    refine ⟨val,?_,same,?_⟩
    · intro i owns; simp [owner] at owns
    · intro u hu
      apply (check_exact ..).mp
      simpa [hu] using all u
  · intro h
    refine ⟨⟨h.value,h.stable⟩,fun u => ?_⟩
    cases hu : (uses F b κ u).isSome with
    | false => rfl
    | true => exact (check_exact ..).mpr (h.body u hu)

/-- A closed specialization can run in any typed kernel context. -/
theorem enter (h : Bound F κ d m) (x : Member F κ a)
    (formed : (kind (Ty.inst b a) κ).isSome = true)
    (I : Kernel.Interface V) (P : Kernel.Program V) (γ : Kernel.Context V)
    (δ : Kernel.Row) (s : Sequence.State) :
    Kernel.Typed I γ δ s (.eval (.inst (.tabs d.term))) (I.eval (Ty.inst b a)) s ∧
    Kernel.Step P (.eval (.inst (.tabs d.term))) (.eval d.term) ∧
    Kernel.Typed I γ δ s (.eval d.term) (I.eval (Ty.inst b a)) s := by
  obtain ⟨_,⟨out,raw,ok⟩,beta,_⟩ := specialize h x formed
  obtain ⟨u,hu⟩ := ((common_iff ..).mp h.stable).1
  refine ⟨.eval (.inst (.tabs h.value (h.body u (by rw [hu]; rfl)).typed) a),
    .eval beta,.eval ?_⟩
  rw [← raw]; exact ok.typed

/-- A method invocation passes the implementation explicitly. No runtime
    table is consulted to discover the meaning of a type parameter. -/
theorem with_method (h : Bound F κ d m) (x : Member F κ a)
    (call : Ty.inst b a = .arr (Ty.inst F.method a) t)
    (formed : (kind (Ty.inst b a) κ).isSome = true) :
    ∃ c : Code [] t, c.term = .app d.term x.method.term ∧ Valid κ c := by
  have body := (specialize h x formed).2.1
  rw [call] at body
  obtain ⟨f,raw,ok⟩ := body
  refine ⟨.app f x.method,by rw [Code.term,raw],?_,?_,ok,x.valid⟩
  · have form := ok.formed
    cases ht : kind t κ with
    | none => simp [kind,ht] at form
    | some => rfl
  · intro i owns; simp [owner] at owns

end Closed

-- A reusable closure saves a Self value. Erasing the family at the
-- abstraction would require this same closure to capture a linear Self.
def reusable : Family := ⟨(· == .unrestricted),.arr (.var 0) (.var 0)⟩
def keep : Code (shift []) (.arr (.var 0) (.arr .unit (.var 0))) :=
  .lam (.lam (.var 1 rfl))
def unitMember : Member reusable Identity.emptyScope .unit :=
  ⟨.unrestricted,rfl,rfl,.lam (.var 0 rfl),(check_exact ..).mp (by decide),.lam⟩

theorem early_erasure :
    check Identity.emptyScope (.tabs (ctx := []) keep) = false ∧
    accepts reusable Identity.emptyScope keep .unrestricted = true ∧
    ∃ out : Code [] (.arr .unit (.arr .unit .unit)),
      out.term = keep.term ∧ Valid Identity.emptyScope out := by
  refine ⟨by decide,by decide,?_⟩
  have ok : Bound reusable Identity.emptyScope keep .unrestricted := accepts_iff.mp (by decide)
  exact (specialize ok unitMember (by decide)).2.1

#koto_audit Bound.sub
#koto_audit Member.sub
#koto_audit specialize
#koto_audit every_run
#koto_audit accepts_iff
#koto_audit enter
#koto_audit with_method
#koto_audit early_erasure


/-- A method can have a well-formed annotation before substituting
    Self and still fail to implement the declared family at a. -/
def admitsMethod (F : Family) (κ : Scope) (a : Ty) {t : Ty} (c : Code [] t) : Bool :=
  (kind a κ).any F.admits && decide (t = Ty.inst F.method a) && check κ c && isValue c.term

theorem method_iff {c : Code [] t} :
    admitsMethod F κ a c = true ↔
      ∃ x : Member F κ a, t = Ty.inst F.method a ∧ x.method.term = c.term ∧ Valid κ c := by
  simp only [admitsMethod,Bool.and_eq_true,decide_eq_true_eq,check_exact,value_iff]
  constructor
  · rintro ⟨⟨⟨adm,rfl⟩,ok⟩,value⟩
    cases he : kind a κ with
    | none => simp [he] at adm
    | some u =>
      rw [he] at adm
      exact ⟨⟨u,he,adm,c,ok,value⟩,rfl,rfl,ok⟩
  · rintro ⟨x,eq,raw,ok⟩
    exact ⟨⟨⟨by rw [x.formed]; exact x.admitted,eq⟩,ok⟩,raw ▸ x.value⟩

section Calls
variable {t : Ty} {f : Code (shift []) (.arr F.method t)}

def invoke (f : Code (shift []) (.arr F.method t)) (x : Member F κ a) : Term :=
  .app (.inst (.tabs f.term)) x.method.term

/-- A method call is part of the source. Only the preceding type
    application disappears when the specialization is erased. -/
theorem source_call (h : Bound F κ f m) (x : Member F κ a)
    (formed : (kind (Ty.inst (.arr F.method t) a) κ).isSome = true)
    (I : Kernel.Interface V) (D : SourceEntry.Definitions V) (s : Sequence.State) :
    let r := Ty.inst t a
    let after := Term.app f.term x.method.term
    let p := SourceEntry.Body.eval (V := V) (invoke f x) .nil r
    let q := SourceEntry.Body.eval (V := V) after .nil r
    let X : Kernel.Port V := ⟨SourceEntry.empty,I.eval r,s⟩
    SourceEntry.Derive I [] s p X ∧ SourceEntry.Contract I D p q ∧
      SourceEntry.Derive I [] s q X ∧ Kernel.Step D.lower p.lower q.lower ∧
      erase (invoke f x) = erase after ∧
      ∀ n y, TargetRun n (erase after) y ↔
        ∃ z, SourceRun n (invoke f x) z ∧ erase z = y := by
  intro r after p q X
  obtain ⟨u,hu⟩ := ((common_iff ..).mp h.stable).1
  have body := (h.body u (by rw [hu]; rfl)).typed
  have caller : Typed [] (invoke f x) r :=
    .app (.inst (.tabs h.value body) a) x.valid.typed
  have step : SourceEntry.Contract I D p q := .eval rfl (.fn (.typeBeta h.value))
  obtain ⟨c,eq,ok⟩ := with_method (t := r) h x rfl formed
  exact ⟨.eval caller .nil,step,.eval (by unfold after; rw [← eq]; exact ok.typed) .nil,step.lower,rfl,
    fun _ _ => cost_exact caller⟩

/-- The checking results provide the two derivations at the call.
    There is no assumed implementation witness or successful run. -/
theorem checked_call {c : Code [] u}
    (body : accepts F κ f m = true) (method : admitsMethod F κ a c = true)
    (formed : (kind (Ty.inst (.arr F.method t) a) κ).isSome = true)
    (I : Kernel.Interface V) (D : SourceEntry.Definitions V) (s : Sequence.State) :
    let r := Ty.inst t a
    let p := SourceEntry.Body.eval (V := V) (.app (.inst (.tabs f.term)) c.term) .nil r
    let q := SourceEntry.Body.eval (V := V) (.app f.term c.term) .nil r
    let X : Kernel.Port V := ⟨SourceEntry.empty,I.eval r,s⟩
    SourceEntry.Derive I [] s p X ∧ SourceEntry.Contract I D p q ∧
      SourceEntry.Derive I [] s q X ∧ Kernel.Step D.lower p.lower q.lower := by
  obtain ⟨x,_,raw,_⟩ := method_iff.mp method
  rw [← raw]
  obtain ⟨first,step,last,lower,_⟩ := source_call (accepts_iff.mp body) x formed I D s
  exact ⟨first,step,last,lower⟩

/-- The receiver representations may differ. A relation on Self
    extends through the call if it relates the two actual methods
    at the substituted signature. -/
theorem related_call (h : Bound F κ f m) (x : Member F κ a) (y : Member F κ a')
    (P : Relation.Cost) (A : Relation.Candidate)
    (methods : Relation.Related (Relation.interp P F.method (Relation.extend A ρ))
      n x.method.term y.method.term) :
    Relation.Computes P (Relation.interp P t (Relation.extend A ρ))
      n (invoke f x) (invoke f y) := by
  obtain ⟨u,hu⟩ := ((common_iff ..).mp h.stable).1
  have typed := (h.body u (by rw [hu]; rfl)).typed
  have env : Relation.Environment P (Relation.extend A ρ) [] n Term.var Term.var :=
    ⟨fun _ => .var,fun _ => .var,by simp⟩
  have body : Relation.Computes P (Relation.interp P (.arr F.method t) (Relation.extend A ρ))
      n (f.term.sub Term.var) (f.term.sub Term.var) :=
    Relation.fundamental P typed env
  have sub_id (v : Term) : v.sub Term.var = v := by
    have idSub : Term.liftSub Term.var = Term.var := by funext i; cases i <;> rfl
    induction v <;> simp_all only [Term.sub]
  rw [sub_id] at body
  intro k z limit run value
  exact Relation.application
    (Relation.afterRuns P _ (Relation.one (.typeBeta h.value)) (Relation.one (.typeBeta h.value))
      (P.refl 0) (fun _ => body))
    (methods.computes P) limit run value

end Calls

def dispatch : Code (shift []) (.arr reusable.method reusable.method) :=
  .lam (.lam (.app (.var 1 rfl) (.var 0 rfl)))

theorem selected_method :
    admitsMethod reusable Identity.emptyScope .unit unitMember.method = true ∧
    admitsMethod reusable Identity.emptyScope (.arr .unit .unit) unitMember.method = false ∧
    accepts reusable Identity.emptyScope dispatch .unrestricted = true := by decide

/-- Install a method, supply its receiver and execute the method.
    The type application costs no additional function call. -/
theorem dispatch_cost :
    let call := Term.app (invoke dispatch unitMember) .unit
    SourceRun 3 call .unit ∧ TargetRun 3 (erase call) .unit := by
  intro call
  have run : SourceRun (0 + (1 + (1 + (1 + 0)))) call .unit :=
    .cons (.fn (.fn (.typeBeta .lam))) (.cons (.fn (.beta .lam))
      (.cons (.beta .unit) (.cons (.beta .unit) .nil)))
  exact ⟨run,run.erase_exact⟩

#koto_audit method_iff
#koto_audit source_call
#koto_audit checked_call
#koto_audit related_call
#koto_audit selected_method
#koto_audit dispatch_cost

end Koto.RecursiveFunctions.Usage.Families
