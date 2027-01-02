import Proof.Audit

/-! Ground data with local bindings and branch joins. A descriptor can
    move through a sum or pair. If the result is a single handle, the
    residual context determines its identity even when the path through
    the term depends on runtime data. -/
namespace Koto.SourceData
open Sequence (Resource Kind)
open LexicalOwnership (Schema)
open OwnershipPlan (Assignment)
open RecursiveFunctions.Usage (Mode)
open RecursiveFunctions.Usage.Mode

inductive Ty where
  | unit | bool | token (k : Kind)
  | prod (a b : Ty) | sum (a b : Ty)
  deriving DecidableEq

def Ty.free : Ty → Bool
  | .unit | .bool => true
  | .token _ => false
  | .prod a b | .sum a b => a.free && b.free

def Ty.source : Ty → SourceType.Ty
  | .unit => .base .unit
  | .bool => .base .bool
  | .token k => SourceType.handle k
  | .prod a b => .two .prod a.source b.source
  | .sum a b => .two .sum a.source b.source

theorem formation (t : Ty) :
    SourceType.Forms rows Ξ t.source (.value (if t.free then unrestricted else linear)) := by
  induction t with
  | unit | bool => rfl
  | token k => cases k <;> rfl
  | prod a b l r | sum a b l r =>
    exact ⟨_,_,l,r,by
      cases h : a.free <;> cases j : b.free <;> simp only [Ty.free,h,j] <;> rfl⟩

/-- De Bruijn indices stay fixed when a slot is spent. A pair pattern
    binds the second component at zero and the first at one. -/
inductive Term where
  | var (i : Nat) | unit | bool (b : Bool)
  | pair (a b : Term) | fst (a : Term) | snd (a : Term)
  | inl (a : Term) | inr (b : Term)
  | letIn (e body : Term) | unpack (e body : Term)
  | branch (test l r : Term) | casesOf (e l r : Term)

abbrev Scope := List (Option Ty)

def leave (t : Ty) : Option Ty := if t.free then some t else none

inductive Reads : Scope → Nat → Ty → Scope → Prop where
  | here : Reads (some a :: Γ) 0 a (leave a :: Γ)
  | there : Reads Γ i a Δ → Reads (b :: Γ) (i+1) a (b :: Δ)

/-- Thread the live slots in evaluation order. Joining alternatives
    compares residual slots, so the two arms may visit them in different
    orders. A bound slot must have exactly its exit state. -/
inductive Has : Scope → Term → Ty → Scope → Prop where
  | var : Reads Γ i a Δ → Has Γ (.var i) a Δ
  | unit : Has Γ .unit .unit Γ
  | bool : Has Γ (.bool b) .bool Γ
  | pair : Has Γ e a Δ → Has Δ f b Ω → Has Γ (.pair e f) (.prod a b) Ω
  | fst : Has Γ e (.prod a b) Δ → b.free → Has Γ (.fst e) a Δ
  | snd : Has Γ e (.prod a b) Δ → a.free → Has Γ (.snd e) b Δ
  | inl : Has Γ e a Δ → Has Γ (.inl e) (.sum a b) Δ
  | inr : Has Γ e b Δ → Has Γ (.inr e) (.sum a b) Δ
  | letIn : Has Γ e a Δ → Has (some a :: Δ) f c (leave a :: Ω) → Has Γ (.letIn e f) c Ω
  | unpack : Has Γ e (.prod a b) Δ →
      Has (some b :: some a :: Δ) f c (leave b :: leave a :: Ω) → Has Γ (.unpack e f) c Ω
  | branch : Has Γ e .bool Δ → Has Δ l c Ω → Has Δ r c Ω → Has Γ (.branch e l r) c Ω
  | casesOf : Has Γ e (.sum a b) Δ →
      Has (some a :: Δ) l c (leave a :: Ω) → Has (some b :: Δ) r c (leave b :: Ω) →
      Has Γ (.casesOf e l r) c Ω

inductive Val where
  | unit | bool (b : Bool) | token (r : Resource)
  | pair (a b : Val) | inl (a : Val) | inr (b : Val)
  deriving DecidableEq

/-- No types, ownership masks or branch certificates in the evaluator. -/
def eval (ρ : List Val) : Term → Option Val
  | .var i => ρ[i]?
  | .unit => some .unit
  | .bool b => some (.bool b)
  | .pair e f => do return .pair (← eval ρ e) (← eval ρ f)
  | .fst e => do
      let .pair v _ ← eval ρ e | none
      return v
  | .snd e => do
      let .pair _ v ← eval ρ e | none
      return v
  | .inl e => do return .inl (← eval ρ e)
  | .inr e => do return .inr (← eval ρ e)
  | .letIn e f => do eval ((← eval ρ e) :: ρ) f
  | .unpack e f => do
      let .pair x y ← eval ρ e | none
      eval (y :: x :: ρ) f
  | .branch e l r => do
      let .bool b ← eval ρ e | none
      if b then eval ρ l else eval ρ r
  | .casesOf e l r => do
      match ← eval ρ e with
      | .inl v => eval (v :: ρ) l
      | .inr v => eval (v :: ρ) r
      | _ => none

inductive At : Val → Ty → Prop where
  | unit : At .unit .unit
  | bool : At (.bool b) .bool
  | token : At (.token r) (.token r.kind)
  | pair : At x a → At y b → At (.pair x y) (.prod a b)
  | inl : At x a → At (.inl x) (.sum a b)
  | inr : At y b → At (.inr y) (.sum a b)

inductive Fits : Scope → List Val → Prop where
  | nil : Fits [] []
  | cons : At v a → Fits Γ ρ → Fits (some a :: Γ) (v :: ρ)
  | spent : Fits Γ ρ → Fits (none :: Γ) (v :: ρ)

abbrev Weight := Resource → Nat

def load (p : Weight) : Val → Nat
  | .unit | .bool _ => 0
  | .token r => p r
  | .pair x y => load p x + load p y
  | .inl x | .inr x => load p x

def held (p : Weight) : Scope → List Val → Nat
  | some _ :: Γ, x :: ρ => load p x + held p Γ ρ
  | none :: Γ, _ :: ρ => held p Γ ρ
  | _, _ => 0

variable {Γ Δ Ω : Scope} {ρ : List Val} {a t : Ty} {v : Val} {e : Term}

theorem At.zero (h : At v a) (u : a.free) (p : Weight) : load p v = 0 := by
  induction h with
  | token => contradiction
  | unit | bool => rfl
  | pair _ _ i j =>
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp u
    simp [load,i l,j r]
  | inl _ i => exact i ((Bool.and_eq_true ..).mp u).1
  | inr _ i => exact i ((Bool.and_eq_true ..).mp u).2

theorem At.exit (h : At v a) (p : Weight) :
    held p (leave a :: Γ) (v :: ρ) = held p Γ ρ := by
  by_cases u : a.free
  · simp [leave,u,held,h.zero u]
  · simp [leave,u,held]

theorem Fits.tail (env : Fits (b :: Γ) (x :: ρ)) : Fits Γ ρ := by
  cases env <;> assumption

def Returns (Γ : Scope) (e : Term) (a : Ty) (Δ : Scope) (ρ : List Val) :=
  Fits Δ ρ ∧ ∃ v, eval ρ e = some v ∧ At v a ∧
    ∀ p, load p v + held p Δ ρ = held p Γ ρ

theorem Reads.sound (d : Reads Γ i a Δ) (env : Fits Γ ρ) : Returns Γ (.var i) a Δ ρ := by
  induction d generalizing ρ with
  | @here a Γ =>
    cases env with
    | cons val tail =>
      refine ⟨?_,_,rfl,val,fun p => ?_⟩
      · unfold leave; split
        · exact .cons val tail
        · exact .spent tail
      · rw [val.exit,held]
  | @there _ _ _ _ b _ ih =>
    cases env with
    | cons val tail | spent tail =>
      obtain ⟨ok,v,hit,typed,bal⟩ := ih tail
      refine ⟨?_,v,hit,typed,fun p => ?_⟩
      · first | exact .cons val ok | exact .spent ok
      · have := bal p
        simp only [held]
        omega

/-- Every input assignment gives a result. Counting each identity
    separately also checks that the result and the residual do not
    overlap when the input has no overlap. -/
theorem Has.sound (d : Has Γ e a Δ) (env : Fits Γ ρ) : Returns Γ e a Δ ρ := by
  induction d generalizing ρ with
  | var use => exact use.sound env
  | unit => exact ⟨env,_,rfl,.unit,fun p => Nat.zero_add _⟩
  | bool => exact ⟨env,_,rfl,.bool,fun p => Nat.zero_add _⟩
  | pair _ _ l r =>
    obtain ⟨mid,x,hx,va,ca⟩ := l env
    obtain ⟨out,y,hy,vb,cb⟩ := r mid
    exact ⟨out,_,by simp [eval,hx,hy],.pair va vb,
      fun p => by rw [load,Nat.add_assoc,cb,ca]⟩
  | fst _ u ih =>
    obtain ⟨out,_,hit,typed,count⟩ := ih env
    cases typed with
    | pair vx vy =>
      exact ⟨out,_,by simp [eval,hit],vx,fun p => by simpa [load,vy.zero u] using count p⟩
  | snd _ u ih =>
    obtain ⟨out,_,hit,typed,count⟩ := ih env
    cases typed with
    | pair vx vy =>
      exact ⟨out,_,by simp [eval,hit],vy,fun p => by simpa [load,vx.zero u] using count p⟩
  | inl _ ih =>
    obtain ⟨out,x,hit,typed,count⟩ := ih env
    exact ⟨out,_,by simp [eval,hit],.inl typed,count⟩
  | inr _ ih =>
    obtain ⟨out,x,hit,typed,count⟩ := ih env
    exact ⟨out,_,by simp [eval,hit],.inr typed,count⟩
  | letIn _ _ l r =>
    obtain ⟨mid,x,hx,vx,cx⟩ := l env
    obtain ⟨out,y,hy,vy,cy⟩ := r (.cons vx mid)
    refine ⟨out.tail,y,by simp [eval,hx,hy],vy,fun p => ?_⟩
    simpa only [vx.exit,held,cx] using cy p
  | unpack _ _ l r =>
    obtain ⟨mid,w,hw,vw,cw⟩ := l env
    cases vw with
    | pair vx vy =>
      obtain ⟨out,z,hz,vz,cz⟩ := r (.cons vy (.cons vx mid))
      refine ⟨out.tail.tail,z,by simp [eval,hw,hz],vz,fun p => ?_⟩
      have h := cz p
      rw [vy.exit,vx.exit,held,held] at h
      have w := cw p
      rw [load] at w
      omega
  | branch _ _ _ g l r =>
    obtain ⟨mid,w,hw,vw,cw⟩ := g env
    cases vw with
    | @bool b =>
      cases b
      · obtain ⟨out,v,h,t,c⟩ := r mid
        exact ⟨out,v,by simp [eval,hw,h],t,fun p => (c p).trans (by simpa [load] using cw p)⟩
      · obtain ⟨out,v,h,t,c⟩ := l mid
        exact ⟨out,v,by simp [eval,hw,h],t,fun p => (c p).trans (by simpa [load] using cw p)⟩
  | casesOf _ _ _ g l r =>
    obtain ⟨mid,w,hw,vw,cw⟩ := g env
    cases vw with
    | inl vx =>
      obtain ⟨out,y,hy,vy,cy⟩ := l (.cons vx mid)
      refine ⟨out.tail,y,by simp [eval,hw,hy],vy,fun p => ?_⟩
      rw [← cw p,load]
      simpa only [vx.exit,held] using cy p
    | inr vx =>
      obtain ⟨out,y,hy,vy,cy⟩ := r (.cons vx mid)
      refine ⟨out.tail,y,by simp [eval,hw,hy],vy,fun p => ?_⟩
      rw [← cw p,load]
      simpa only [vx.exit,held] using cy p

/-- The external interface consists of named handles followed by
    unrestricted Boolean inputs. The latter can vary between runs. -/
def inputs (s : Schema) (n : Nat) : Scope :=
  s.map (fun x => some (.token x.2)) ++ List.replicate n (some .bool)

def args (σ : Assignment) (s : Schema) (flags : List Bool) :=
  s.map (fun x => Val.token ⟨x.2, σ x.2 x.1⟩) ++ flags.map Val.bool

def names : Assignment := fun _ x => x

theorem inputs_fit (σ : Assignment) (s : Schema) (flags : List Bool) :
    Fits (inputs s flags.length) (args σ s flags) := by
  induction s with
  | nil =>
    induction flags with
    | nil => exact .nil
    | cons _ _ ih => exact .cons .bool ih
  | cons x s ih => exact .cons .token ih

theorem flags_empty (p : Weight) (flags : List Bool) :
    held p Γ (flags.map Val.bool) = 0 := by
  induction flags generalizing Γ with
  | nil => cases Γ with
    | nil => rfl
    | cons a _ => cases a <;> rfl
  | cons b bs ih =>
    cases Γ with
    | nil => rfl
    | cons a _ => cases a <;> simp [held,load,ih]

/-- Transport a count through a change of host identities and arbitrary
    changes to ordinary inputs. This works for every residual mask. -/
theorem recount (p : Weight) (σ : Assignment) (s : Schema) (xs ys : List Bool) :
    held p Γ (args σ s xs) = held (p ∘ OwnershipPlan.handle σ) Γ (args names s ys) := by
  induction s generalizing Γ with
  | nil => simp [args,flags_empty]
  | cons x s ih =>
    cases Γ with
    | nil => rfl
    | cons a _ =>
      cases a with
      | none => exact ih
      | some _ => exact congrArg (load p (.token ⟨x.2,σ x.2 x.1⟩) + ·) ih

def mark (r : Resource) : Weight := fun z => if r = z then 1 else 0

theorem absent (flags : List Bool) (h : (x,k) ∉ s) :
    held (mark ⟨k,x⟩) Γ (args names s flags) = 0 := by
  induction s generalizing Γ with
  | nil => simp [args,flags_empty]
  | cons y s ih =>
    obtain ⟨j,t⟩ := y
    simp only [List.mem_cons,not_or] at h
    have diff : mark ⟨k,x⟩ ⟨t,names t j⟩ = 0 := by
      unfold mark names
      split
      · rename_i eq
        cases eq
        exact (h.1 rfl).elim
      · rfl
    cases Γ with
    | nil => rfl
    | cons a _ =>
      cases a with
      | none => exact ih h.2
      | some _ => exact (congrArg (· + _) diff).trans ((Nat.zero_add _).trans (ih h.2))

theorem At.as_token (h : At v (.token k)) : ∃ r, v = .token r := by
  cases h
  exact ⟨_,rfl⟩

def pick (s : Schema) (n : Nat) (e : Term) : Option Resource := do
  let .token r ← eval (args names s (List.replicate n false)) e | none
  return r

variable {s : Schema} {n x i : Nat} {k : Kind}

/-- Two terms may inspect different data and have different source
    types internally. The same input and residual slots force exactly
    the same returned handle. -/
theorem interchange (d : Has (inputs s n) e (.token k) Δ)
    (other : Has (inputs s n) f (.token k) Δ)
    (σ : Assignment) (xs : List Bool) (length : xs.length = n) :
    eval (args σ s xs) f = (pick s n e).map (Val.token ∘ OwnershipPlan.handle σ) := by
  let ys := List.replicate n false
  have env : Fits (inputs s n) (args names s ys) := by
    simpa only [ys,List.length_replicate] using inputs_fit names s ys
  obtain ⟨_,_,chosen,typed,c⟩ := d.sound env
  obtain ⟨_,_,found,kind,b⟩ := other.sound (by rw [← length]; exact inputs_fit σ s xs)
  obtain ⟨r,rfl⟩ := typed.as_token
  obtain ⟨t,rfl⟩ := kind.as_token
  have weight (p : Weight) : p t = p (OwnershipPlan.handle σ r) := by
    have count := b p
    rw [recount p σ s xs ys,recount p σ s xs ys] at count
    exact Nat.add_right_cancel (count.trans (c _).symm)
  have eq : t = OwnershipPlan.handle σ r := by
    simpa [mark] using (weight (mark t)).symm
  rw [found,pick,chosen,eq]
  rfl

theorem select (d : Has (inputs s n) e (.token k) Δ) :
    ∃ (i x : Nat), s[i]? = some (x,k) ∧ pick s n e = some ⟨k,x⟩ ∧
      ∀ (σ : Assignment) (xs : List Bool), xs.length = n → eval (args σ s xs) e = some (.token ⟨k,σ k x⟩) := by
  let ys := List.replicate n false
  have env : Fits (inputs s n) (args names s ys) := by
    simpa only [ys,List.length_replicate] using inputs_fit names s ys
  obtain ⟨_,_,chosen,typed,c⟩ := d.sound env
  cases typed with
  | @token r =>
    obtain ⟨k,x⟩ := r
    have inRow : (x,k) ∈ s := by
      apply Classical.byContradiction
      intro h
      have count := c (mark ⟨k,x⟩)
      rw [absent (Γ := inputs s n) ys h,load] at count
      simp [mark] at count
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp inRow
    have eq : pick s n e = some ⟨k,x⟩ := by rw [pick,chosen]; rfl
    refine ⟨i,x,hit,eq,fun σ xs len => ?_⟩
    rw [interchange d d σ xs len,eq]
    rfl

open SourceType (Transfer Consumer)
open SourceEntry (Inputs Linked Enter Supplies WellFormed Definitions Start)
open Kernel (Interface Gate Port)

theorem argument (hit : s[i]? = some (x,k)) :
    SourceType.Checked rows Ξ δ (SourceType.handles s) (.var i) (SourceType.handle k) := by
  constructor
  · refine .var (by simp [SourceType.handles,List.getElem?_map,hit]) (u := linear) ?_
    cases k <;> rfl
  · intro j _
    change RecursiveFunctions.Usage.mark j i ≠ .shared
    by_cases eq : j = i <;> simp [RecursiveFunctions.Usage.mark,eq]

variable {C A V W : Type} {I : Interface V} {D : Definitions V} {X : Kernel.Context V}
  {g : Gate V W} {ambient : W → Prop} {u : Inputs V W} {Z : Port V}
  {slots : Installed.Slots} {q : Consumer C A V} {session : Option Sequence.Session}

/-- Evaluate the source argument and admit the result at the name
    provided by the owner. This relation has no static selection. -/
def Entered (e : Term) (s : Schema) (u : Inputs V W) (xs : List Bool)
    (q : Consumer C A V) (k : Kind) (a : Start A V W) : Prop :=
  ∃ x, (x,k) ∈ s ∧ eval (args u.owners s xs) e = some (.token ⟨k,u.owners k x⟩) ∧
    Enter s (q.atName k x) u a

private theorem same_slot {xs : List (Nat × Resource)} {a b : Nat × Resource}
    (nd : (xs.map Prod.snd).Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (eq : a.2 = b.2) : a = b := by
  induction xs with
  | nil => cases ha
  | cons c rest ih =>
    obtain ⟨no,ok⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | ta <;> rcases List.mem_cons.mp hb with rfl | tb
    · rfl
    · exact (no (List.mem_map.mpr ⟨_,tb,eq.symm⟩)).elim
    · exact (no (List.mem_map.mpr ⟨_,ta,eq⟩)).elim
    · exact ih ok ta tb

theorem injective (sup : Supplies X s slots u) (hx : (x,k) ∈ s) (hy : (y,k) ∈ s)
    (eq : u.owners k x = u.owners k y) : x = y := by
  have both : ∀ j, (j,k) ∈ s →
      (j, (⟨k,u.owners k j⟩ : Resource)) ∈ u.row s ++ u.frame := by
    intro j mem
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨(j,⟨k,j⟩),?_,rfl⟩
    exact List.mem_map.mpr ⟨(j,k),mem,rfl⟩
  have nd := same_slot sup.unique (both x hx) (both y hy)
  exact congrArg Prod.fst (nd (by simp [eq]))

/-- A checked handle argument can be replaced by a single static
    lookup. Its entry, caller frame and saved session agree on every
    assignment, including when a new assignment changes branches. -/
theorem entry (d : Has (inputs s n) e (.token k) Δ)
    (read : SourceEntry.Reads q.inspect)
    (body : SourceEntry.Derive I ((fun v => ∃ obs, q.encode obs = v)::X) ⟨[],session⟩
      (SourceEntry.surround q.frames q.body) Z)
    (exit : Z.finish.owned = []) (wf : WellFormed I D) (gate : g.Valid I ambient)
    (loans : Lifetime.Loans) :
    ∃ (i x : Nat), s[i]? = some (x,k) ∧ pick s n e = some ⟨k,x⟩ ∧
      ∀ {u : Inputs V W}, Supplies X s slots u → ambient u.clock.world →
        ∀ xs : List Bool, xs.length = n →
        let a := q.enter s u k x i
        (∀ b, Entered e s u xs q k b ↔ b = a) ∧
        a.caller = OwnershipPlan.row u.owners (OwnershipPlan.origins (s.eraseIdx i)) ++ u.frame ∧
        Linked I D g ambient slots loans Z a (SourceEntry.start (q.atName k x) u a) := by
  obtain ⟨i,x,hit,compiled,result⟩ := select d
  have typed : Transfer (fun _ => false) (fun _ => none) []
      I X s session k (.var i) q Z := ⟨argument hit,read,body,exit⟩
  refine ⟨i,x,hit,compiled,?_⟩
  intro u sup world xs len
  obtain ⟨start,_,related⟩ := typed.ready wf sup gate world loans hit
  have hx := List.mem_of_getElem? hit
  refine ⟨fun b => ?_,rfl,related⟩
  constructor
  · rintro ⟨y,hy,run,boot⟩
    have eq : u.owners k x = u.owners k y := by
      simpa only [Option.some.injEq,Val.token.injEq,Resource.mk.injEq,true_and] using
        (result u.owners xs len).symm.trans run
    cases injective sup hx hy eq
    exact (start b).mp boot
  · intro h
    exact ⟨x,hx,result u.owners xs len,(start b).mpr h⟩

#koto_audit formation
#koto_audit At.zero
#koto_audit At.exit
#koto_audit Fits.tail
#koto_audit Reads.sound
#koto_audit Has.sound
#koto_audit inputs_fit
#koto_audit flags_empty
#koto_audit recount
#koto_audit absent
#koto_audit At.as_token
#koto_audit interchange
#koto_audit select
#koto_audit argument
#koto_audit injective
#koto_audit entry

end Koto.SourceData
