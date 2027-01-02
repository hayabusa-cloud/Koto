import Proof.SymbolicReduction
import Proof.SourceReduction

/-! Normalization between recursive calls. Impredicative instantiation
    need not decrease the size of the type or of the expression. -/
namespace Koto.RecursiveFunctions.Finite

/-- Precisely the evaluation contexts that charge one unfolding. -/
inductive Unfold : Term → Term → Prop where
  | call : Value v → Unfold (.app (.recFun e) v)
      (e.sub (Term.push v (Term.push (.recFun e) Term.var)))
  | fn : Unfold f g → Unfold (.app f x) (.app g x)
  | arg : Value f → Unfold x y → Unfold (.app f x) (.app f y)
  | typeFn : Unfold f g → Unfold (.inst f) (.inst g)

theorem Unfold.step (u : Unfold e y) : Step e y := by
  induction u <;> constructor <;> assumption

abbrev Predicate := Term → Prop
abbrev Env := Nat → Predicate

/-- A finite reduction either produces a related value or reaches a
    recursive call. No reduction below a binder is required. -/
inductive Segment (R : Predicate) : Term → Prop where
  | ret : Value v → R v → Segment R v
  | call : Unfold e y → Segment R e
  | step : Step e x → Segment R x → Segment R e

def extend (R : Predicate) (ρ : Env) : Env
  | 0 => R
  | i+1 => ρ i

def interp : Ty → Env → Predicate
  | .var i, ρ => ρ i
  | .unit, _ => fun v => v = .unit
  | .arr a b, ρ => fun f => ∀ x, Value x → interp a ρ x → Segment (interp b ρ) (.app f x)
  | .all b, ρ => fun f => ∀ R, Segment (interp b (extend R ρ)) (.inst f)

theorem rename (t : Ty) (r : Nat → Nat) (ρ : Env) :
    interp (t.rename r) ρ = interp t (ρ ∘ r) := by
  induction t generalizing r ρ with
  | var | unit => rfl
  | arr a b ha hb => simp only [Ty.rename, interp, ha, hb]
  | all b ih =>
    have lift (R : Predicate) : extend R ρ ∘ under r = extend R (ρ ∘ r) := by
      funext i; cases i <;> rfl
    simp only [Ty.rename, interp, ih, lift]

theorem substitute (t : Ty) (σ : Nat → Ty) (ρ : Env) :
    interp (t.sub σ) ρ = interp t (fun i => interp (σ i) ρ) := by
  induction t generalizing σ ρ with
  | var | unit => rfl
  | arr a b ha hb => simp only [Ty.sub, interp, ha, hb]
  | all b ih =>
    have lift (R : Predicate) : (fun i => interp (Ty.liftSub σ i) (extend R ρ)) =
        extend R (fun i => interp (σ i) ρ) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact rename _ _ _
    simp only [Ty.sub, interp, ih, lift]

theorem inst (b a : Ty) (ρ : Env) :
    interp (Ty.inst b a) ρ = interp b (extend (interp a ρ) ρ) := by
  rw [Ty.inst, substitute]
  congr 1
  funext i; cases i <;> rfl

theorem Segment.app (fn : Segment (interp (.arr a b) ρ) f)
    (arg : Segment (interp a ρ) x) : Segment (interp b ρ) (.app f x) := by
  induction fn with
  | call u => exact .call (.fn u)
  | step s _ ih => exact .step (.fn s) ih
  | ret val good =>
    induction arg with
    | call u => exact .call (.arg val u)
    | step s _ ih => exact .step (.arg val s) ih
    | ret v h => exact good _ v h

theorem Segment.inst (fn : Segment (interp (.all b) ρ) f) (a : Ty) :
    Segment (interp (Ty.inst b a) ρ) (.inst f) := by
  rw [Finite.inst]
  induction fn with
  | call u => exact .call (.typeFn u)
  | step s _ ih => exact .step (.typeFn s) ih
  | ret _ good => exact good _

theorem fundamental (d : Typed Γ e t) (ρ : Env) (s : Nat → Term)
    (values : ∀ i, Value (s i))
    (models : ∀ i a, Γ[i]? = some a → interp a ρ (s i)) :
    Segment (interp t ρ) (e.sub s) := by
  induction d generalizing ρ s with
  | var h => exact .ret (values _) (models _ _ h)
  | unit => exact .ret .unit rfl
  | app _ _ left right => exact (left ρ s values models).app (right ρ s values models)
  | inst _ a ih => exact (ih ρ s values models).inst a
  | recFun => exact .ret .recFun fun _ v _ => .call (.call v)
  | @lam a Γ e b _ ih =>
    refine .ret .lam (fun x v h => .step (.beta v) ?_)
    rw [Usage.open_one]
    apply ih
    · intro i; cases i with
      | zero => exact v
      | succ i => exact values i
    · intro i t eq
      cases i with
      | zero => cases eq; exact h
      | succ i => exact models i t eq
  | tabs val _ ih =>
    refine .ret (.tabs (val.sub values)) fun R => .step (.typeBeta (val.sub values)) ?_
    apply ih _ _ values
    intro i a hit
    rw [shift, List.getElem?_map] at hit
    obtain ⟨t, lookup, rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [rename]
    exact models i t lookup

theorem closed (d : Typed [] e t) : Segment (interp t (fun _ _ => True)) e := by
  have h := fundamental d (fun _ _ => True) Term.var (fun _ => .var) (by simp)
  rwa [Usage.sub_id] at h

end Koto.RecursiveFunctions.Finite

namespace Koto.SourceEntry.Finite

open Kernel
variable {V : Type} {I : Interface V} {D : Definitions V}

/-- Charge reusable code at its references. A one-shot clause only pays
    for the saved stack once, even if both arms mention it. -/
structure Prices where
  signal : Op → Nat
  handler : Nat → Nat
  method : Nat → Nat

def weight (r : Prices) : Body V → Nat
  | .pure .. | .action .. => 0
  | .eval .. => 1
  | .letIn _ _ p | .map p _ _ => weight r p + 1
  | .bind p q | .thenDo p q => weight r p + weight r q + 1
  | .branch _ _ p q => max (weight r p) (weight r q) + 1
  | .perform o _ => r.signal o
  | .handle h p => weight r p + r.handler h
  | .call i _ => r.method i

def charge (r : Prices) : ClauseBody V → Nat
  | .stop p => weight r p
  | .resume _ q => weight r q + 1
  | .bind p q => weight r p + charge r q + 1
  | .branch _ _ p q => max (charge r p) (charge r q) + 1

theorem sub (r : Prices) (p : Body V) (σ) : weight r (p.sub σ) = weight r p := by
  induction p generalizing σ <;> simp_all [Body.sub, weight]

def frames (r : Prices) : List (Wrapper V) → Nat
  | [] => 0
  | .bind q :: ks => frames r ks + weight r q + 1
  | .handle h :: ks => frames r ks + r.handler h

theorem around (r : Prices) (ks : List (Wrapper V)) (p : Body V) :
    weight r (surround ks p) = weight r p + frames r ks := by
  induction ks with
  | nil => rfl
  | cons k _ ih => cases k <;> simp only [frames, surround, weight, ih] <;> omega

theorem seen (r : Prices) (cut : Seen I D p (.question o v) ks) :
    weight r p = r.signal o + frames r ks := by
  generalize eq : Signal.question o v = e at cut
  induction cut <;> cases eq <;> simp_all [weight, frames, sub, Nat.add_assoc]

theorem plug (r : Prices) (ks : List (Wrapper V)) (c : ClauseBody V) (σ A) :
    weight r (fill A ks (c.sub σ)) ≤ frames r ks + charge r c := by
  induction c generalizing σ <;> simp only [ClauseBody.sub, fill, weight, sub, around, charge]
  case stop => omega
  case resume => omega
  case bind ih => have := ih (under σ); omega
  case branch ih jh => have := ih σ; have := jh σ; omega

/-- Only reached references with insufficient static credit and pure
    recursive applications need the dynamic unfolding budget. Named
    handlers can re-enter their own code, even without a method call. -/
inductive Unroll (r : Prices) (I : Interface V) (D : Definitions V) : Body V → Body V → Prop where
  | call : a.read = some v → r.method i ≤ weight r (D.method i) →
      Unroll r I D (.call i a) ((D.method i).sub (single v))
  | eval : xs.close e = some z → RecursiveFunctions.Finite.Unfold z y →
      Unroll r I D (.eval e xs τ) (.eval y .nil τ)
  | finish : a.read = some v →
      r.handler h ≤ weight r ((D.boundary h).ret (I.region h).outside.result) →
      Unroll r I D (.handle h (.pure a A))
        (((D.boundary h).ret (I.region h).outside.result).sub (single v))
  | capture : Seen I D p (.question o v) ks → lookup I D h o = some (m,c) →
      r.signal o ≤ charge r c →
      Unroll r I D (.handle h p)
        (fill (I.answer o) (reinstall m h ks) (c.sub (single v)))
  | bind : Unroll r I D p p' → Unroll r I D (.bind p q) (.bind p' q)
  | map : Unroll r I D p p' → Unroll r I D (.map p f A) (.map p' f A)
  | thenDo : Unroll r I D p p' → Unroll r I D (.thenDo p q) (.thenDo p' q)
  | handle : Unroll r I D p p' → Unroll r I D (.handle h p) (.handle h p')

theorem Unroll.contract (u : Unroll r I D p q) : Contract I D p q := by
  induction u with
  | call h _ => exact .call h
  | eval h s => exact .eval h s.step
  | finish h _ => exact .finish h
  | capture cut hit _ => exact .capture cut hit
  | bind _ ih => exact .bind ih
  | map _ ih => exact .map ih
  | thenDo _ ih => exact .thenDo ih
  | handle _ ih => exact .handle ih

/-- Count marked calls in a prefix. Allowing an ordinary step to leave a
    call unmarked is harmless because the bound quantifies over all paths. -/
inductive Path (r : Prices) (I : Interface V) (D : Definitions V) : Body V → Nat → Body V → Prop where
  | nil : Path r I D p 0 p
  | step : Contract I D p q → Path r I D q n z → Path r I D p n z
  | mark : Unroll r I D p q → Path r I D q n z → Path r I D p (n+1) z

theorem Path.append (a : Path r I D p n q) (b : Path r I D q k z) :
    Path r I D p (n+k) z := by
  induction a with
  | nil => simpa using b
  | step s _ ih => exact .step s (ih b)
  | mark s _ ih => rw [Nat.succ_add]; exact .mark s (ih b)

theorem Path.lift (a : Path r I D p n q) (f : Body V → Body V)
    (step : ∀ {x y}, Contract I D x y → Contract I D (f x) (f y))
    (mark : ∀ {x y}, Unroll r I D x y → Unroll r I D (f x) (f y)) :
    Path r I D (f p) n (f q) := by
  induction a with
  | nil => exact .nil
  | step s _ ih => exact .step (step s) ih
  | mark s _ ih => exact .mark (mark s) ih

theorem Path.preserves (wf : WellFormed I D) (a : Path r I D p n q)
    (d : AtPort I [] s p X) : AtPort I [] s q X := by
  induction a with
  | nil => exact d
  | step h _ ih =>
    obtain ⟨_,t,row⟩ := d
    exact ih ((h.preserves wf t).widen row)
  | mark u _ ih =>
    obtain ⟨_,t,row⟩ := d
    exact ih ((u.contract.preserves wf t).widen row)

def Descends (r : Prices) (I : Interface V) (D : Definitions V) (p : Body V) :=
  ∃ q n, Path r I D p n q ∧ (0 < n ∨ weight r q < weight r p)

theorem eval (r : Prices) (I : Interface V) (D : Definitions V)
    (seg : RecursiveFunctions.Finite.Segment R z)
    (eq : xs.close e = some z) (τ) : Descends r I D (.eval e xs τ) := by
  induction seg generalizing xs e with
  | ret val _ => exact ⟨_,_,.step (.result eq val) .nil, .inr (by simp [weight])⟩
  | call u => exact ⟨_,_,.mark (.eval eq u) .nil, .inl (by decide)⟩
  | step step _ ih =>
    obtain ⟨_,_,path,small⟩ := ih (xs := .nil) rfl
    exact ⟨_,_,.step (.eval eq step) path,small⟩

theorem descends (r : Prices) (step : Contract I D p q)
    (d : Derive I [] s p X) : Descends r I D p := by
  induction step generalizing s X with
  | letIn a => exact ⟨_,_,.step (.letIn a) .nil, .inr (by simp [weight, sub])⟩
  | branch a =>
    refine ⟨_,_,.step (.branch a) .nil, .inr ?_⟩
    split <;> simp only [weight] <;> omega
  | pureBind a => exact ⟨_,_,.step (.pureBind a) .nil, .inr (by simp [weight, sub])⟩
  | pureMap a => exact ⟨_,_,.step (.pureMap a) .nil, .inr (by simp [weight])⟩
  | pureThen a => exact ⟨_,_,.step (.pureThen a) .nil, .inr (by simp [weight])⟩
  | @call _ i _ a =>
    by_cases h : weight r (D.method i) < r.method i
    · exact ⟨_,_,.step (.call a) .nil, .inr (by simpa only [sub, weight] using h)⟩
    · exact ⟨_,_,.mark (.call a (Nat.le_of_not_gt h)) .nil, .inl (by decide)⟩
  | eval _ _ =>
    cases d with
    | eval ty args =>
      obtain ⟨_,eq,typed⟩ := args.closed ty
      exact eval r I D (RecursiveFunctions.Finite.closed typed) eq _
  | result a v => exact ⟨_,_,.step (.result a v) .nil, .inr (by simp [weight])⟩
  | @finish _ h _ _ a =>
    by_cases small : weight r ((D.boundary h).ret (I.region h).outside.result) < r.handler h
    · exact ⟨_,_,.step (.finish a) .nil, .inr (by simpa [weight,sub] using small)⟩
    · exact ⟨_,_,.mark (.finish a (Nat.le_of_not_gt small)) .nil, .inl (by decide)⟩
  | @capture _ o _ ks h m c cut hit =>
    by_cases small : charge r c < r.signal o
    · refine ⟨_,_,.step (.capture cut hit) .nil, .inr ?_⟩
      apply Nat.lt_of_le_of_lt (plug _ _ _ _ _)
      rw [weight, seen r cut]
      cases m <;> simp [reinstall, Depth.select, frames] <;> omega
    · exact ⟨_,_,.mark (.capture cut hit (Nat.le_of_not_gt small)) .nil, .inl (by decide)⟩
  | bind _ ih =>
    cases d with
    | bind a _ =>
      obtain ⟨_,_,path,small⟩ := ih a
      exact ⟨_,_,path.lift (.bind · _) .bind .bind, by simp only [weight]; omega⟩
  | map _ ih =>
    cases d with
    | map a _ =>
      obtain ⟨_,_,path,small⟩ := ih a
      exact ⟨_,_,path.lift (.map · _ _) .map .map, by simp only [weight]; omega⟩
  | thenDo _ ih =>
    cases d with
    | thenDo a _ =>
      obtain ⟨_,_,path,small⟩ := ih a
      exact ⟨_,_,path.lift (.thenDo · _) .thenDo .thenDo, by simp only [weight]; omega⟩
  | handle _ ih =>
    cases d with
    | handle a _ _ _ =>
      obtain ⟨_,_,path,small⟩ := ih a
      exact ⟨_,_,path.lift (.handle _) .handle .handle, by simp only [weight]; omega⟩

/-- A normal form is either a value or a signal at its first unhandled
    boundary. A permitted I/O reply starts a different reduction. -/
inductive Normal (I : Interface V) (D : Definitions V) : Body V → Prop where
  | done : a.read = some v → Normal I D (.pure a A)
  | signal : Seen I D p e ks → Normal I D p

def Bound (r : Prices) (I : Interface V) (D : Definitions V) (p : Body V) (limit : Nat) :=
  ∀ {q n}, Path r I D p n q → n ≤ limit

/-- Give each reached unfolding an origin. A compiler may need to
    retain occurrence tags on source definitions to supply this map. -/
abbrev Origin (r : Prices) (I : Interface V) (D : Definitions V) (start : Body V) (m : Nat) :=
  ∀ {p q k}, Path r I D start k p → Unroll r I D p q → Fin m

def tick (i : Nat) (counts : Nat → Nat) (j : Nat) :=
  counts j + if j = i then 1 else 0

inductive Counts (tag : Origin r I D start m) : Body V → (Nat → Nat) → Body V → Prop where
  | nil : Counts tag p (fun _ => 0) p
  | step : Contract I D p q → Counts tag q f z → Counts tag p f z
  | mark : (pre : Path r I D start k p) → (u : Unroll r I D p q) →
      Counts tag q f z → Counts tag p (tick (tag pre u) f) z

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

private theorem counted (f : Nat → Nat) (i m : Nat) :
    total m (tick i f) = total m f + if i < m then 1 else 0 := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [total, total, ih, tick]; split <;> split <;> split <;> omega

theorem count_path (tag : Origin r I D start m) (pre : Path r I D start k p)
    (path : Path r I D p n q) :
    ∃ f, Counts tag p f q ∧ total m f = n := by
  induction path generalizing k with
  | nil =>
    refine ⟨_,.nil,?_⟩
    suffices ∀ k, total k (fun _ => 0) = 0 from this _
    intro k
    induction k <;> simp_all [total]
  | step s _ ih =>
    obtain ⟨_,h,eq⟩ := ih (pre.append (.step s .nil))
    exact ⟨_,.step s h,eq⟩
  | mark u _ ih =>
    obtain ⟨_,h,eq⟩ := ih (pre.append (.mark u .nil))
    exact ⟨_,.mark pre u h,by rw [counted,ite_eq_left (tag pre u).isLt,eq]⟩

theorem site_bound (tag : Origin r I D p m)
    (perSite : ∀ {f q}, Counts tag p f q → ∀ i : Fin m, f i ≤ cap) :
    Bound r I D p (m * cap) := by
  intro q n path
  obtain ⟨f,h,rfl⟩ := count_path tag .nil path
  suffices ∀ k, k ≤ m → total k f ≤ k * cap from this m (Nat.le_refl _)
  intro k
  induction k with
  | zero => simp [total]
  | succ k ih =>
    intro le
    have top : f k ≤ cap := perSite h ⟨k,le⟩
    rw [total, Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) top

theorem normalize (wf : WellFormed I D) (d : AtPort I [] s p X)
    (finite : Bound r I D p limit) :
    ∃ q n, Path r I D p n q ∧ Normal I D q ∧ AtPort I [] s q X := by
  obtain ⟨_,typed,row⟩ := d
  cases progress D typed with
  | done h => exact ⟨_,_,.nil,.done h,_,typed,row⟩
  | signal h => exact ⟨_,_,.nil,.signal h,_,typed,row⟩
  | step step =>
    obtain ⟨q,n,path,small⟩ := descends r step typed
    have enough := finite path
    have rest : Bound r I D q (limit - n) := by
      intro z m suffix
      have := finite (path.append suffix)
      omega
    obtain ⟨_,_,tail,nf,port⟩ := normalize wf (path.preserves wf ⟨_,typed,row⟩) rest
    exact ⟨_,_,path.append tail,nf,port⟩
termination_by (limit, weight r p)
decreasing_by
  by_cases zero : n = 0
  · rw [zero, Nat.sub_zero]; apply Prod.Lex.right; omega
  · apply Prod.Lex.left; omega

theorem after_closing (wf : WellFormed I D)
    (d : Derive I Γ s p X) (env : Assign Γ [] σ)
    (finite : Bound r I D (p.sub σ) limit) :
    ∃ q n, Path r I D (p.sub σ) n q ∧ Normal I D q ∧ AtPort I [] s q X :=
  normalize wf (d.sub env).atPort finite

end Koto.SourceEntry.Finite

/-! A table of named definitions may be cyclic. Returning from this
    handler installs precisely the same handler on the same value. -/
namespace Koto.SourceEntry.Finite.Cycle
open Kernel

def one : SortOf Unit := fun _ => True
def port : Port Unit := ⟨empty,one,⟨[],none⟩⟩
def signature : Interface Unit where
  input _ := one
  answer _ := one
  fn _ := ⟨one,port.finish,empty,one,port.finish⟩
  region _ := ⟨port,port⟩
  eval _ := one
  reply _ := one

def loop : Body Unit := .handle 0 (.pure (.lit ()) one)
def defs : Definitions Unit where
  method _ := .pure (.lit ()) one
  boundary _ := .handler .deep loop (fun _ => none)
  pureValue _ := ()
  reply _ _ := ()

theorem typed (Γ) : AtPort signature Γ port.finish loop port :=
  ⟨empty,.handle (.pure (.lit trivial)) (.refl _) rfl rfl,.refl _⟩

theorem checked : WellFormed signature defs where
  method _ := ⟨empty,.pure (.lit trivial),.refl _⟩
  boundary _ := .handler .deep loop (fun _ => none) (typed _)
    (fun _ _ h _ => False.elim h) (fun _ _ _ h _ => False.elim h)
  pureValue _ _ _ _ := trivial
  reply _ _ := trivial

theorem reentry (r : Prices) : Unroll r signature defs loop loop :=
  .finish (v := ()) rfl (by simp [defs,Boundary.ret,loop,weight])

theorem unbounded (r : Prices) (n : Nat) : Path r signature defs loop n loop := by
  induction n with
  | zero => exact .nil
  | succ _ ih => exact .mark (reentry r) ih

theorem fixed (s : Contract signature defs loop q) : q = loop := by
  cases s with
  | finish => rfl
  | capture seen _ => cases seen
  | handle step => cases step

theorem no_exit (h : Path r signature defs loop n q) : ¬ Normal signature defs q := by
  have stuck : ¬ Normal signature defs loop := by
    intro norm
    cases norm with
    | signal cut => cases cut with | handle inner _ => cases inner
  generalize eq : loop = p at h
  induction h with
  | nil => exact eq ▸ stuck
  | step s _ ih => subst_vars; exact ih (fixed s).symm
  | mark u _ ih => subst_vars; exact ih (fixed u.contract).symm

end Koto.SourceEntry.Finite.Cycle
