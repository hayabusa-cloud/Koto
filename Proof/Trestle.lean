import Proof.Core

/-! A generation holds an immutable sender snapshot until both a terminal
completion and an installation receipt. Published words survive sender
retirement. Sampling reads only the persistent bank. -/
namespace Koto.Trestle

variable {E : Type}

structure Program (E : Type) where
  seed : E → Nat
  inputs : E → List E

inductive Phase
  | idle
  | sent (terminal : Bool)
  | installed (terminal receipt : Bool)
  | retired
  deriving DecidableEq

inductive Kind
  | capture
  | publish
  | result
  | cancel
  | cqe (more : Bool)
  | acknowledge
  | release
  deriving DecidableEq

abbrev Event (E : Type) := E × Kind
abbrev Control (E : Type) := E → Phase

def visible : Phase → Bool
  | .installed .. | .retired => true
  | _ => false

def held : Phase → Bool
  | .sent .. | .installed .. => true
  | _ => false

def next : Phase → Kind → Option Phase
  | .idle, .capture => some (.sent false)
  | .sent t, .publish => some (.installed t false)
  | .sent false, .cqe m => some (.sent (!m))
  | .installed false a, .cqe m => some (.installed (!m) a)
  | .installed t false, .acknowledge => some (.installed t true)
  | .installed true true, .release => some .retired
  | .sent false, .result | .sent false, .cancel => some (.sent false)
  | .installed false a, .result | .installed false a, .cancel => some (.installed false a)
  | _, _ => none

theorem release (s : Phase) :
    (next s .release).isSome = true ↔ s = .installed true true := by
  cases s with
  | installed d a => cases d <;> cases a <;> decide
  | _ => simp [next]

theorem stable {s t : Phase} {k : Kind} (ok : next s k = some t) :
    (visible s = true → visible t = true) ∧
    (held s = true → k ≠ .release → held t = true) ∧
    (s = .retired → False) := by
  cases s with
  | idle | retired => cases k <;> simp [next] at ok <;> simp [← ok,held,visible]
  | sent d => cases d <;> cases k <;> simp [next] at ok <;> simp [← ok,held,visible]
  | installed d a =>
    cases d <;> cases a <;> cases k <;> simp [next] at ok <;> simp [← ok,held,visible]

structure Cell where
  phase : Phase
  frozen : Nat
  bank : Nat

abbrev State (E : Type) := E → Cell

inductive Op (E : Type)
  | permit (e : E) (k : Kind)
  | seed (e : E)
  | read (e : E)
  | merge
  | freeze (e : E)
  | copy (e : E)
  | clear (e : E)

variable (p : Program E)

def gather (slot : E → Nat) : List E → Nat → Nat
  | [],a => a
  | i::is,a => gather slot is (a ||| slot i)

theorem gather_eq (a b : E → Nat) (xs : List E) (same : ∀ i ∈ xs, a i = b i) (w : Nat) :
    gather a xs w = gather b xs w := by
  induction xs generalizing w with
  | nil => rfl
  | cons i is ih =>
    rw [gather,gather,same i List.mem_cons_self]
    exact ih (fun j h => same j (List.mem_cons_of_mem i h)) _

/-- Specification in terms of the earlier publications, without reference
to in-memory slot contents. -/
def Equations (past : E → E → Bool) (word : E → Nat) :=
  ∀ e, word e = gather (fun i => if past i e then word i else 0) (p.inputs e) (p.seed e)

def Cost (e : E) : Kind → Nat
  | .capture => 3 + 2 * (p.inputs e).length
  | .publish | .release => 2
  | _ => 1

def direct (e : E) (k : Kind) : List (Op E) :=
  .permit e k :: match k with
    | .capture => .seed e :: ((p.inputs e).flatMap fun i => [.read i,.merge]) ++ [.freeze e]
    | .publish => [.copy e]
    | .release => [.clear e]
    | _ => []

theorem counted (e : E) (k : Kind) : (direct p e k).length = Cost p e k := by
  have len (xs : List E) :
      (xs.flatMap fun i => [Op.read i,.merge]).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,
        List.length_nil,ih]; omega
  cases k <;> simp [Cost,direct,len] <;> omega

def encode (word : E → Nat) (s : Control E) : State E := fun i =>
  ⟨s i,if held (s i) then word i else 0,if visible (s i) then word i else 0⟩

variable [DecidableEq E]

def put {A : Type} (s : E → A) (e : E) (a : A) : E → A := fun i => if i = e then a else s i

def update (s : State E) (e : E) (k : Kind) (t : Phase) : Cell :=
  let c := s e
  match k with
  | .capture => ⟨t,gather (fun i => (s i).bank) (p.inputs e) (p.seed e),c.bank⟩
  | .publish => ⟨t,c.frozen,c.frozen⟩
  | .release => ⟨t,0,c.bank⟩
  | _ => ⟨t,c.frozen,c.bank⟩

def step (s : State E) (a : Event E) : Option (State E × List (Op E)) := do
  let t ← next (s a.1).phase a.2
  return (put s a.1 (update p s a.1 a.2 t),direct p a.1 a.2)

def run (s : State E) : List (Event E) → Option (State E × List (Op E))
  | [] => some (s,[])
  | a::as => do
    let (r,x) ← step p s a
    let (t,y) ← run r as
    return (t,x++y)

def Cut (past : E → E → Bool) (s : Control E) (e : E) (k : Kind) :=
  k = .capture → ∀ i ∈ p.inputs e, visible (s i) = past i e

inductive Trace (past : E → E → Bool) : Control E → List (Event E) → Control E → Prop
  | nil {s} : Trace past s [] s
  | cons {s t e k r as} : next (s e) k = some r → Cut p past s e k →
      Trace past (put s e r) as t → Trace past s ((e,k)::as) t

omit [DecidableEq E] in
theorem cell {s : Control E} {e k t} {past : E → E → Bool} {word : E → Nat}
    (eq : Equations p past word) (ok : next (s e) k = some t) (cut : Cut p past s e k) :
    update p (encode word s) e k t =
      ⟨t,if held t then word e else 0,if visible t then word e else 0⟩ := by
  have value (cap : k = .capture) :
      gather (fun i => (encode word s i).bank) (p.inputs e) (p.seed e) = word e := by
    refine Eq.trans (gather_eq _ _ _ ?_ _) (eq e).symm
    intro i hi
    simp [encode,cut cap i hi]
  cases k with
  | capture =>
    have v := value rfl
    unfold update
    simp only [v]
    cases h : s e <;> simp [h,next] at ok <;> simp [encode,h,← ok,held,visible]
  | _ =>
    clear value cut
    cases h : s e with
    | idle | retired => simp [h,next] at ok
    | sent d => cases d <;> simp [h,next] at ok <;> simp [update,encode,h,← ok,held,visible]
    | installed d a =>
      cases d <;> cases a <;> simp [h,next] at ok <;> simp [update,encode,h,← ok,held,visible]

theorem lower {s : Control E} {e k t} {past : E → E → Bool} {word : E → Nat}
    (eq : Equations p past word) (ok : next (s e) k = some t) (cut : Cut p past s e k) :
    step p (encode word s) (e,k) = some (encode word (put s e t),direct p e k) := by
  have same : put (encode word s) e (update p (encode word s) e k t) =
      encode word (put s e t) := by
    funext i
    rw [cell p eq ok cut]
    by_cases h : i = e <;> simp [put,encode,h]
  change (do
    let r ← next (s e) k
    return (put (encode word s) e (update p (encode word s) e k r),direct p e k)) = _
  rw [ok]
  exact congrArg (fun st => some (st,direct p e k)) same

def ops (as : List (Event E)) := as.flatMap fun a => direct p a.1 a.2

theorem execution {s t : Control E} {as} {past : E → E → Bool} {word : E → Nat}
    (eq : Equations p past word) (trace : Trace p past s as t) :
    run p (encode word s) as = some (encode word t,ops p as) := by
  induction trace with
  | nil => rfl
  | cons ok cut _ ih =>
    simp [run,lower p eq ok cut,ih]
    rfl

omit [DecidableEq E] in
theorem price (as : List (Event E)) :
    (ops p as).length = (as.map (fun a => Cost p a.1 a.2)).sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    unfold ops at *
    simp only [List.flatMap_cons,List.length_append,counted,ih,List.map_cons,List.sum_cons]

theorem resume (s : State E) (xs ys : List (Event E)) :
    run p s (xs ++ ys) = (do
      let (r,a) ← run p s xs
      let (t,b) ← run p r ys
      return (t,a++b)) := by
  induction xs generalizing s with
  | nil => cases h : run p s ys <;> simp [run,h]
  | cons a as ih =>
    cases h : step p s a with
    | none => simp [run,h]
    | some r =>
      obtain ⟨t,c⟩ := r
      cases g : run p t as with
      | none => simp [run,h,ih,g]
      | some pair =>
        obtain ⟨u,d⟩ := pair
        cases e : run p u ys <;> simp [run,h,ih,g,e]

def finished : Phase → Bool
  | .sent t | .installed t _ => t
  | .retired => true
  | _ => false

def received : Phase → Bool
  | .installed _ a => a
  | .retired => true
  | _ => false

omit [DecidableEq E] in
theorem origin {a b k} (ok : next a k = some b) :
    (finished b = true → finished a = true ∨ k = .cqe false) ∧
    (received b = true → received a = true ∨ k = .acknowledge) := by
  cases a with
  | idle | retired => cases k <;> simp [next] at ok <;> simp [← ok,finished,received]
  | sent d => cases d <;> cases k <;> simp [next] at ok <;> simp [← ok,finished,received]
  | installed d r =>
    cases d <;> cases r <;> cases k <;> simp [next] at ok <;> simp [← ok,finished,received]

theorem evidence {s t : Control E} {as} {past : E → E → Bool}
    (trace : Trace p past s as t) (i : E) :
    (finished (t i) = true → finished (s i) = true ∨ (i,.cqe false) ∈ as) ∧
    (received (t i) = true → received (s i) = true ∨ (i,.acknowledge) ∈ as) := by
  induction trace with
  | nil => simp
  | @cons s t e k r as ok _ _ ih =>
    have h := origin ok
    by_cases eq : i = e
    · subst e
      simp only [put,ite_true] at ih
      simp only [List.mem_cons,Prod.mk.injEq,true_and]
      grind
    · simp [put,eq] at ih
      simpa [eq] using ih

theorem retirement {t : Control E} {as} {past : E → E → Bool}
    (trace : Trace p past (fun _ => .idle) as t) {i : E} (out : t i = .retired) :
    (i,.cqe false) ∈ as ∧ (i,.acknowledge) ∈ as := by
  have h := evidence p trace i
  simpa [out,finished,received] using h

/-! Two scratch registers suffice. The interpreter takes pre-bound seeds,
memory and a flat instruction stream. It has no access to input lists,
logical dates, control traces or a table of previously executed events. -/
def machine (seed : E → Nat) (s : State E) (acc tmp : Nat) :
    List (Op E) → Option (State E)
  | [] => some s
  | .permit i k :: tail => do
      let t ← next (s i).phase k
      machine seed (put s i {s i with phase := t}) acc tmp tail
  | .seed i :: tail => machine seed s (seed i) tmp tail
  | .read i :: tail => machine seed s acc (s i).bank tail
  | .merge :: tail => machine seed s (acc ||| tmp) tmp tail
  | .freeze i :: tail => machine seed (put s i {s i with frozen := acc}) acc tmp tail
  | .copy i :: tail => machine seed (put s i {s i with bank := (s i).frozen}) acc tmp tail
  | .clear i :: tail => machine seed (put s i {s i with frozen := 0}) acc tmp tail

theorem reads (s : State E) (i : E) (xs : List E) (acc tmp : Nat) (tail : List (Op E)) :
    ∃ a b, machine p.seed s acc tmp
        ((xs.flatMap fun j => [.read j,.merge]) ++ .freeze i :: tail) =
      machine p.seed
        (put s i {s i with frozen := gather (fun j => (s j).bank) xs acc}) a b tail := by
  induction xs generalizing acc tmp with
  | nil => exact ⟨_,_,rfl⟩
  | cons j js ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,machine,gather]
    exact ih _ _

theorem overwrite (s : State E) (i : E) (a b : Cell) : put (put s i a) i b = put s i b := by
  funext j
  by_cases h : j = i <;> simp [put,h]

theorem block (s : State E) (i : E) (k : Kind) (acc tmp : Nat) (tail : List (Op E)) :
    ∃ a b, machine p.seed s acc tmp (direct p i k ++ tail) =
      (step p s (i,k)).bind (fun r => machine p.seed r.1 a b tail) := by
  cases h : next (s i).phase k with
  | none => exact ⟨0,0,by simp [direct,machine,h,step]⟩
  | some t =>
    let u := put s i {s i with phase := t}
    have atI : u i = {s i with phase := t} := by simp [u,put]
    have banks : (fun j => (u j).bank) = fun j => (s j).bank := by
      funext j
      by_cases eq : j = i <;> simp [u,put,eq]
    cases k with
    | capture =>
      obtain ⟨a,b,eq⟩ := reads p u i (p.inputs i) (p.seed i) tmp tail
      rw [atI,banks] at eq
      unfold u at eq
      rw [overwrite] at eq
      exact ⟨a,b,by simpa [direct,machine,step,h,update] using eq⟩
    | publish | release =>
      have atI' : put s i {s i with phase := t} i = _ := atI
      exact ⟨acc,tmp,by simp [direct,machine,step,h,atI',overwrite,update]⟩
    | _ => exact ⟨acc,tmp,by simp [direct,machine,step,h,update]⟩

/-- Success, refusal and all memory effects agree for arbitrary code
generated from events, including malformed histories. -/
theorem erasure (s : State E) (as : List (Event E)) (acc tmp : Nat) :
    machine p.seed s acc tmp (ops p as) = (run p s as).map Prod.fst := by
  induction as generalizing s acc tmp with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨i,k⟩ := a
    obtain ⟨u,v,h⟩ := block p s i k acc tmp (ops p as)
    rw [show ops p ((i,k)::as) = direct p i k ++ ops p as from rfl,h]
    cases e : step p s (i,k) with
    | none => simp [run,e]
    | some r =>
      obtain ⟨t,code⟩ := r
      simp only [run,e,Option.bind_some,ih]
      cases hr : run p t as <;> simp [hr]

theorem compiled {s t : Control E} {as} {past : E → E → Bool} {word : E → Nat}
    (eq : Equations p past word) (trace : Trace p past s as t) (acc tmp : Nat) :
    machine p.seed (encode word s) acc tmp (ops p as) = some (encode word t) ∧
      (ops p as).length = (as.map (fun a => Cost p a.1 a.2)).sum := by
  rw [erasure,execution p eq trace]
  exact ⟨rfl,price p as⟩

end Koto.Trestle
