import SextantResponse
import SextantClasses

namespace Koto.Sextant

/-- The schedule is public. A leaf returns all jointly computed outputs. -/
inductive Tree (Q V : Type) (r : Nat) : Nat → Type where
  | stop (v : V) : Tree Q V r 0
  | ask {n : Nat} (q : Q) (k : Fin r → Tree Q V r n) : Tree Q V r (n+1)

namespace Tree
variable {Q V : Type} {r n s : Nat}

def run : {n : Nat} → Tree Q V r n → Response Q (Fin r) → V
  | _, .stop v, _ => v
  | _, .ask q k, t => run (k (t [] q)) (rest t q)

def query : Tree Q V r (n+1) → Q
  | .ask q _ => q

def next : Tree Q V r (n+1) → Fin r → Tree Q V r n
  | .ask _ k => k

def finish : Tree Q V r 0 → V
  | .stop v => v

def suffix (p : Tree Q V r (n+1)) (i : Fin r) := run (p.next i)

theorem residual {p v : Tree Q V r (n+1)} (h : run p = run v) :
    suffix p = suffix v := by
  cases p
  cases v
  funext i t
  exact congrFun h (graft (fun _ => i) (fun _ => t))

theorem link {p v : Tree Q V r (n+1)} (h : p.query = v.query)
    (k : suffix p = suffix v) : run p = run v := by
  cases p with | ask q f =>
    cases v with | ask a g =>
      change q = a at h
      subst a
      exact funext fun t => congrFun (congrFun k (t [] q)) (rest t q)

def Apart (p v : Tree Q V r n) := ∀ t u, run p t = run v u

theorem independent {a b : Q} {f g : Fin r → Tree Q V r n} :
    Apart (.ask a f) (.ask b g) ↔ ∀ i j, Apart (f i) (g j) :=
  ⟨fun h i j t u => h (graft (fun _ => i) (fun _ => t)) (graft (fun _ => j) (fun _ => u)),
    fun h t u => h (t [] a) (u [] b) (rest t a) (rest u b)⟩

theorem fork {a b : Q} {f g : Fin r → Tree Q V r n} (ne : a ≠ b) :
    run (.ask a f) = run (.ask b g) ↔ Apart (.ask a f) (.ask b g) := by
  classical
  refine ⟨fun h => independent.mpr ?_,fun k => funext fun t => k t t⟩
  intro i j t u
  let m := fun q => if q = a then i else j
  let k := fun q => if q = a then t else u
  have z := congrFun h (graft m k)
  change run (f (m a)) (k a) = run (g (m b)) (k b) at z
  simpa [m,k,Ne.symm ne] using z

variable [NeZero r] [DecidableEq V]

def cross : {n : Nat} → Tree Q V r n → Tree Q V r n → Bool
  | _, .stop a, .stop b => decide (a = b)
  | _, .ask _ f, .ask _ g =>
    (List.finRange r).all fun i => (List.finRange r).all fun j => cross (f i) (g j)

theorem crossIff (p v : Tree Q V r n) : cross p v = true ↔ Apart p v := by
  induction p with
  | stop a =>
    cases v with | stop b =>
      let t : Response Q (Fin r) := fun _ _ => 0
      simp only [cross,decide_eq_true_eq]
      exact ⟨fun h _ _ => h,fun h => h t t⟩
  | ask a f ih =>
    cases v
    simp only [cross,List.all_eq_true,List.mem_finRange,forall_const,independent,ih]

variable [DecidableEq Q]

def agrees : {n : Nat} → Tree Q V r n → Tree Q V r n → Bool
  | _, .stop a, .stop b => decide (a = b)
  | _, .ask a f, .ask b g =>
    if a = b then (List.finRange r).all fun i => agrees (f i) (g i)
    else cross (.ask a f) (.ask b g)

theorem agreesIff (p v : Tree Q V r n) : agrees p v = true ↔ run p = run v := by
  induction p with
  | stop a =>
    cases v with | stop b =>
      simp only [agrees,decide_eq_true_eq]
      exact ⟨fun h => funext fun _ => h,fun h => congrFun h (fun _ _ => 0)⟩
  | ask a f ih =>
    cases v with | ask b g =>
      rw [agrees]
      split
      · rename_i e
        simp only [List.all_eq_true,List.mem_finRange,forall_const,ih]
        exact ⟨fun h => link e (funext h),fun h i => congrFun (residual h) i⟩
      · rename_i ne
        exact (crossIff _ _).trans (fork ne).symm

def compareSuffix (p : Fin s → Tree Q V r (n+1)) : Comparison (fun i => suffix (p i)) where
  test i j := (List.finRange r).all fun a => agrees ((p i).next a) ((p j).next a)
  correct i j := by
    simp only [List.all_eq_true,List.mem_finRange,forall_const,agreesIff]
    exact ⟨fun h => funext h,fun h a => congrFun h a⟩

end Tree
end Koto.Sextant
