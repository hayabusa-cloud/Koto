import Proof.RoleCycleTarget

/-! Recover a sequence of growing rounds from a higher-order role utility.
    Each round extends a reusable callback. The only owned argument is
    passed through the current callback and the end of the round. -/
namespace Koto.RecursiveFunctions.Usage.Roles

structure Growth (α : Type) where
  increment : List α
  finish : List α
  deriving DecidableEq, Repr

namespace Growth

def copies (u : List α) : Nat → List α
  | 0 => []
  | k+1 => copies u k ++ u

theorem copies_add (u : List α) (i j : Nat) : copies u (i+j) = copies u i ++ copies u j := by
  induction j <;> simp_all [copies,List.append_assoc]

theorem copies_length (u : List α) (i : Nat) : (copies u i).length = i * u.length := by
  induction i <;> simp_all [copies,Nat.succ_mul]

def round (g : Growth α) (k : Nat) := copies g.increment k ++ g.finish

def word (g : Growth α) : Nat → List α
  | 0 => []
  | k+1 => g.word k ++ g.round k

def covers (g : Growth α) (w : List α) := ∃ k, w <+: g.word k

def map (g : Growth α) (f : α → β) : Growth β := ⟨g.increment.map f, g.finish.map f⟩

theorem map_copies (u : List α) (f : α → β) (k : Nat) :
    copies (u.map f) k = (copies u k).map f := by
  induction k <;> simp_all [copies]

theorem map_round (g : Growth α) (f : α → β) (k : Nat) :
    (g.map f).round k = (g.round k).map f := by simp [round,map,map_copies]

theorem map_word (g : Growth α) (f : α → β) (k : Nat) :
    (g.map f).word k = (g.word k).map f := by
  induction k <;> simp_all [word,map_round]

/-- The setup call creates the first referee. Each subsequent round pays
    for passing the token, preparing the successor and opening k+1 lambdas. -/
def localCalls : Nat → Nat
  | 0 => 1
  | k+1 => localCalls k + (1+(1+(k+1)))

private def chain (off : Nat) : List (Fin n) → Term → Term
  | [], e => e
  | j::w, e => chain off w (.app (.var (off+j.val)) e)

private theorem chain_sub (w : List (Fin n)) (off new : Nat) (s : Nat → Term)
    (eq : ∀ j, s (off+j) = .var (new+j)) (e : Term) :
    (chain off w e).sub s = chain new w (e.sub s) := by
  induction w generalizing e with
  | nil => rfl
  | cons j w ih => simp only [chain,ih,Term.sub,eq]

variable (g : Growth (Fin n))

-- In the new lambda the two innermost arguments are y and x.
private def extendBody := chain 5 g.increment (.app (.var 2) (.var 0))
private def body : Term :=
  .app (.app (.var 2) (.lam g.extendBody)) (chain 4 g.finish (.app (.var 1) (.var 0)))
private def loop := Term.recFun (.lam g.body)

/-- F g x = F (λy. increment (g y)) (finish (g x)), with g initially the identity. -/
def program : Term := .app (.app g.loop (.lam (.var 0))) token

private def batch : Nat → Term
  | 0 => .lam (.var 0)
  | k+1 => .lam (g.extendBody.sub (Term.liftSub (Term.push token
      (Term.push (batch k) (Term.push g.loop Term.var)))))

private def next (k : Nat) : Term :=
  .lam (g.body.sub (Term.liftSub (Term.push (g.batch k) (Term.push g.loop Term.var))))

def start (k : Nat) := Term.app (g.next k) token

private theorem runChain (u : List (Fin n)) (p : Path n e a w token) :
    Path n (chain 1 u e) a (w++u) token := by
  induction u generalizing e w with
  | nil => simpa only [chain,List.append_nil] using p
  | cons j u ih =>
    have call : Path n (request j) 0 [j] token := .call j [] .stop
    have t := (p.under [.argument (.var (j.val+1)) .var]).append call
    rw [Nat.add_zero] at t
    simpa only [chain,plug,Frame.plug,Nat.add_comm 1 j.val,List.append_assoc,List.cons_append,List.nil_append]
      using ih t

private theorem applyBatch (k : Nat) :
    Path n (.app (g.batch k) token) (k+1) (copies g.increment k) token := by
  induction k with
  | zero => exact .step (c := 1) (a := 0) (.beta .var) .stop
  | succ k ih =>
    rw [Nat.add_comm (k+1) 1]
    refine .step (.beta .var) ?_
    rw [open_one,extendBody,chain_sub _ _ 1 _ (fun j => by rw [Nat.add_comm 5 j, Nat.add_comm 1 j]; rfl)]
    exact runChain _ ih

theorem step (k : Nat) : Path n (g.start k) (1+(1+(k+1))) (g.round k) (g.start (k+1)) := by
  refine .step (.beta .var) ?_
  rw [open_one,body,Term.sub,chain_sub _ _ 1 _ (fun j => by rw [Nat.add_comm 4 j,Nat.add_comm 1 j]; rfl)]
  change Path n (.app (.app g.loop (g.batch (k+1))) _) _ _ _
  exact .step (.fn (.call .lam)) ((runChain g.finish (g.applyBatch k)).under
    [.argument (g.next (k+1)) .lam])

theorem rounds (k : Nat) : Path n g.program (localCalls k) (g.word k) (g.start k) := by
  induction k with
  | zero => exact .step (c := 1) (a := 0) (.fn (.call .lam)) .stop
  | succ k ih => exact ih.append (g.step k)

private theorem local_progress (k : Nat) : k < localCalls k := by
  induction k <;> simp only [localCalls] <;> omega

theorem pending (p : Path n g.program a w z) : ¬ Value z := by
  have more := local_progress a
  rcases p.compare (g.rounds a) with ⟨_,_,q,cost,_⟩ | ⟨_,_,_,cost,_⟩
  · intro done
    have := (q.of_value done).1
    omega
  · omega

theorem exact (w : List (Fin n)) :
    g.covers w ↔ ∃ a z, Path n g.program a w z := by
  constructor
  · rintro ⟨k,v,eq⟩
    have p := g.rounds k
    rw [← eq] at p
    exact p.prefix
  · rintro ⟨a,z,p⟩
    have more := local_progress a
    rcases p.compare (g.rounds a) with ⟨_,v,_,_,eq⟩ | ⟨_,_,_,cost,_⟩
    · exact ⟨a,v,eq.symm⟩
    · omega

/-- At a real cut only the number of replies is needed to locate the
    pending suffix. A nonempty suffix ensures its endpoint is still ahead. -/
theorem suffix (p : Residual n g.program) {before rest : List (Fin n)}
    (eq : before ++ rest = g.word j) (age : p.word.length = before.length)
    (live : rest ≠ []) :
    ∃ a, p.work + a = localCalls j ∧ Path n p.remaining a rest (g.start j) := by
  rcases p.path.compare (g.rounds j) with ⟨a,u,t,cost,w⟩ | ⟨a,u,_,_,w⟩
  · have full := eq.trans w
    have same : before = p.word := (List.append_inj full age.symm).1
    rw [same,List.append_cancel_left_eq] at full
    exact ⟨a,cost.symm,full.symm ▸ t⟩
  · rw [w,← eq,List.length_append,List.length_append] at age
    exact False.elim (live (List.eq_nil_of_length_eq_zero (by omega)))

/-- When k increments of round i have been answered, the *same* native
    round with count i-k does exactly what remains, including the finish. -/
theorem resume (p : Residual n g.program) (done : k ≤ i)
    (age : p.word.length = (g.word i).length + k * g.increment.length)
    (live : g.round (i-k) ≠ []) :
    ∃ a, p.work + a = localCalls (i+1) ∧ Path n p.remaining a (g.round (i-k)) (g.start (i+1)) := by
  apply g.suffix p (before := g.word i ++ copies g.increment k) _ _ live
  · rw [word,round,round,List.append_assoc,← List.append_assoc (copies g.increment k),
      ← copies_add,Nat.add_sub_of_le done]
  · rw [List.length_append,copies_length,age]

/-- Reading a chain from the outside puts the innermost call first. -/
private def peel (n off base : Nat) : Term → List (Fin n) → Option (List (Fin n))
  | .app (.var j) e, acc =>
    if h : off ≤ j ∧ j-off < n then peel n off base e (⟨_,h.2⟩::acc)
    else if j = base ∧ e = .var 0 then some acc else none
  | _, _ => none

private theorem peel_chain (w : List (Fin n)) (off base : Nat) (e : Term) (acc : List (Fin n)) :
    peel n off base (chain off w e) acc = peel n off base e (w ++ acc) := by
  induction w generalizing e acc with
  | nil => rfl
  | cons j w ih =>
    rw [chain,ih,peel]
    simp [Nat.le_add_right]

/-- Recognition is structural. The witness must reconstruct the entire
    term, including the initial argument and both recursive arguments. -/
private def parse (n : Nat) (e : Term) : Option (Growth (Fin n)) := do
  let .app (.app (.recFun (.lam (.app (.app _ (.lam u)) v))) _) _ := e | none
  return ⟨← peel n 5 2 u [],← peel n 4 1 v []⟩

def read (n : Nat) (e : Term) :=
  (parse n e).filter (fun r => decide (r.program = e))

theorem read_program : read n g.program = some g := by
  have parsed : parse n g.program = some g := by
    simp only [parse,program,loop,body,extendBody,peel_chain,List.append_nil]
    simp [peel]
  simp [read,parsed]

theorem read_iff {r : Growth (Fin n)} : read n e = some r ↔ r.program = e := by
  constructor
  · simp [read,Option.filter_eq_some_iff]
  · intro eq; rw [← eq,read_program]

end Growth
end Koto.RecursiveFunctions.Usage.Roles
