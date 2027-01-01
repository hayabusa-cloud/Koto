import Proof.RoleReduction

/-! Contracts of recurring request/reply services. A law sees four values in
    order: state, input, reply, successor. No implementation slot is visible. -/
namespace Koto.Role

structure Contract where
  stateWidth : Nat
  inputWidth : Nat
  replyWidth : Nat
  laws : List Expr

namespace Contract
variable {c : Contract}

abbrev Transition := Bits → Bits → Bits × Bits

/-- A client may rely on the relation without inspecting the transition. -/
def Conforms (c : Contract) (f : Transition) : Prop :=
  ∀ state input : Bits, state.length = c.stateWidth → input.length = c.inputWidth →
    let result := f state input
    result.1.length = c.replyWidth ∧ result.2.length = c.stateWidth ∧
      ∀ law ∈ c.laws, law.eval (state ++ input ++ result.1 ++ result.2) = true

def transition (reply next : List Expr) : Transition := fun state input =>
  (reply.map (Expr.eval (state ++ input)), next.map (Expr.eval (state ++ input)))

def every : Nat → (Bits → Bool) → Bool
  | 0, p => p []
  | n + 1, p => every n (fun bs => p (false :: bs)) && every n (fun bs => p (true :: bs))

theorem every_iff (width : Nat) (p : Bits → Bool) :
    every width p = true ↔ ∀ bs : Bits, bs.length = width → p bs = true := by
  induction width generalizing p with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih, ih]
    constructor
    · rintro ⟨h₀, h₁⟩ (_ | ⟨_ | _, bs⟩) h <;> simp at h
      · exact h₀ bs h
      · exact h₁ bs h
    · intro h
      exact ⟨fun bs len => h (false :: bs) (by simp [len]),
        fun bs len => h (true :: bs) (by simp [len])⟩

def accepts (c : Contract) (reply next : List Expr) : Bool :=
  let width := c.stateWidth + c.inputWidth
  reply.length == c.replyWidth && next.length == c.stateWidth &&
  (reply ++ next).all (Expr.scoped width) &&
  c.laws.all (Expr.scoped (width + c.replyWidth + c.stateWidth)) &&
  every c.stateWidth fun state => every c.inputWidth fun input =>
    let result := transition reply next state input
    c.laws.all (Expr.eval (state ++ input ++ result.1 ++ result.2))

theorem sound {reply next : List Expr} (valid : c.accepts reply next = true) :
    c.Conforms (transition reply next) := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq, every_iff, List.all_eq_true] at valid
  intro state input hs hi
  exact ⟨by simpa [transition] using valid.1.1.1.1,
    by simpa [transition] using valid.1.1.1.2, valid.2 state hs input hi⟩

/-- The abstract service reads the whole input before choosing a reply.
    Pending sends retain both their value and their successor. -/
private def receive (k : Bits → Plan) : Nat → Bits → Plan
  | 0, bs => k bs
  | n + 1, bs => .receive (receive k n (bs ++ [true])) (receive k n (bs ++ [false]))

private def turn (c : Contract) (f : Transition) (state : Bits) : Plan :=
  receive (fun input =>
    let result := f state input
    result.1.foldr (fun b p => .send (.send (.bool b)) p) (.again ⟨0, result.2⟩))
    c.inputWidth []

def poll (c : Contract) (f : Transition) (q : Poll) : Plan → Option (Nat × Plan)
  | .again k =>
    if k.label == 0 && c.stateWidth == k.args.length then (turn c f k.args).poll q else none
  | p => p.poll q

/-- One transition witnesses all poll histories, including incomplete turns.
    A different implementation may use any transition satisfying these laws. -/
def Implements (c : Contract) (initial : Bits) (g : Branch.Code) : Prop :=
  initial.length = c.stateWidth ∧ ∃ f, c.Conforms f ∧
    ∀ qs : List Poll, ∃ ops last pc,
      run (c.poll f) (.again ⟨0, initial⟩) qs = some (ops, last) ∧
      run (target g) 0 qs = some (ops, pc)

/-- A client proof using only the contract also applies after replacement
    at the initial state. A live change still needs a continuation witness. -/
theorem Implements.transfer {initial : Bits} {g : Branch.Code}
    (impl : c.Implements initial g) {P : List Poll → List Nat → Prop}
    (client : ∀ f, c.Conforms f → ∀ qs ops last,
      run (c.poll f) (.again ⟨0, initial⟩) qs = some (ops, last) → P qs ops)
    {qs ops pc} (execution : run (target g) 0 qs = some (ops, pc)) : P qs ops := by
  obtain ⟨_, f, valid, runs⟩ := impl
  obtain ⟨_, last, _, hs, ht⟩ := runs qs
  rw [execution] at ht
  cases ht
  exact client f valid qs ops last hs

/-- The compiler must produce this exact normalized role. -/
private def body (reply next : List Expr) (n : Nat) : Body :=
  Nat.repeat Body.recv n (reply.foldr Body.send (.become 0 next))

def program (c : Contract) (initial : Bits) (reply next : List Expr) : Spec :=
  ⟨[⟨c.stateWidth, .lit true, body reply next c.inputWidth⟩],
    List.replicate c.inputWidth false ++ List.replicate c.replyWidth true, [], ⟨0, initial⟩⟩

private theorem expand_sends (env : Bits) (reply next : List Expr) :
    expand [] env (reply.foldr Body.send (.become 0 next)) =
      (reply.map (Expr.eval env)).foldr (fun b p => .send (.send (.bool b)) p)
        (.again ⟨0, next.map (Expr.eval env)⟩) := by
  induction reply with
  | nil => rfl
  | cons _ _ ih => simp [expand, ih]

private theorem expand_turn (state input : Bits) (reply next : List Expr) (n : Nat) :
    expand [] (state ++ input) (body reply next n) =
      receive (fun bs =>
        let r := transition reply next state bs
        r.1.foldr (fun b p => .send (.send (.bool b)) p) (.again ⟨0, r.2⟩)) n input := by
  induction n generalizing input with
  | zero => exact expand_sends _ _ _
  | succ n ih =>
    simp only [body, Nat.repeat, expand, receive, List.append_assoc] at *
    rw [ih, ih]

private theorem agrees (initial : Bits) (reply next : List Expr) :
    source (c.program initial reply next) = c.poll (transition reply next) := by
  funext q p
  cases p with
  | again k =>
    rcases k with ⟨_ | i, args⟩
    · have h := expand_turn args [] reply next c.inputWidth
      simp only [List.append_nil] at h
      simp [source, enter, program, guard, poll, turn, h, Expr.eval]
      split <;> rfl
    · simp [source, enter, program, poll]
  | _ => rfl

theorem implements {initial : Bits} {reply next : List Expr} {s : Spec} {g : Branch.Code}
    {entries : Entries} (valid : c.accepts reply next = true)
    (size : initial.length = c.stateWidth) (shape : s = c.program initial reply next)
    (checked : check s g entries = true) : c.Implements initial g := by
  subst s
  refine ⟨size, transition reply next, sound valid, ?_⟩
  intro qs
  obtain ⟨ops, last, pc, hs, ht, _⟩ := preserves checked qs
  rw [agrees] at hs
  exact ⟨ops, last, pc, hs, ht⟩

end Contract
end Koto.Role
