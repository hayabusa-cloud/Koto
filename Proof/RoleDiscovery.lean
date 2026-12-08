import Proof.RoleProtocol

namespace Koto.RecursiveFunctions.Usage.Roles

structure Await (n : Nat) (e : Term) where
  role : Fin n
  frames : Stack
  source : e = plug frames (request role)

private def head? (n : Nat) : (f x : Term) → Option (Await n (.app f x))
  | .var (i+1), .var 0 => if bound : i < n then some ⟨⟨i,bound⟩,[],rfl⟩ else none
  | _, _ => none

private def Await.under (f : Frame) (ask : Await n e) : Await n (f.plug e) :=
  ⟨ask.role,f::ask.frames,congrArg f.plug ask.source⟩

/-- Locate the call that the ordinary strict evaluator would enter next. -/
def locate (n : Nat) : (e : Term) → Option (Await n e)
  | .app f x =>
    if ready : isValue f then
      if isValue x then head? n f x
      else (locate n x).map (Await.under (.argument f ((value_iff _).mp ready)))
    else (locate n f).map (Await.under (.function x))
  | .inst f => (locate n f).map (Await.under .typeArgument)
  | _ => none

private theorem waiting (fs : Stack) (i : Nat) : isValue (plug fs (request i)) = false := by
  cases fs with | nil => rfl | cons f _ => cases f <;> rfl

theorem locate_at (fs : Stack) (r : Fin n) : locate n (plug fs (request r)) = some ⟨r,fs,rfl⟩ := by
  induction fs with
  | nil => simp [plug,request,token,locate,head?,isValue,r.isLt]
  | cons frame fs ih =>
    cases frame with
    | function x => simp [plug,Frame.plug,locate,waiting,ih]; rfl
    | argument fn v => simp [plug,Frame.plug,locate,(value_iff _).mpr v,waiting,ih]; rfl
    | typeArgument => simp [plug,Frame.plug,locate,ih]; rfl

theorem request_waits (fs : Stack) (i : Nat) : advance (plug fs (request i)) = none := by
  induction fs with
  | nil => rfl
  | cons frame fs ih =>
    cases frame with
    | function => simp [plug,Frame.plug,advance,waiting,ih]
    | argument fn v => simp [plug,Frame.plug,advance,(value_iff _).mpr v,waiting,ih]
    | typeArgument => simp [plug,Frame.plug,advance,waiting,ih]

structure Residual (n : Nat) (e : Term) where
  work : Nat
  word : List (Fin n)
  remaining : Term
  path : Path n e work word remaining

private theorem Await.path (ask : Await n e) (p : Path n (plug ask.frames token) a w z) :
    Path n e a (ask.role::w) z :=
  Eq.mpr (congrArg (fun src => Path n src a (ask.role::w) z) ask.source) (.call _ _ p)

def observe (n : Nat) : Nat → (e : Term) → Residual n e
  | 0, e => ⟨0,[],e,.stop⟩
  | fuel+1, e =>
    match advance e with
    | some m =>
      let rest := observe n fuel m.next
      ⟨m.calls+rest.work,rest.word,rest.remaining,.step m.valid rest.path⟩
    | none => match locate n e with
      | none => ⟨0,[],e,.stop⟩
      | some ask =>
        let rest := observe n fuel (plug ask.frames token)
        ⟨rest.work,ask.role::rest.word,rest.remaining,ask.path rest.path⟩

private theorem stationary (n k : Nat) (e : Term) (stuck : advance e = none)
    (quiet : locate n e = none) : let p := observe n k e
      p.work = 0 ∧ p.word = [] ∧ p.remaining = e := by
  cases k <;> simp [observe,stuck,quiet]

/-- A scheduler can stop at any fuel boundary and resume the residual.
    Completed requests occur once and local work adds across the cut. -/
theorem observe_add (n first extra : Nat) (e : Term) :
    let before := observe n first e
    let after := observe n extra before.remaining
    let full := observe n (first+extra) e
    full.work = before.work+after.work ∧ full.word = before.word++after.word ∧
      full.remaining = after.remaining := by
  induction first generalizing e with
  | zero => simp [observe]
  | succ k ih =>
    dsimp only
    rw [Nat.succ_add]
    cases localStep : advance e with
    | some step =>
      have one (j : Nat) : observe n (j+1) e =
          let rest := observe n j step.next
          ⟨step.calls+rest.work,rest.word,rest.remaining,.step step.valid rest.path⟩ := by
        simp [observe,localStep]
      rw [one,one]
      obtain ⟨cost,word,last⟩ := ih step.next
      simp [cost,word,last,Nat.add_assoc]
    | none =>
      cases external : locate n e with
      | some ask =>
        have one (j : Nat) : observe n (j+1) e =
            let rest := observe n j (plug ask.frames token)
            ⟨rest.work,ask.role::rest.word,rest.remaining,ask.path rest.path⟩ := by
          simp [observe,localStep,external]
        rw [one,one]
        obtain ⟨cost,word,last⟩ := ih (plug ask.frames token)
        simp [cost,word,last]
      | none =>
        have one (j : Nat) : observe n (j+1) e = ⟨0,[],e,.stop⟩ := by
          simp [observe,localStep,external]
        rw [one,one]
        obtain ⟨cost,word,last⟩ := stationary n extra e localStep external
        simp [cost,word,last]

theorem Path.found (path : Path n e a w z) : ∃ fuel, let result := observe n fuel e
    result.work = a ∧ result.word = w ∧ result.remaining = z := by
  induction path with
  | stop => exact ⟨0,rfl,rfl,rfl⟩
  | step step _ ih =>
    obtain ⟨k,cost,word,ending⟩ := ih
    obtain ⟨m,hit⟩ := Option.isSome_iff_exists.mp (advance_complete step)
    obtain ⟨rfl,rfl⟩ := move_unique m.valid step
    exact ⟨k+1,by simp [observe,hit,cost,word,ending]⟩
  | call r fs _ ih =>
    obtain ⟨k,cost,word,ending⟩ := ih
    exact ⟨k+1,by simp [observe,request_waits,locate_at,cost,word,ending]⟩

private theorem arrow (v : Value e) (ty : Typed (context n) e (.arr a b)) :
    (∃ body, e = .lam body) ∨ (∃ body, e = .recFun body) ∨
      ∃ r : Fin n, e = .var (r.val+1) ∧ a = atom ∧ b = atom := by
  cases v <;> cases ty <;> simp_all
  next j look =>
    cases j with
    | zero => simp [context,atom] at look
    | succ j =>
      obtain ⟨bound,eq⟩ := role_lookup look
      cases eq
      exact ⟨⟨⟨j,bound⟩,rfl⟩,rfl,rfl⟩

private theorem polymorphic (v : Value e) (ty : Typed (context n) e (.all a)) :
    ∃ b, e = .tabs b ∧ Value b := by
  cases v <;> cases ty <;> simp_all
  next j look =>
    cases j with
    | zero => simp [context,atom] at look
    | succ j => have eq := (role_lookup look).2; contradiction

theorem frontier (typed : Typed (context n) e t) :
    Value e ∨ (∃ m, Step e m) ∨ ∃ (r : Fin n) (fs : Stack), e = plug fs (request r) := by
  induction e generalizing t with
  | var | unit | lam | recFun => exact .inl (by constructor)
  | tabs => cases typed with | tabs v _ => exact .inl (.tabs v)
  | inst f ih =>
    cases typed with
    | inst fn _ =>
      rcases ih fn with v | ⟨m,s⟩ | ⟨r,fs,rfl⟩
      · obtain ⟨b,rfl,done⟩ := polymorphic v fn
        exact .inr (.inl ⟨_,.typeBeta done⟩)
      · exact .inr (.inl ⟨_,.typeFn s⟩)
      · exact .inr (.inr ⟨r,.typeArgument::fs,rfl⟩)
  | app f x hf hx =>
    cases typed with
    | app fn arg =>
      rcases hf fn with vf | ⟨_,s⟩ | ⟨r,fs,rfl⟩
      · rcases hx arg with vx | ⟨_,s⟩ | ⟨r,fs,rfl⟩
        · rcases arrow vf fn with ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨r,rfl,rfl,rfl⟩
          · exact .inr (.inl ⟨_,.beta vx⟩)
          · exact .inr (.inl ⟨_,.call vx⟩)
          · exact .inr (.inr ⟨r,[],congrArg _ (token_type vx arg)⟩)
        · exact .inr (.inl ⟨_,.arg vf s⟩)
        · exact .inr (.inr ⟨r,.argument f vf::fs,rfl⟩)
      · exact .inr (.inl ⟨_,.fn s⟩)
      · exact .inr (.inr ⟨r,.function x::fs,rfl⟩)

private theorem positive_call (f : Value fn) (x : Value arg) (r : SourceRun c (.app fn arg) v)
    (done : Value v) : 0 < c := by
  generalize h : Term.app fn arg = e at r
  cases r with
  | nil => cases h; cases done
  | cons step _ =>
    cases h
    cases step with
    | fn s => exact False.elim (f.no_step s.step)
    | arg _ s => exact False.elim (x.no_step s.step)
    | beta | call => omega

/-- Any returning installation of the callbacks and token witnesses finite
    discoverability. The symbolic search itself does not run those callbacks. -/
theorem discover (e : Term) (d : Code (context n) atom) (ok : Valid scope d) (same : d.term = e)
    (vf : ∀ i, Value (f i)) (vx : Value x) (cost : Nat) (whole : SourceRun cost (e.sub (supply f x)) y)
    (vy : Value y) : ∃ a w, Path n e a w token := by
  rcases frontier (same ▸ ok.typed) with done | ⟨m,s⟩ | ⟨r,fs,whereAt⟩
  · obtain rfl := token_type done (same ▸ ok.typed)
    exact ⟨_,_,.stop⟩
  · obtain ⟨c,move⟩ := s.label
    obtain ⟨⟨next,eq,good⟩,_⟩ := preservation d ok (same ▸ s)
    obtain ⟨b,tail,sum⟩ := cancel (.cons (move_sub move (supplied vf vx)) .nil) whole vy
    have decreases : b < cost ∨ b = cost ∧ sizeOf m < sizeOf e := by
      rcases move.simulates with ⟨rfl,_,size⟩ | ⟨rfl,_⟩ <;> omega
    obtain ⟨_,_,path⟩ := discover m next good eq vf vx b tail vy
    exact ⟨_,_,.step move path⟩
  · rw [whereAt] at whole ⊢
    have atCall := same.trans whereAt
    obtain ⟨next,eq,good⟩ := request_valid fs r d ok atCall
    have one := ok.available.via atCall.symm 0 (by rfl)
    rw [plug_sub fs _ (supplied vf vx)] at whole
    obtain ⟨c,v,b,call,ready,tail,sum⟩ := splitRun _ whole vy
    have pos := positive_call (vf r) vx call ready
    have decreases : b < cost := by omega
    obtain ⟨_,_,path⟩ := discover (plug fs token) next good eq vf ready b
      (resume fs r one vf vx v ▸ tail) vy
    exact ⟨_,_,.call r fs path⟩
termination_by (cost,sizeOf e)
decreasing_by
  · rcases decreases with lt | ⟨rfl,lt⟩
    · exact Prod.Lex.left _ _ lt
    · exact Prod.Lex.right _ lt
  · exact Prod.Lex.left _ _ decreases

end Koto.RecursiveFunctions.Usage.Roles
