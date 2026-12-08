import Proof.RoleContext

/-! A module owns one opaque input and may call any of its imported
    endomorphisms. A protocol prefix can end before the module returns. -/
namespace Koto.RecursiveFunctions.Usage.Roles

abbrev atom := Ty.var 0
abbrev action := Ty.arr atom atom
def context (n : Nat) := atom :: List.replicate n action
def scope : Scope := extend (some .linear) Identity.emptyScope

theorem role_lookup (h : (context n)[j+1]? = some t) : j < n ∧ t = action := by
  by_cases lt : j < n <;> simp_all [context]

theorem sole_owner (h : owner scope (context n) j = true) : j = 0 := by
  cases j with
  | zero => rfl
  | succ j => by_cases lt : j < n <;> simp [owner,scope,context,lt,kind,extend] at h

theorem token_type (v : Value e) (ty : Typed (context n) e atom) : e = token := by
  cases v <;> cases ty
  next i look =>
    cases i with
    | zero => rfl
    | succ i => have h := (role_lookup look).2; contradiction

private theorem unchanged (fs : Stack) (i : Nat) :
    demand (plug fs (request i)) (mark 0) = demand (plug fs token) (mark 0) := by
  induction fs with
  | nil => simp [plug,request,token,demand,mark]
  | cons f _ ih => cases f <;> simp [plug,Frame.plug,demand,ih]

private theorem after_request (fs : Stack) {i : Fin n}
    (h : Available scope (context n) (plug fs (request i))) :
    Available scope (context n) (plug fs token) := by
  intro j owned
  obtain rfl := sole_owner owned
  exact unchanged fs i ▸ h 0 owned

theorem request_valid (fs : Stack) (r : Fin n) (d : Code (context n) a)
    (h : Valid scope d) (atCall : d.term = plug fs (request r)) :
    ∃ next : Code (context n) a, next.term = plug fs token ∧ Valid scope next := by
  have room := after_request fs (i := r) (h.available.via atCall.symm)
  induction fs generalizing a with
  | nil =>
    change d.term = request r at atCall
    have typed : Typed (context n) (request r) a := atCall ▸ h.typed
    cases typed with
    | app fn _ =>
      cases fn with
      | var look =>
        cases (role_lookup look).2
        exact ⟨.var 0 rfl,rfl,variable_valid rfl rfl⟩
  | cons frame fs ih =>
    cases frame with
    | function arg =>
      cases d <;> try (solve | cases atCall)
      case app x f =>
        obtain ⟨eq,other⟩ := Term.app.inj atCall
        have ok := h.2.2.1
        obtain ⟨m,me,valid⟩ := ih f ok eq (after_request fs (i := r) (ok.available.via eq.symm))
        have same : (Code.app m x).term = plug (.function arg::fs) token := by
          simp [Code.term,plug,Frame.plug,me,other]
        exact ⟨.app m x,same,h.1,room.via same,valid,h.2.2.2⟩
    | argument fn ready =>
      cases d <;> try (solve | cases atCall)
      case app x f =>
        obtain ⟨other,eq⟩ := Term.app.inj atCall
        have ok := h.2.2.2
        obtain ⟨m,me,valid⟩ := ih x ok eq (after_request fs (i := r) (ok.available.via eq.symm))
        have same : (Code.app f m).term = plug (.argument fn ready::fs) token := by
          simp [Code.term,plug,Frame.plug,me,other]
        exact ⟨.app f m,same,h.1,room.via same,h.2.2.1,valid⟩
    | typeArgument =>
      cases d <;> try (solve | cases atCall)
      case inst a f =>
        have eq := Term.inst.inj atCall
        have ok := h.2.2.1
        obtain ⟨m,me,valid⟩ := ih f ok eq (after_request fs (i := r) (ok.available.via eq.symm))
        have same := congrArg Term.inst me
        exact ⟨.inst m a,same,h.1,room.via same,valid,h.2.2.2⟩

inductive Path (n : Nat) : Term → Nat → List (Fin n) → Term → Prop where
  | stop : Path n e 0 [] e
  | step : Move c e m → Path n m a w z → Path n e (c+a) w z
  | call (r : Fin n) (fs : Stack) : Path n (plug fs token) a w z →
      Path n (plug fs (request r)) a (r::w) z

inductive Calls (f : Nat → Term) : List (Fin n) → Term → Nat → Term → Prop where
  | nil : Value x → Calls f [] x 0 x
  | cons {r : Fin n} : SourceRun c (.app (f r) x) v → Value v → Calls f rs v k y →
      Calls f (r::rs) x (c+k) y

theorem Calls.value (h : Calls f w x k y) : Value y := by induction h <;> assumption

theorem Path.valid (path : Path n e a w z) (d : Code (context n) t) (ok : Valid scope d)
    (start : d.term = e) : ∃ endCode : Code (context n) t, endCode.term = z ∧ Valid scope endCode := by
  induction path generalizing d with
  | stop => exact ⟨d,start,ok⟩
  | step move _ ih =>
    obtain ⟨⟨m,eq,good⟩,_⟩ := preservation d ok (start ▸ move.step)
    exact ih m good eq
  | call r fs _ ih =>
    obtain ⟨m,eq,good⟩ := request_valid fs r d ok start
    exact ih m good eq

/-- The source actually reaches the emitted residual after every finite
    answered prefix, whether or not the residual itself can return. -/
theorem Path.replay (path : Path n e a w z) (d : Code (context n) t) (ok : Valid scope d)
    (start : d.term = e) (vf : ∀ i, Value (f i)) (vx : Value x) (calls : Calls f w x k y) :
    SourceRun (a+k) (e.sub (supply f x)) (z.sub (supply f y)) := by
  induction path generalizing d x k with
  | stop => cases calls; exact .nil
  | step move _ ih =>
    obtain ⟨⟨m,eq,good⟩,_⟩ := preservation d ok (start ▸ move.step)
    simpa [Nat.add_assoc] using
      SourceRun.cons (move_sub move (supplied vf vx)) (ih m good eq vx calls)
  | call r fs _ ih =>
    obtain ⟨m,eq,good⟩ := request_valid fs r d ok start
    have one := ok.available.via start.symm 0 (by rfl)
    cases calls with
    | cons call ready rest =>
      rename_i callCost answer restCost
      have tail := ih m good eq ready rest
      have pass := resume fs r one vf vx answer
      rw [plug_sub fs _ (supplied vf vx)]
      rw [Nat.add_left_comm]
      exact (liftRun (fs.map (Frame.sub (supply f x) (supplied vf vx))) call).append (pass.symm ▸ tail)

/-- Every returning concrete execution factors at exactly the same prefix
    of role calls. The resumed argument is the final callback's actual value. -/
theorem Path.factor (path : Path n e a w z) (d : Code (context n) t) (ok : Valid scope d)
    (start : d.term = e) (vf : ∀ i, Value (f i)) (vx : Value x)
    (run : SourceRun total (e.sub (supply f x)) y) (vy : Value y) :
    ∃ k v b, Calls f w x k v ∧ SourceRun b (z.sub (supply f v)) y ∧ total = a+k+b := by
  induction path generalizing d x total with
  | stop => exact ⟨0,x,_,.nil vx,run,by omega⟩
  | step move _ ih =>
    obtain ⟨⟨m,eq,good⟩,_⟩ := preservation d ok (start ▸ move.step)
    obtain ⟨_,tail,sum⟩ := cancel (.cons (move_sub move (supplied vf vx)) .nil) run vy
    obtain ⟨k,v,b,calls,last,cost⟩ := ih m good eq vx tail
    exact ⟨k,v,b,calls,last,by omega⟩
  | call r fs _ ih =>
    obtain ⟨m,eq,good⟩ := request_valid fs r d ok start
    have one := ok.available.via start.symm 0 (by rfl)
    rw [plug_sub fs _ (supplied vf vx)] at run
    obtain ⟨c,v,b,call,ready,rest,sum⟩ := splitRun _ run vy
    have pass := resume fs r one vf vx v
    obtain ⟨k,s,remaining,more,ending,cost⟩ := ih m good eq ready (pass ▸ rest)
    exact ⟨_,s,remaining,.cons call ready more,ending,by omega⟩

end Koto.RecursiveFunctions.Usage.Roles
