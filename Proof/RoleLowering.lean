import Proof.RoleDiscovery

namespace Koto.RecursiveFunctions.Usage.Roles

/-- The next request has been reached even if its callback will never answer.
    Its answer can replace the old token everywhere in the saved caller. -/
theorem Path.issued {r : Fin n} (p : Path n e a w (plug fs (request r)))
    (d : Code (context n) t) (ok : Valid scope d) (start : d.term = e)
    (vf : ∀ i, Value (f i)) (vx : Value x) (calls : Calls f w x k v) :
    ∃ stack, SourceRun (a+k) (e.sub (supply f x)) (plug stack (.app (f r) v)) ∧
      ∀ answer, plug stack answer = (plug fs token).sub (supply f answer) := by
  obtain ⟨next,eq,valid⟩ := p.valid d ok start
  have one := valid.available.via eq.symm 0 (by rfl)
  have reached := p.replay d ok start vf vx calls
  rw [plug_sub fs _ (supplied vf calls.value)] at reached
  exact ⟨_,reached,resume fs r one vf calls.value⟩

theorem Path.returns (p : Path n e a w token) (d : Code (context n) atom)
    (ok : Valid scope d) (start : d.term = e) (vf : ∀ i, Value (f i)) (vx : Value x) :
    (SourceRun total (e.sub (supply f x)) y ∧ Value y) ↔
      ∃ k, Calls f w x k y ∧ total = a+k := by
  constructor
  · rintro ⟨whole,done⟩
    obtain ⟨k,v,b,calls,tail,sum⟩ := p.factor d ok start vf vx whole done
    obtain ⟨rfl,rfl⟩ := uniqueReturn (.nil (e := v)) calls.value tail done
    exact ⟨_,calls,by omega⟩
  · rintro ⟨k,calls,rfl⟩
    exact ⟨p.replay d ok start vf vx calls,calls.value⟩

/-- Nested call-by-value applications evaluate the innermost call first. -/
def emit (f : Nat → Term) : List (Fin n) → Term → Term
  | [], e => e
  | r::rs, e => emit f rs (.app (f r) e)

def direct (rs : List (Fin n)) (arg : Code (context n) atom) : Code (context n) atom :=
  match rs with
  | [] => arg
  | r::rest => direct rest (.app (.var (r.val+1) (by simp [context,r.isLt])) arg)

theorem direct_valid (w : List (Fin n)) (arg : Code (context n) atom) (h : Valid scope arg) :
    Valid scope (direct w arg) := by
  induction w generalizing arg with
  | nil => exact h
  | cons r w ih =>
    apply ih
    refine ⟨rfl,?_,variable_valid _ rfl,h⟩
    intro i own; obtain rfl := sole_owner own
    simpa [Code.term,demand,mark] using h.available 0 own

theorem direct_term (w : List (Fin n)) (arg : Code (context n) atom) (f : Nat → Term) (x : Term) :
    (direct w arg).term.sub (supply f x) = emit f w (arg.term.sub (supply f x)) := by
  induction w generalizing arg with
  | nil => rfl
  | cons r w ih => exact ih _

theorem emit_returns (w : List (Fin n)) (vf : ∀ i, Value (f i)) :
    (SourceRun k (emit f w e) y ∧ Value y) ↔
      ∃ a v b, SourceRun a e v ∧ Value v ∧ Calls f w v b y ∧ k = a+b := by
  induction w generalizing k e with
  | nil =>
    constructor
    · rintro ⟨run,vy⟩; exact ⟨_,y,0,run,vy,.nil vy,by omega⟩
    · rintro ⟨a,x,b,head,v,calls,eq⟩; cases calls; simp_all [emit]
  | cons r w ih =>
    change (SourceRun k (emit f w (.app (f r) e)) y ∧ Value y) ↔ _
    rw [ih]
    constructor
    · rintro ⟨a,v,b,run,done,rest,sum⟩
      obtain ⟨q,x,c,head,ready,call,cost⟩ := splitRun [.argument (f r) (vf r)] run done
      exact ⟨q,x,_,head,ready,.cons call done rest,by omega⟩
    · rintro ⟨a,v,b,head,ready,calls,sum⟩
      cases calls with
      | cons call done rest =>
        exact ⟨_,_,_,(liftRun [.argument (f r) (vf r)] head).append call,done,rest,by omega⟩

theorem compile_returns (p : Path n e a w token) (d : Code (context n) atom) (ok : Valid scope d)
    (start : d.term = e) (vf : ∀ i, Value (f i)) (vx : Value x) :
    (SourceRun total (e.sub (supply f x)) y ∧ Value y) ↔
      ∃ k, SourceRun k (emit f w x) y ∧ Value y ∧ total = a+k := by
  rw [p.returns d ok start vf vx]
  constructor
  · rintro ⟨k,calls,eq⟩
    have run := (emit_returns (k := k) w vf).mpr ⟨0,x,k,.nil,vx,calls,by omega⟩
    exact ⟨k,run.1,run.2,eq⟩
  · rintro ⟨k,run,vy,sum⟩
    obtain ⟨q,v,b,head,ready,calls,cost⟩ := (emit_returns w vf).mp ⟨run,vy⟩
    obtain ⟨rfl,rfl⟩ := uniqueReturn (.nil (e := x)) vx head ready
    exact ⟨_,calls,by omega⟩

private theorem installed_type (d : Typed (context n) e atom)
    (vf : ∀ i, Value (f i)) (vx : Value x) (hf : ∀ i : Fin n, Typed [] (f i) (.arr t t))
    (tx : Typed [] x t) : Typed [] (e.sub (supply f x)) t := by
  have opened := d.types (Ty.head t)
  apply opened.values (supplied vf vx)
  intro i a lookup
  obtain ⟨u,slot,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ lookup)
  cases i with
  | zero => cases Option.some.inj slot; exact tx
  | succ r =>
    obtain ⟨bound,rfl⟩ := role_lookup slot
    exact hf ⟨r,bound⟩

/-- Erasure reflects returns on both sides. The source pays exactly the
    derived internal work in addition to the direct expression's real calls. -/
theorem target_returns (p : Path n e a w token) (d : Code (context n) atom) (ok : Valid scope d)
    (start : d.term = e) (vf : ∀ i, Value (f i)) (vx : Value x)
    (hf : ∀ i : Fin n, Typed [] (f i) (.arr t t)) (tx : Typed [] x t) :
    (TargetRun total (erase (e.sub (supply f x))) y ∧ Value y) ↔
      ∃ k, TargetRun k (erase (emit f w x)) y ∧ Value y ∧ total = a+k := by
  let input : Code (context n) atom := .var 0 rfl
  have vi : Valid scope input := variable_valid rfl rfl
  have source := installed_type (start ▸ ok.typed) vf vx hf tx
  have target := installed_type (direct_valid w input vi).typed vf vx hf tx
  rw [direct_term] at target
  change Typed [] (emit f w x) t at target
  rw [returns_exact source]
  constructor
  · rintro ⟨z,run,done,rfl⟩
    obtain ⟨k,r,v,bound⟩ := (compile_returns p d ok start vf vx).mp ⟨run,done⟩
    exact ⟨k,r.erase_exact,erase_value v,bound⟩
  · rintro ⟨k,r,v,bound⟩
    obtain ⟨z,run,done,rfl⟩ := (returns_exact target).mp ⟨r,v⟩
    have original := (compile_returns p d ok start vf vx).mpr ⟨k,run,done,bound⟩
    exact ⟨_,original.1,original.2,rfl⟩

end Koto.RecursiveFunctions.Usage.Roles
