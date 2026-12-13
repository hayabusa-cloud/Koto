import Proof.RoleChange

/-! The host may request a change between any two polls. Erasing the
requests leaves the original offer trace, including pending polls. -/
namespace Koto.Role.Live
open Branch (Code)

abbrev Cursor := Code × Nat

/-- The host sees only the destination column. Arrival paths and the
two relations are witnesses for its certification. -/
structure Update where
  old : Code
  next : Code
  table : List (Option Nat)
  valid : ∃ r rows bad, Change.check old next r rows bad = true ∧
    table = rows.map (·.map Prod.fst)

def Update.ofCheck {a b : Code} {r bad : Change.Relation} {rows : List Change.Row}
    (ok : Change.check a b r rows bad = true) : Update :=
  ⟨a,b,_,r,rows,bad,ok,rfl⟩

/-- Only an applicable table and a present row move the cursor. The
graph test models binding a request to the current implementation. -/
def install (u : Update) (s : Cursor) : Cursor :=
  if s.1 = u.old then
    match u.table[s.2]?.join with
    | some j => (u.next,j)
    | none => s
  else s

inductive Command where
  | poll (q : Poll)
  | change (u : Update)

def polls : List Command → List Poll
  | [] => []
  | .poll q :: rest => q :: polls rest
  | .change _ :: rest => polls rest

def drive (s : Cursor) : List Command → Option (List Nat × Cursor)
  | [] => some ([],s)
  | .change u :: rest => drive (install u s) rest
  | .poll q :: rest => do
    let (op,i) ← target s.1 q s.2
    let (ops,last) ← drive (s.1,i) rest
    return (op :: ops,last)

variable {a : Code} {i j : Nat} {qs : List Poll} {ops : List Nat}

theorem run_cons {q : Poll} (h : run (target a) i (q :: qs) = some (ops,j)) :
    ∃ op d tail, target a q i = some (op,d) ∧
      run (target a) d qs = some (tail,j) ∧ ops = op :: tail := by
  obtain ⟨⟨op,d⟩,step,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨tail,k⟩,hs,eq⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨op,d,tail,step,hs,rfl⟩

private theorem installed (u : Update) (h : run (target a) i qs = some (ops,j)) :
    ∃ k, run (target (install u (a,i)).1) (install u (a,i)).2 qs = some (ops,k) := by
  obtain ⟨b,c,t,r,rows,bad,ok,rfl⟩ := u
  by_cases eq : a = b
  · subst b
    cases e : rows[i]? with
    | none => exact ⟨j,by simpa [install,e] using h⟩
    | some row =>
      cases row with
      | none => exact ⟨j,by simpa [install,e] using h⟩
      | some pair =>
        obtain ⟨_,_,k,left,right,_⟩ := (Change.safe ok e).2 qs
        obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (left.symm.trans h))
        exact ⟨k,by simpa [install,e] using right⟩
  · exact ⟨j,by simpa [install,eq] using h⟩

/-- Any finite placement of checked changes gives the same offers
without adding a poll, even if the final code or address differs. -/
theorem replay (script : List Command)
    (h : run (target a) i (polls script) = some (ops,j)) :
    ∃ last, drive (a,i) script = some (ops,last) := by
  induction script generalizing a i ops j with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨_,rfl⟩
  | cons cmd rest ih =>
    cases cmd with
    | change u =>
      obtain ⟨_,next⟩ := installed u h
      exact ih next
    | poll q =>
      obtain ⟨op,d,tail,step,hs,rfl⟩ := run_cons h
      obtain ⟨last,done⟩ := ih hs
      exact ⟨last,by simp [drive,step,done]⟩

/-- Deleting pending polls preserves the address reached by the commitments. -/
theorem commits (h : run (target a) i qs = some (ops,j)) :
    run (target a) i (qs.filter (·.commit)) =
      some (((qs.zip ops).filter (·.1.commit)).map Prod.snd,j) := by
  induction qs generalizing i ops with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | cons q qs ih =>
    obtain ⟨op,d,tail,step,hs,rfl⟩ := run_cons h
    cases q with
    | mk commit bit =>
      cases commit
      · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp step
        have stable : i = d := (Prod.mk.inj eq).2
        subst d
        simpa using ih hs
      · simp [run,step,ih hs]

end Koto.Role.Live
