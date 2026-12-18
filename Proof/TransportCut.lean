import Proof.TransportElimination

namespace Koto.Port.Transport

def prior (p : Program) (pc : List Nat) (f : Call → Prop) : Prop :=
  ∃ (k : Nat) (row : List Call) (j : Nat) (op : Call), p[k]? = some row ∧ row[j]? = some op ∧ j < (pc[k]?).getD 0 ∧ f op

private theorem increment {pc : List Nat} {r i : Nat} (here : pc[r]? = some i) (k : Nat) :
    ((direct pc r)[k]?).getD 0 = (pc[k]?).getD 0 + if k = r then 1 else 0 := by
  have lt : r < pc.length := (List.getElem?_eq_some_iff.mp here).choose
  by_cases eq : k = r
  · subst k
    simp [direct,lt]
  · simp [direct,here,eq,Ne.symm eq]

theorem prior_step {p : Program} {pc : List Nat} {r i : Nat} {row : List Call} {op : Call}
    (atPC : pc[r]? = some i) (atRow : p[r]? = some row) (atOp : row[i]? = some op)
    (f : Call → Prop) :
    prior p (direct pc r) f ↔ prior p pc f ∨ f op := by
  constructor
  · rintro ⟨k,l,j,a,hk,hj,b,good⟩
    rw [increment atPC] at b
    by_cases old : j < (pc[k]?).getD 0
    · exact .inl ⟨k,l,j,a,hk,hj,old,good⟩
    have eq : k = r := by split at b <;> first | assumption | omega
    subst k
    simp [atPC] at b old
    have ij : i = j := by omega
    subst j
    rw [atRow] at hk
    cases hk
    rw [atOp] at hj
    cases hj
    exact .inr good
  · rintro (⟨k,l,j,a,hk,hj,b,good⟩ | fresh)
    · exact ⟨k,l,j,a,hk,hj,by rw [increment atPC]; omega,good⟩
    · exact ⟨r,row,i,op,atRow,atOp,by rw [increment atPC]; simp [atPC],fresh⟩

def canonical (p : Program) (pc : List Nat) : View :=
  ⟨pc,fun v => prior p pc (· = .send v),
    fun a => prior p pc (fun c => ∃ v, c = .receive v ∧ a = v.edge)⟩

theorem determine {p : Program} {x y : View} {r : Nat}
    (hx : x = canonical p x.pc) (act : acts p x r y) : y = canonical p y.pc := by
  obtain ⟨i,row,op,hi,hr,ho,h⟩ := act
  have send : x.issued = (canonical p x.pc).issued := congrArg View.issued hx
  have consume : x.consumed = (canonical p x.pc).consumed := congrArg View.consumed hx
  cases h <;> simp [send,consume,canonical,prior_step hi hr ho,or_comm,eq_comm]

theorem determined {p : Program} {x y : View} {rs : List Nat}
    (hx : x = canonical p x.pc) (h : Plays p x rs y) :
    y = canonical p y.pc := by
  induction h with
  | nil => exact hx
  | cons ha _ ih => exact ih (determine hx ha)

theorem frontier {p : Program} {s : State} {past : List Event}
    (h : run p (start p) past = some s) : view s = canonical p s.pc := by
  apply determined _ (erase_run (by simp [authentic,start]) h).2
  have zero : ∀ i : Nat, ((List.replicate p.length 0)[i]?).getD 0 = 0 := by
    intro i
    by_cases b : i < p.length <;> simp [b]
  simp [view,canonical,start,prior,zero]

/-- At the same role positions of a fixed program the packets issued
and the edges consumed coincide, even across different interleavings. -/
theorem same_view {p : Program} {s t : State} {a b : List Event}
    (left : run p (start p) a = some s) (right : run p (start p) b = some t)
    (eq : s.pc = t.pc) : view s = view t := by
  rw [frontier left,frontier right,eq]

/-- A change at the cut depends only on logical positions and on keeping
the actual custodian of each live copy. No history of a peer's physical
attempts is needed to determine the possible future application calls. -/
theorem transfer {plan : Schedule} {rows : List Cut.Row} {s t u : State}
    {a b es : List Event} {p : Program}
    (left : replay plan rows a = some s) (right : replay plan rows b = some t)
    (word : program plan rows = some p)
    (suffix : run p s es = some u) :
    ∃ fs v, run p t (.switch (owners t) :: fs) = some v ∧
      fs.filterMap observe = es.filterMap observe ∧ view v = view u ∧
      budget t v ∧ v.pc.sum = t.pc.sum + (es.filterMap observe).length := by
  have eq := (substitution left right).1
  have lift : ∀ {xs w}, replay plan rows xs = some w → run p (start p) xs = some w := by
    intro xs w ok
    simp only [replay,word,Option.bind_some,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,run,_,_,e⟩ := ok
    cases e
    exact run
  obtain ⟨fs,v,path,roles,out,bound⟩ :=
    replace (lift left) (lift right) (same_view (lift left) (lift right) eq) suffix
  exact ⟨fs,v,path,roles,out,bound,by rw [← roles]; exact (call_cost (es := .switch (owners t) :: fs) path)⟩

end Koto.Port.Transport
