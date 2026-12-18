import Proof.TransportLaws

/-! Erasing physical attempts from a finite protocol run. -/
namespace Koto.Port.Transport

structure View where
  pc : List Nat
  issued : Packet → Prop
  consumed : Nat → Prop

def view (s : State) : View :=
  ⟨s.pc,fun v => v ∈ s.copies,fun a => a ∈ s.consumed⟩

def authentic (s : State) := ∀ v ∈ s.seen, v ∈ s.copies

/-- The direct machine has no routes, retries, loans or arrival order. -/
inductive Performs (x : View) (r : Nat) : Call → View → Prop where
  | localStep : Performs x r .localStep {x with pc := direct x.pc r}
  | send (v : Packet) : Performs x r (.send v)
      ⟨direct x.pc r, fun w => x.issued w ∨ w = v, x.consumed⟩
  | receive (v : Packet) (sent : x.issued v) (first : ¬ x.consumed v.edge) :
      Performs x r (.receive v) {x with pc := direct x.pc r, consumed := fun a => a = v.edge ∨ x.consumed a}

def acts (p : Program) (x : View) (r : Nat) (y : View) :=
  ∃ i row op, x.pc[r]? = some i ∧ p[r]? = some row ∧ row[i]? = some op ∧ Performs x r op y

inductive Plays (p : Program) : View → List Nat → View → Prop where
  | nil (x : View) : Plays p x [] x
  | cons {x y z : View} {r : Nat} {rs : List Nat} :
      acts p x r y → Plays p y rs z → Plays p x (r::rs) z

private theorem entered {s : State} {v : Packet} (hv : v ∈ s.copies) :
    (fun w => w ∈ s.copies ++ [v]) = (fun w => w ∈ s.copies) := by
  funext w
  apply propext
  simp only [List.mem_append,List.mem_singleton]
  exact ⟨fun d => d.elim id (fun e => e.symm ▸ hv), Or.inl⟩

theorem erase_step {p : Program} {s t : State} {e : Event} (hs : authentic s)
    (ok : step p s e = some t) :
    authentic t ∧ match e with
    | .call r => acts p (view s) r (view t)
    | _ => view t = view s := by
  cases e with
  | call r =>
    simp only [step,invoke,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨i,hi,row,hr,op,ho,h⟩ := ok
    cases op with
    | localStep =>
      cases h
      refine ⟨hs,i,row,_,hi,hr,ho,?_⟩
      simpa [direct,view,hi] using @Performs.localStep (view s) r
    | send v =>
      cases h
      refine ⟨fun w hw => List.mem_append_left _ (hs w hw),i,row,_,hi,hr,ho,?_⟩
      simpa [direct,view,hi,issue] using @Performs.send (view s) r v
    | receive v =>
      by_cases hv : v ∈ s.seen ∧ v.edge ∉ s.consumed
      · simp [guard,hv.1,hv.2] at h
        subst t
        refine ⟨hs,i,row,_,hi,hr,ho,?_⟩
        simpa [direct,view,hi] using @Performs.receive (view s) r v (hs _ hv.1) hv.2
      simp [guard,hv] at h
      cases h
  | retry a =>
    simp [step,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,hv,rfl⟩ := ok
    refine ⟨fun w hw => List.mem_append_left _ (hs w hw),?_⟩
    simp only [view,issue,entered (s:=s) (List.mem_of_getElem? hv)]
  | arrive a v =>
    simp [step] at ok
    obtain ⟨⟨_,hv⟩,rfl⟩ := ok
    refine ⟨?_,rfl⟩
    intro w h
    simp only [record,List.insert] at h
    split at h
    · exact hs _ h
    · rcases List.mem_cons.mp h with rfl|h
      · exact List.mem_of_getElem? hv
      · exact hs _ h
  | settle a | switch ks | drop a =>
    simp only [step] at ok
    split at ok <;> cases ok <;> exact ⟨hs,rfl⟩

theorem erase_run {p : Program} {s t : State} {es : List Event} (hs : authentic s)
    (ok : run p s es = some t) :
    authentic t ∧ Plays p (view s) (es.filterMap observe) (view t) := by
  induction es generalizing s with
  | nil => cases ok; exact ⟨hs,.nil _⟩
  | cons e es ih =>
    obtain ⟨u,he,hu⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨seen,one⟩ := erase_step hs he
    obtain ⟨last,tail⟩ := ih seen hu
    refine ⟨last,?_⟩
    cases e with
    | call r => exact .cons one tail
    | _ => simp only at one; rw [one] at tail; exact tail

private theorem flush (p : Program) (s : State) (v : Packet) (h : valid s) :
    ∃ u, run p (issue s v) [.arrive s.copies.length v, .settle s.copies.length] = some u ∧
      view u = view (issue s v) ∧ v ∈ u.seen ∧ u.loans = s.loans ∧
      u.peak = max s.peak (s.loans.length+1) := by
  have clean : s.loans.filter (·.1 != s.copies.length) = s.loans := by
    apply List.filter_eq_self.mpr
    intro loan hl
    have lt := h.2 loan.1 (List.mem_map_of_mem hl)
    exact bne_iff_ne.mpr (Nat.ne_of_lt lt)
  simp [run,step,issue,record,view,clean]

/-- Old liabilities remain untouched. Only one extra copy is needed at
any one time, even when every packet in the old history was lost. -/
def budget (s t : State) : Prop :=
  t.loans = s.loans ∧ t.peak ≤ max s.peak (s.loans.length + 1)

/-- May be read without a new attempt. A definitively dropped packet
is available only if another copy arrived or can still arrive. -/
def available (s : State) (v : Packet) : Prop :=
  v ∈ s.seen ∨ ∃ a : Nat, (a ∈ s.pending ∨ a ∈ s.arrivals) ∧ s.copies[a]? = some v

private theorem inserted {α : Type} [BEq α] [LawfulBEq α] (a b : α) (xs : List α) :
    b ∈ xs.insert a ↔ b = a ∨ b ∈ xs := by
  simp only [List.insert]
  split
  · rename_i h
    simp at h
    exact ⟨Or.inr,fun d => d.elim (fun eq => eq.symm ▸ h) id⟩
  · exact List.mem_cons

theorem record_available {s : State} {a : Nat} {v : Packet}
    (can : a ∈ s.pending ∨ a ∈ s.arrivals) (issued : s.copies[a]? = some v) :
    available (record s a v) = available s := by
  funext w
  simp only [available,record,inserted,List.mem_filter,bne_iff_ne]
  apply propext
  constructor
  · rintro ((rfl|h) | ⟨b,(⟨hb,_⟩|rfl|hb),eq⟩)
    · exact .inr ⟨a,can,issued⟩
    · exact .inl h
    · exact .inr ⟨b,.inl hb,eq⟩
    · exact .inr ⟨_,can,eq⟩
    · exact .inr ⟨b,.inr hb,eq⟩
  · rintro (h|⟨b,h,eq⟩)
    · exact .inl (.inr h)
    · refine .inr ⟨b,?_,eq⟩
      by_cases same : b = a
      · exact .inr (.inl same)
      exact h.elim (fun hb => .inl ⟨hb,same⟩) (fun hb => .inr (.inr hb))

/-- Exactly the direct steps that need no new send or retry. -/
def free (can : Packet → Prop) : Call → Prop
  | .send _ => False
  | .localStep => True
  | .receive v => can v

/-- Prefer a received packet or a copy that can still arrive. A retry
reads the retained record and borrows a fresh copy on the current route. -/
def delivery (s : State) (v : Packet) : List Event :=
  if v ∈ s.seen then [] else
  match (s.pending ++ s.arrivals).find? (fun a => decide (s.copies[a]? = some v)) with
  | some a => [.arrive a v]
  | none => [.retry (s.copies.idxOf v), .arrive s.copies.length v, .settle s.copies.length]

private theorem deliver {s : State} (p : Program) {v : Packet}
    (hs : valid s) (sent : v ∈ s.copies) :
    ∃ u, run p s (delivery s v) = some u ∧ (delivery s v).filterMap observe = [] ∧
      view u = view s ∧ v ∈ u.seen ∧ budget s u ∧
      (available s v → available u = available s ∧ u.peak = s.peak) := by
  unfold delivery
  split
  · rename_i hv
    exact ⟨s,rfl,rfl,rfl,hv,⟨rfl,Nat.le_max_left ..⟩,fun _ => ⟨rfl,rfl⟩⟩
  next unseen =>
    split
    · rename_i a found
      have can := List.mem_append.mp (List.mem_of_find?_eq_some found)
      have eq : s.copies[a]? = some v := by simpa using List.find?_some found
      exact ⟨record s a v,by simp [run,step,can,eq],rfl,rfl,
        (inserted ..).mpr (.inl rfl),⟨rfl,Nat.le_max_left ..⟩,
        fun _ => ⟨record_available can eq,rfl⟩⟩
    · rename_i missing
      have unavailable : ¬available s v := by
        rintro (h|⟨a,ha,eq⟩)
        · exact unseen h
        · exact List.find?_eq_none.mp missing a (List.mem_append.mpr ha) (decide_eq_true eq)
      have lt := List.idxOf_lt_length_iff.mpr sent
      have eq := (List.getElem?_eq_getElem lt).trans (congrArg some (List.getElem_idxOf lt))
      obtain ⟨u,hu,obs,seen,loans,peak⟩ := flush p s v hs
      refine ⟨u,?_,rfl,obs.trans ?_,seen,⟨loans,Nat.le_of_eq peak⟩,fun h => (unavailable h).elim⟩
      · rw [run,show step p s (.retry (s.copies.idxOf v)) = some (issue s v) by simp [step,eq]]
        exact hu
      · simp only [view,issue,entered (s:=s) sent]

def commands (s : State) (r : Nat) : Call → List Event
  | .localStep => [.call r]
  | .send v => [.call r, .arrive s.copies.length v, .settle s.copies.length]
  | .receive v => delivery s v ++ [.call r]

/-- Build a physical schedule for the requested role order. Every command
is replayed through the same transition function as the original trace. -/
def script (p : Program) (s : State) : List Nat → Option (List Event × State)
  | [] => some ([],s)
  | r :: rs => do
    let i ← s.pc[r]?
    let op ← (← p[r]?)[i]?
    let es := commands s r op
    let u ← run p s es
    let (fs,t) ← script p u rs
    return (es ++ fs,t)

theorem implement_step {p : Program} {s : State} {y : View} {r i : Nat}
    {row : List Call} {op : Call} (hs : valid s) (hi : s.pc[r]? = some i)
    (hr : p[r]? = some row) (ho : row[i]? = some op) (act : Performs (view s) r op y) :
    ∃ t, run p s (commands s r op) = some t ∧ (commands s r op).filterMap observe = [r] ∧
      view t = y ∧ budget s t ∧
      (free (available s) op → available t = available s ∧ t.peak = s.peak) := by
  let next := {s with pc := s.pc.set r (i+1)}
  cases act with
  | localStep =>
    refine ⟨next,?_,rfl,?_,⟨rfl,Nat.le_max_left ..⟩,fun _ => ⟨rfl,rfl⟩⟩
    · simp [commands,run,step,invoke,hi,hr,ho,next]
    · simp [next,view,direct,hi]
  | send v =>
    obtain ⟨t,ht,eq,_,loans,peak⟩ := flush p next v hs
    refine ⟨t,?_,rfl,eq.trans ?_,⟨loans,Nat.le_of_eq peak⟩,fun h => False.elim h⟩
    · rw [commands,run,show step p s (.call r) = some (issue next v) by
        simp [step,invoke,hi,hr,ho,next]]
      exact ht
    · simp [view,issue,direct,next,hi]
  | receive v sent first =>
    obtain ⟨u,hu,silent,eq,arrived,b,quiet⟩ := deliver p hs sent
    have pos : u.pc = s.pc := congrArg View.pc eq
    have fresh : v.edge ∉ u.consumed := by
      change ¬(view u).consumed v.edge
      rw [eq]
      exact first
    let t := {u with pc := s.pc.set r (i+1), consumed := v.edge :: u.consumed}
    refine ⟨t,?_,?_,?_,b,quiet⟩
    · rw [commands,append,hu]
      simp [run,step,invoke,pos,hi,hr,ho,arrived,fresh,t,guard]
    · simp [commands,silent,observe]
    · have a : view t = {view u with pc := s.pc.set r (i+1), consumed := fun a => a = v.edge ∨ (view u).consumed a} := by
          simp [view,t]
      rw [a,eq]
      simp [view,direct,hi]

theorem implement {p : Program} {x y : View} {rs : List Nat} (h : Plays p x rs y)
    {s : State} (hs : valid s) (hx : view s = x) :
    ∃ es t, script p s rs = some (es,t) ∧ run p s es = some t ∧
      es.filterMap observe = rs ∧ view t = y ∧ budget s t := by
  induction h generalizing s with
  | nil _ => exact ⟨[],s,rfl,rfl,rfl,hx,rfl,Nat.le_max_left ..⟩
  | @cons x y z r rs one _ ih =>
    rw [← hx] at one
    obtain ⟨i,row,op,hi,hr,ho,act⟩ := one
    change s.pc[r]? = some i at hi
    obtain ⟨u,he,roles,eq,b,_⟩ := implement_step hs hi hr ho act
    obtain ⟨fs,t,hf,path,rest,out,g⟩ := ih (safe_prefix hs he).1 eq
    refine ⟨commands s r op ++ fs,t,?_,by rw [append,he]; exact path,
      by simp [roles,rest],out,g.1.trans b.1,?_⟩
    · simp [script,hi,hr,ho,he,hf]
    · have k := g.2
      rw [b.1] at k
      exact Nat.le_trans k (Nat.max_le.mpr ⟨b.2,Nat.le_max_right ..⟩)

/-- A prefix with many active providers, losses and retries and one with
none admit precisely the same finite continuations at equal views. -/
theorem eliminate {p : Program} {s : State} {past : List Event}
    (h : run p (start p) past = some s) (rs : List Nat) (y : View) :
    Plays p (view s) rs y ↔
      ∃ es t, run p s es = some t ∧ es.filterMap observe = rs ∧ view t = y ∧ budget s t := by
  constructor
  · intro h'
    obtain ⟨es,t,_,ok⟩ := implement h' (unique h) rfl
    exact ⟨es,t,ok⟩
  rintro ⟨es,t,ok,rfl,rfl,_⟩
  exact (erase_run (erase_run (by simp [authentic,start]) h).1 ok).2

/-- Change routes while there are physical debts. Keep their custodians,
reproduce the *whole* role sequence and the same set of issued packets,
and settle all newly issued copies. -/
theorem replace {p : Program} {s t u : State} {a b es : List Event}
    (left : run p (start p) a = some s) (right : run p (start p) b = some t)
    (same : view s = view t) (suffix : run p s es = some u) :
    ∃ fs v, run p t (.switch (owners t) :: fs) = some v ∧
      fs.filterMap observe = es.filterMap observe ∧ view v = view u ∧ budget t v := by
  have plays := (erase_run (erase_run (by simp [authentic,start]) left).1 suffix).2
  let next := {t with route := t.route+1}
  obtain ⟨fs,v,_,ok,roles,eq,loans⟩ :=
    implement plays (s:=next) (show valid t from unique right) (show view t = view s from same.symm)
  exact ⟨fs,v,by rw [run,least]; exact ok,roles,eq,loans⟩

theorem replay_direct {plan : Schedule} {rows : List Cut.Row}
    {es : List Event} {s : State} (h : replay plan rows es = some s) :
    ∃ p, program plan rows = some p ∧ Plays p (view (start p)) (es.filterMap observe) (view s) := by
  simp only [replay,bind,Option.bind_eq_some_iff] at h
  obtain ⟨p,hp,t,ht,_,_,e⟩ := h
  cases e
  exact ⟨p,hp,(erase_run (by simp [authentic,start]) ht).2⟩

end Koto.Port.Transport
