import Proof.TransportCut

/-! Provisioning a finite continuation without waiting for earlier loans.
    The cost is a number of borrowed copies, independent of their sizes. -/

namespace Koto.Port.Transport.Capacity

/-- Either a step issues a new copy, retires an old one, or preserves
the entire list of loans and the log of issues. -/
private theorem movement {p : Program} {s u : State} {e : Event}
    (ok : step p s e = some u) :
    s.peak ≤ u.peak ∧
    (s.loans.length+1 ≤ u.peak ∨ (∃ a, e = .settle a) ∨
      (u.copies = s.copies ∧ u.loans = s.loans)) := by
  cases e with
  | call r =>
    simp only [step,invoke,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,op,_,h⟩ := ok
    cases op with
    | localStep => cases h; exact ⟨Nat.le_refl _,.inr (.inr ⟨rfl,rfl⟩)⟩
    | send v => cases h; exact ⟨Nat.le_max_left ..,.inl (Nat.le_max_right ..)⟩
    | receive v =>
      obtain ⟨_,_,ht⟩ := Option.bind_eq_some_iff.mp h
      cases ht
      exact ⟨Nat.le_refl _,.inr (.inr ⟨rfl,rfl⟩)⟩
  | retry a =>
    simp [step,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact ⟨Nat.le_max_left ..,.inl (Nat.le_max_right ..)⟩
  | settle a =>
    simp [step] at ok
    obtain ⟨_,rfl⟩ := ok
    exact ⟨Nat.le_refl _,.inr (.inl ⟨a,rfl⟩)⟩
  | switch ks | arrive a v | drop a =>
    simp only [step] at ok
    split at ok <;> cases ok <;> exact ⟨Nat.le_refl _,.inr (.inr ⟨rfl,rfl⟩)⟩

private theorem monotone {p : Program} {s t : State} {es : List Event}
    (ok : run p s es = some t) : s.peak ≤ t.peak := by
  induction es generalizing s with
  | nil => cases ok; exact Nat.le_refl _
  | cons e es ih =>
    obtain ⟨u,hu,ht⟩ := Option.bind_eq_some_iff.mp ok
    exact Nat.le_trans (movement hu).1 (ih ht)

inductive Fits (p : Program) (can : Packet → Prop) : View → List Nat → View → Prop where
  | nil (x : View) : Fits p can x [] x
  | cons {x y z : View} {r i : Nat} {rs : List Nat} {row : List Call} {op : Call} :
      x.pc[r]? = some i → p[r]? = some row → row[i]? = some op →
      Performs x r op y → free can op → Fits p can y rs z → Fits p can x (r::rs) z

private theorem quiet {p : Program} {x y : View} {rs : List Nat} {can : Packet → Prop}
    (h : Fits p can x rs y) {s : State} (hs : valid s) (hx : view s = x) (ha : available s = can) :
    ∃ es t, script p s rs = some (es,t) ∧ run p s es = some t ∧ es.filterMap observe = rs ∧
      view t = y ∧ t.loans = s.loans ∧ t.peak = s.peak := by
  induction h generalizing s with
  | nil _ => exact ⟨[],s,rfl,rfl,rfl,hx,rfl,rfl⟩
  | @cons x y z r i rs row op hi hr ho act no _ ih =>
    rw [← hx] at hi act
    change s.pc[r]? = some i at hi
    rw [← ha] at no
    obtain ⟨u,ok,roles,eq,b,small⟩ := implement_step hs hi hr ho act
    obtain ⟨avail,peak⟩ := small no
    obtain ⟨fs,t,done,path,roles',eq',loans',peak'⟩ :=
      ih (safe_prefix hs ok).1 eq (avail.trans ha)
    exact ⟨commands s r op ++ fs,t,by simp [script,hi,hr,ho,ok,done],
      by rw [append,ok]; exact path,by simp [roles,roles'],eq',loans'.trans b.1,peak'.trans peak⟩

private theorem without_room {p : Program} {s u : State} {e : Event}
    {can : Packet → Prop} {y : View} {rs : List Nat}
    (ok : step p s e = some u) (full : u.peak ≤ s.loans.length)
    (hs : authentic s) (eligible : ∀ v, available s v → can v)
    (later : Fits p can (view u) rs y) :
    Fits p can (view s) (([e].filterMap observe) ++ rs) y := by
  have act := (erase_step hs ok).2
  cases e with
  | call r =>
    obtain ⟨i,row,op,hi,hr,ho,h⟩ := act
    refine .cons hi hr ho h ?_ later
    cases op with
    | localStep => trivial
    | receive v => exact eligible v (.inl (receive hi (Option.bind_eq_some_iff.mpr ⟨row,hr,ho⟩) ok).1)
    | send v =>
      change s.pc[r]? = some i at hi
      simp [step,invoke,hi,hr,ho] at ok
      subst u
      simp [issue] at full; omega
  | retry a =>
    simp [step,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,rfl⟩ := ok
    simp [issue] at full; omega
  | _ => simp only at act; rw [act] at later; exact later

theorem necessary {p : Program} {s t : State} {es : List Event} {can : Packet → Prop}
    (hs : valid s) (honest : authentic s) (ok : run p s es = some t)
    (keep : t.loans = s.loans) (limit : t.peak ≤ s.loans.length)
    (eligible : ∀ v, available s v → can v) :
    Fits p can (view s) (es.filterMap observe) (view t) := by
  induction es generalizing s with
  | nil => cases ok; exact .nil _
  | cons e es ih =>
    obtain ⟨u,hu,ht⟩ := Option.bind_eq_some_iff.mp ok
    have full := Nat.le_trans (monotone ht) limit
    have loans : u.loans = s.loans := by
      rcases (movement hu).2 with extra|⟨a,rfl⟩|⟨_,eq⟩
      · omega
      · have no := no_reuse hs hu ht
        simp only [step,keep] at hu no
        split at hu
        · rename_i live
          simp [live] at no
        · contradiction
      · exact eq
    have sub : ∀ v, available u v → can v := by
      intro w hm
      apply eligible
      cases e with
      | call r =>
        simp only [step,invoke,bind,Option.bind_eq_some_iff] at hu
        obtain ⟨_,_,_,_,op,_,h⟩ := hu
        cases op with
        | localStep => cases h; exact hm
        | send v => cases h; simp [issue] at full; omega
        | receive v =>
          obtain ⟨_,_,ht'⟩ := Option.bind_eq_some_iff.mp h
          cases ht'
          exact hm
      | retry a =>
        simp [step,bind,Option.bind_eq_some_iff] at hu
        obtain ⟨_,_,rfl⟩ := hu
        simp [issue] at full; omega
      | arrive a v =>
        simp [step] at hu
        obtain ⟨⟨ha,hv⟩,rfl⟩ := hu
        rwa [record_available ha hv] at hm
      | drop a =>
        simp [step] at hu
        obtain ⟨_,rfl⟩ := hu
        simp only [available,List.mem_filter] at hm
        rcases hm with seen|⟨b,hb,copy⟩
        · exact .inl seen
        · exact .inr ⟨b,hb.imp And.left id,copy⟩
      | switch ks | settle a =>
        simp only [step] at hu
        split at hu <;> cases hu <;> exact hm
    have tail := ih (safe_step hs hu).1 (erase_step honest hu).1 ht
      (keep.trans loans.symm) (by rw [loans]; exact limit) sub
    rw [show e :: es = [e] ++ es from rfl,List.filterMap_append]
    exact without_room hu full honest eligible tail

/-- For an arbitrary finite continuation, exactly when can its
realization fit a given provider capacity? -/
theorem capacity_iff {p : Program} {s : State} {past : List Event} {rs : List Nat} {y : View}
    (history : run p (start p) past = some s)
    (play : Plays p (view s) rs y) (limit : Nat) :
    (∃ es t, run p s es = some t ∧ es.filterMap observe = rs ∧
      view t = y ∧ t.loans = s.loans ∧ t.peak ≤ limit) ↔
    s.peak ≤ limit ∧ (s.loans.length < limit ∨ Fits p (available s) (view s) rs y) := by
  constructor
  · rintro ⟨es,t,ok,rfl,rfl,keep,b⟩
    refine ⟨Nat.le_trans (monotone ok) b,?_⟩
    by_cases room : s.loans.length < limit
    · exact .inl room
    exact .inr (necessary (unique history) (erase_run (by simp [authentic,start]) history).1
      ok keep (by omega) (fun _ => id))
  · rintro ⟨peak,room|quiet⟩
    · obtain ⟨es,t,ok,word,eq,keep,b⟩ := (eliminate history rs y).mp play
      exact ⟨es,t,ok,word,eq,keep,Nat.le_trans b (Nat.max_le.mpr ⟨peak,room⟩)⟩
    · obtain ⟨es,t,_,ok,word,eq,keep,b⟩ := Capacity.quiet quiet (unique history) rfl rfl
      exact ⟨es,t,ok,word,eq,keep,by rw [b]; exact peak⟩

private theorem unchanged {p : Program} {x y : View} {rs : List Nat} {can : Packet → Prop}
    (h : Fits p can x rs y) : y.issued = x.issued := by
  induction h with
  | nil => rfl
  | cons _ _ _ action permit _ ih =>
    rw [ih]
    cases action with
    | send _ => exact False.elim permit
    | _ => rfl

/-- The least peak across all successful realizations of this direct
continuation. The next word issues a new packet. -/
theorem optimal {p : Program} {s : State} {past : List Event} {rs : List Nat} {y : View}
    (history : run p (start p) past = some s)
    (play : Plays p (view s) rs y)
    (fresh : ∃ v, y.issued v ∧ ¬ (view s).issued v) (limit : Nat) :
    (∃ es t, run p s es = some t ∧ es.filterMap observe = rs ∧
      view t = y ∧ t.loans = s.loans ∧ t.peak ≤ limit) ↔
    max s.peak (s.loans.length+1) ≤ limit := by
  rw [capacity_iff history play]
  have notFree : ¬ Fits p (available s) (view s) rs y := by
    intro h
    obtain ⟨v,hv,no⟩ := fresh
    rw [unchanged h] at hv
    exact no hv
  rw [or_iff_left notFree,Nat.max_le]
  rfl

/-- The local calls between two positions, independent of their global order. -/
private def interval (p : Program) (can : Packet → Prop) (x z : View) :=
  ∀ (row : List Call) (r : Nat) (op : Call) (i : Nat), p[r]? = some row → row[i]? = some op →
    x.pc[r]?.getD 0 ≤ i → i < z.pc[r]?.getD 0 → free can op

private theorem next_pos {x y : View} {r i : Nat} {op : Call}
    (here : x.pc[r]? = some i) (step : Performs x r op y) (k : Nat) :
    y.pc[k]?.getD 0 = x.pc[k]?.getD 0 + if k = r then 1 else 0 := by
  have eq : y.pc = direct x.pc r := by cases step <;> rfl
  have lt : r < x.pc.length := (List.getElem?_eq_some_iff.mp here).choose
  rw [eq]
  by_cases same : k = r
  · subst k; simp [direct,lt]
  · simp [direct,here,same,Ne.symm same]

private theorem forward {p : Program} {x z : View} {rs : List Nat}
    (h : Plays p x rs z) (r : Nat) : x.pc[r]?.getD 0 ≤ z.pc[r]?.getD 0 := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons a _ ih =>
    obtain ⟨_,_,_,here,_,_,step⟩ := a
    rw [next_pos here step] at ih
    omega

private theorem intervals {p : Program} {x z : View} {rs : List Nat} {can : Packet → Prop}
    (play : Plays p x rs z) : Fits p can x rs z ↔ interval p can x z := by
  constructor
  · intro fit
    clear play
    induction fit with
    | nil => intro _ _ _ _ _ _ lo hi; omega
    | @cons x y z r i rs row op here seat call step permit _ ih =>
      intro l k a j hk hj lo hi
      by_cases later : y.pc[k]?.getD 0 ≤ j
      · exact ih l k a j hk hj later hi
      rw [next_pos here step] at later
      have kr : k = r := by split at later <;> first | assumption | omega
      subst k
      simp [here] at later lo
      have ji : j = i := by omega
      subst j
      rw [seat] at hk
      cases hk
      rw [call] at hj
      cases hj
      exact permit
  · induction play with
    | nil => exact fun _ => .nil _
    | @cons x y z r rs act path ih =>
      obtain ⟨i,row,op,here,seat,call,step⟩ := act
      intro ok
      refine .cons here seat call step (ok row r op i seat call (by simp [here]) ?_) (ih ?_)
      · have h := forward path r
        rw [next_pos here step] at h
        simp [here] at h
        omega
      · intro l k a j hk hj lo hi
        rw [next_pos here step] at lo
        exact ok l k a j hk hj (by omega) hi

private def covered (s : State) : Call → Bool
  | .localStep => true
  | .send _ => false
  | .receive v => decide (v ∈ s.seen) ||
      (s.pending ++ s.arrivals).any (fun a => decide (s.copies[a]? = some v))

private theorem covers (s : State) (op : Call) :
    covered s op = true ↔ free (available s) op := by
  cases op <;> simp [covered, free, available, List.any_eq_true, or_and_right, exists_or]

/-- Does every role reach its requested position without a new copy?
The caller supplies a logically feasible continuation. -/
def scan (p : Program) (s : State) (goal : List Nat) : Bool :=
  p.zipIdx.all fun (row,r) => row.zipIdx.all fun (op,i) =>
    if s.pc[r]?.getD 0 ≤ i ∧ i < goal[r]?.getD 0 then covered s op else true

private theorem scan_iff (p : Program) (s : State) (z : View) :
    scan p s z.pc = true ↔ interval p (available s) (view s) z := by
  simp only [scan, List.all_eq_true, Prod.forall, List.mk_mem_zipIdx_iff_getElem?, interval, view]
  constructor
  · intro h row r op i hr hi lo up
    simpa [lo,up,covers] using h row r hr op i hi
  · intro h row r hr op i hi
    split
    · rename_i b
      exact (covers ..).mpr (h row r op i hr hi b.1 b.2)
    · rfl

/-- The minimum peak is the same for every legal interleaving between
these positions. Only the initial physical state enters the scan. -/
def minimum (p : Program) (s : State) (goal : List Nat) : Nat :=
  if scan p s goal then s.peak else max s.peak (s.loans.length + 1)

theorem minimum_iff {p : Program} {s : State} {past : List Event} {rs : List Nat} {y : View}
    (history : run p (start p) past = some s)
    (play : Plays p (view s) rs y) (limit : Nat) :
    (∃ es t, run p s es = some t ∧ es.filterMap observe = rs ∧
      view t = y ∧ t.loans = s.loans ∧ t.peak ≤ limit) ↔
    minimum p s y.pc ≤ limit := by
  rw [capacity_iff history play,intervals play,← scan_iff,minimum]
  cases h : scan p s y.pc <;> simp [Nat.max_le] <;> omega

/-- Start another route with exactly the outstanding owners. The returned
events are a possible service schedule, separate from all observations. -/
def resume (p : Program) (s : State) (rs : List Nat) : Option (List Event × State) := do
  let (es,t) ← script p {s with route := s.route + 1} rs
  return (.switch (owners s) :: es,t)

/-- Every admissible role order has an executable realization, even if all
copies sent before the switch are lost and all their loans are still live. -/
theorem total {p : Program} {s : State} {past : List Event} {rs : List Nat} {y : View}
    (history : run p (start p) past = some s) (play : Plays p (view s) rs y) :
    ∃ es t, resume p s rs = some (es,t) ∧ view t = y := by
  obtain ⟨fs,t,ok,_,_,eq,_⟩ :=
    implement play (s:={s with route := s.route + 1}) (show valid s from unique history) rfl
  exact ⟨.switch (owners s) :: fs,t,by simp [resume,ok],eq⟩

private theorem script_ok {p : Program} {s t : State} {rs : List Nat} {es : List Event}
    (h : script p s rs = some (es,t)) : run p s es = some t ∧ es.filterMap observe = rs := by
  induction rs generalizing s es with
  | nil =>
    simp [script] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    simp only [script,bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,op,_,u,first,⟨fs,v⟩,rest,eq⟩ := h
    cases eq
    have calls : (commands s r op).filterMap observe = [r] := by
      cases op with
      | receive v =>
        simp only [commands,delivery]
        split
        · rfl
        · split <;> rfl
      | _ => rfl
    obtain ⟨path,order⟩ := ih rest
    exact ⟨by rw [append,first]; exact path,by simp [calls,order]⟩

/-- The emitted route attains the least peak even against competitors
which interleave the remaining calls differently or stay on the old route.
All proposals keep the inherited loans and end at the same positions. -/
theorem resume_optimal {p : Program} {s t : State} {past es : List Event} {rs : List Nat}
    (history : run p (start p) past = some s) (result : resume p s rs = some (es,t)) :
    run p s es = some t ∧ es.filterMap observe = rs ∧ t.loans = s.loans ∧
    t.peak = minimum p s t.pc ∧
    ∀ fs u, run p s fs = some u → u.pc = t.pc → u.loans = s.loans → t.peak ≤ u.peak := by
  let start' := {s with route := s.route + 1}
  obtain ⟨⟨tail,v⟩,built,eq⟩ := Option.bind_eq_some_iff.mp result
  cases eq
  obtain ⟨path,roles⟩ := script_ok built
  have ok : run p s (.switch (owners s) :: tail) = some t := by rw [run,least]; exact path
  have auth := (erase_run (by simp [authentic,start]) history).1
  have play := (erase_run auth ok).2
  change Plays p (view s) (tail.filterMap observe) (view t) at play
  rw [roles] at play
  have valid' : valid start' := show valid s from unique history
  obtain ⟨fs,u,computed,_,_,_,keep,bound⟩ := implement play valid' rfl
  rw [built] at computed
  cases computed
  have lower : minimum p s t.pc ≤ t.peak :=
    (minimum_iff history play t.peak).mp ⟨_,t,ok,roles,rfl,keep,Nat.le_refl _⟩
  have upper : t.peak ≤ minimum p s t.pc := by
    unfold minimum
    split
    · rename_i fits
      have fit := (intervals play).mpr ((scan_iff p s (view t)).mp fits)
      obtain ⟨_,_,quietRun,_,_,_,_,peak⟩ := quiet fit valid' rfl rfl
      rw [built] at quietRun
      cases quietRun
      exact Nat.le_of_eq peak
    · exact bound
  refine ⟨ok,roles,keep,Nat.le_antisymm upper lower,?_⟩
  intro other u path' pos held
  apply Nat.le_trans upper
  rw [← pos]
  exact (minimum_iff history (erase_run auth path').2 u.peak).mp
    ⟨_,u,path',rfl,rfl,held,Nat.le_refl _⟩

section Reply

private def message : Packet := ⟨0,2⟩
private def pair : Program := [[.send message],[.receive message]]
private def waiting := issue {pc := [1,0]} message
private def lost := {waiting with pending := []}
private def endView : View := ⟨[1,1],(view waiting).issued,fun a => a = 0 ∨ (view waiting).consumed a⟩

private theorem read : Plays pair (view waiting) [1] endView :=
  .cons ⟨0,[.receive message],_,rfl,rfl,rfl,
    .receive message (by simp [view,waiting,issue]) (by simp [view,waiting,issue])⟩ (.nil _)

private def withOneCopy (s : State) :=
  ∃ es t, run pair s es = some t ∧ es.filterMap observe = [1] ∧
    view t = endView ∧ t.loans = s.loans ∧ t.peak ≤ 1

/-- One send, then one receive. A definite drop leaves the same logical
position and outstanding debt, but changes the least required capacity. -/
theorem pending_or_lost : view waiting = view lost ∧ waiting.loans = lost.loans ∧
    withOneCopy waiting ∧ ¬ withOneCopy lost := by
  have before : run pair (start pair) [.call 0] = some waiting := by decide
  have after : run pair (start pair) [.call 0,.drop 0] = some lost := by decide
  exact ⟨rfl,rfl,(minimum_iff before read 1).mpr (by decide),
    fun h => (by decide : ¬ minimum pair lost endView.pc ≤ 1) ((minimum_iff after read 1).mp h)⟩

end Reply

end Koto.Port.Transport.Capacity
