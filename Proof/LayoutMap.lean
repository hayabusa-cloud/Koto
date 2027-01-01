import Proof.GraphMinimum
import Proof.Installed

/-! A functional map of instruction addresses determines every resume row. -/
namespace Koto.LayoutMap

open Branch (Code Instruction Program Represents)
open BehavioralRelocation (edge follow Eligible table)

def translate (f : Nat → Nat) : Instruction → Instruction
  | .ret v => .ret v
  | .action a j => .action a (f j)
  | .receive y n => .receive (f y) (f n)

def checks (old new : Code) (f : Nat → Nat) : Bool :=
  f 0 == 0 && (List.range old.length).all fun i => (old[i]?).map (translate f) == new[f i]?

private theorem atRow (ok : checks old new f = true) (row : old[i]? = some op) :
    new[f i]? = some (translate f op) := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp row
  simp only [checks, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
  have h := ok.2 i bound
  simpa [row] using h.symm

private theorem carries (ok : checks old new f = true) (rep : Represents old i p) :
    Represents new (f i) p := by
  induction rep with
  | pure row => exact .pure (atRow ok row)
  | seq row _ ih => exact .seq (atRow ok row) ih
  | receive row _ _ iy ino => exact .receive (atRow ok row) iy ino

private theorem move_edge (ok : checks old new f = true) (h : edge old i a b = some j) :
    edge new (f i) a b = some (f j) := by
  cases row : old[i]? with
  | none => simp [edge,row] at h
  | some op =>
    have dst := atRow ok row
    cases op with
    | ret => simp [edge,row] at h
    | action act k =>
      by_cases eq : act = a <;> simp_all [edge,translate]
    | receive y n =>
      by_cases eq : a = .recv .bool <;> cases b <;> simp_all [edge,translate]

private theorem move_word (ok : checks old new f = true) (word : List (Sequence.Action × Bool))
    (arrives : follow old i word = some j) : follow new (f i) word = some (f j) := by
  induction word generalizing i with
  | nil => simpa [follow] using congrArg (Option.map f) arrives
  | cons ab rest ih =>
    obtain ⟨k,step,tail⟩ := Option.bind_eq_some_iff.mp arrives
    simpa [follow,move_edge ok step] using ih tail

private theorem reachable (rep : Represents old i p) (hit : pc ∈ EndpointImage.addresses old i p) :
    ∃ word rest, follow old i word = some pc ∧ Represents old pc rest := by
  induction rep with
  | pure row =>
    simp only [EndpointImage.addresses,List.mem_singleton] at hit
    cases hit
    exact ⟨[],_,rfl,.pure row⟩
  | @seq i k p a row tail ih =>
    simp only [EndpointImage.addresses,row,List.mem_cons] at hit
    rcases hit with rfl | child
    · exact ⟨[],_,rfl,.seq row tail⟩
    · obtain ⟨w,r,arrival,rep⟩ := ih child
      exact ⟨(a,false)::w,r,by simpa [follow,edge,row] using arrival,rep⟩
  | @receive i y p n q row yes no iy ino =>
    simp only [EndpointImage.addresses,row,List.mem_cons,List.mem_append] at hit
    rcases hit with rfl | left | right
    · exact ⟨[],_,rfl,.receive row yes no⟩
    · obtain ⟨w,r,arrival,rep⟩ := iy left
      exact ⟨(.recv .bool,true)::w,r,by simpa [follow,edge,row] using arrival,rep⟩
    · obtain ⟨w,r,arrival,rep⟩ := ino right
      exact ⟨(.recv .bool,false)::w,r,by simpa [follow,edge,row] using arrival,rep⟩

/-- A covered address has one eligible destination, even if several paths
arrive there or several old addresses share the same destination. -/
theorem eligible (left : Represents old 0 p) (right : Represents new 0 q)
    (ok : checks old new f = true) (hit : pc ∈ EndpointImage.addresses old 0 p) :
    Eligible old new p q pc dst ↔ dst = f pc := by
  have entry : f 0 = 0 := by
    simp only [checks, Bool.and_eq_true, beq_iff_eq] at ok
    exact ok.1
  rw [BehavioralRelocation.eligible_iff left right]
  constructor
  · rintro ⟨w,_,_,l,r,_,_,_⟩
    have h := move_word ok w l
    rw [entry, r] at h
    exact Option.some.inj h
  · rintro rfl
    obtain ⟨w,r,arrival,rep⟩ := reachable left hit
    exact ⟨w,r,r,arrival,by simpa only [entry] using move_word ok w arrival,
      rep,carries ok rep,fun _ => rfl⟩

/-- Rendering the checked map gives exactly the exhaustive ordered table. -/
theorem table_eq (left : Represents old 0 p) (right : Represents new 0 q)
    (ok : checks old new f = true) (covered : EndpointImage.covers old p = true) :
    (List.range old.length).map (fun i => some (f i)) = table old new p q := by
  have length : (table old new p q).length = old.length := by simp [table]
  apply List.ext_getElem?
  intro i
  by_cases h : i < old.length
  · have row := eligible (dst := f i) left right ok (EndpointImage.covers_iff.mp covered i h)
    have bound : i < (table old new p q).length := length ▸ h
    have found := List.getElem?_eq_getElem bound
    cases val : (table old new p q)[i] with
    | none =>
      rw [val] at found
      exact False.elim ((BehavioralRelocation.missing_iff h |>.mp found) (f i) (row.mpr rfl))
    | some dst =>
      rw [val] at found
      have eq := (eligible left right ok (EndpointImage.covers_iff.mp covered i h)).mp
        (BehavioralRelocation.selected found)
      simp [found,h,eq]
  · simp [List.getElem?_eq_none (by omega : (table old new p q).length ≤ i),h]

/-- A trace position carries enough information for reindexing exactly
    when all histories that reach it agree on their destination. -/
def Determines (old new : Code) : Prop :=
  ∀ ⦃x y i⦄, follow old 0 x = some i → follow old 0 y = some i →
    follow new 0 x = follow new 0 y

private theorem paired (left : Represents old i p) (right : Represents new j p)
    (arrival : follow old i w = some pc) :
    ∃ dst q, follow new j w = some dst ∧ Represents old pc q ∧ Represents new dst q := by
  induction left generalizing j w pc with
  | pure row =>
    cases w with
    | nil => cases Option.some.inj arrival; exact ⟨_,_,rfl,.pure row,right⟩
    | cons ab rest => simp [follow,edge,row] at arrival
  | @seq i k p a row tail ih =>
    cases w with
    | nil => cases Option.some.inj arrival; exact ⟨_,_,rfl,.seq row tail,right⟩
    | cons ab rest =>
      cases right with
      | seq other child =>
        rcases ab with ⟨act,bit⟩
        by_cases eq : a = act
        · subst act
          simpa [follow,edge,other] using ih child (w := rest) (pc := pc)
            (by simpa [follow,edge,row] using arrival)
        · simp [follow,edge,row,eq] at arrival
  | @receive i y p n q row yes no iy ino =>
    cases w with
    | nil => cases Option.some.inj arrival; exact ⟨_,_,rfl,.receive row yes no,right⟩
    | cons ab rest =>
      cases right with
      | receive other l r =>
        rcases ab with ⟨act,bit⟩
        by_cases eq : act = .recv .bool
        · subst act
          cases bit
          · simpa [follow,edge,other] using ino r (w := rest) (pc := pc)
              (by simpa [follow,edge,row] using arrival)
          · simpa [follow,edge,other] using iy l (w := rest) (pc := pc)
              (by simpa [follow,edge,row] using arrival)
        · simp [follow,edge,row,eq] at arrival

private theorem extend (arrival : follow g i w = some j) (a : Sequence.Action) (b : Bool) :
    follow g i (w ++ [(a,b)]) = edge g j a b := by
  induction w generalizing i with
  | nil => cases Option.some.inj arrival; simp [follow]
  | cons x xs ih =>
    obtain ⟨_,step,tail⟩ := Option.bind_eq_some_iff.mp arrival
    simpa [follow,step] using ih tail

/-- A row check is equivalent to translating every committed history.
    Coverage ensures the histories visit every row being checked. -/
theorem checks_iff (a : Represents old 0 p) (b : Represents new 0 p)
    (covered : EndpointImage.covers old p = true) :
    checks old new f = true ↔
      ∀ w i, follow old 0 w = some i → follow new 0 w = some (f i) := by
  constructor
  · intro ok w i h
    have entry := (Bool.and_eq_true _ _ |>.mp ok).1
    simpa only [beq_iff_eq.mp entry] using move_word ok w h
  intro track
  simp only [checks, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨(Option.some.inj (track [] 0 rfl)).symm, ?_⟩
  intro i hi
  obtain ⟨w,_,arrive,_⟩ := reachable a (EndpointImage.covers_iff.mp covered i hi)
  obtain ⟨dst,q,arrive',left,right⟩ := paired a b arrive
  cases Option.some.inj (arrive'.symm.trans (track w i arrive))
  have step (act bit k) (h : edge old i act bit = some k) :
      edge new (f i) act bit = some (f k) := by
    rw [← extend arrive' act bit]
    exact track _ _ ((extend arrive act bit).trans h)
  cases left with
  | pure row =>
    cases right with
    | pure other => simp [row,other,translate]
  | @seq _ k _ act row _ =>
    cases right with
    | seq other _ =>
      have eq := step act false k (by simp [edge,row])
      simp [edge,other] at eq
      simp [row,other,translate,eq]
  | @receive _ y _ n _ row _ _ =>
    cases right with
    | receive other _ _ =>
      have yes := step (.recv .bool) true y (by simp [edge,row])
      have no := step (.recv .bool) false n (by simp [edge,row])
      simp [edge,other] at yes no
      simp [row,other,translate,yes,no]

theorem factor_iff (a : Represents old 0 p) (b : Represents new 0 p)
    (covered : EndpointImage.covers old p = true) :
    (∃ f, checks old new f = true) ↔ Determines old new := by
  constructor
  · rintro ⟨f,ok⟩ x y i l r
    have move := (checks_iff a b covered).mp ok
    exact (move x i l).trans (move y i r).symm
  intro agree
  have existsAt (i : Nat) (hi : i < old.length) :
      ∃ j, ∀ w, follow old 0 w = some i → follow new 0 w = some j := by
    obtain ⟨w,_,r,_⟩ := reachable a (EndpointImage.covers_iff.mp covered i hi)
    obtain ⟨j,_,s,_⟩ := paired a b r
    exact ⟨j,fun _ h => (agree h r).trans s⟩
  refine ⟨fun i => if h : i < old.length then (existsAt i h).choose else 0,
    (checks_iff a b covered).mpr ?_⟩
  intro w i h
  obtain ⟨_,_,_,rep,_⟩ := paired a b h
  have bound : i < old.length := by
    cases rep with
    | pure row | seq row _ | receive row _ _ => exact (List.getElem?_eq_some_iff.mp row).choose
  simpa only [dite_eq_left bound] using (existsAt i bound).choose_spec w h

/-- A target with distinct rows gives each residual a unique address.
    Every covered representation of that program therefore maps to it. -/
theorem compact (a : Represents old 0 p) (b : Represents new 0 p)
    (covered : EndpointImage.covers old p = true) (distinct : new.Nodup) :
    ∃ f, checks old new f = true := by
  apply (factor_iff a b covered).mpr
  intro x y i l r
  obtain ⟨_,_,u,s,t⟩ := paired a b l
  obtain ⟨_,_,v,s',t'⟩ := paired a b r
  cases EndpointReplacement.unique_residual s s'
  rw [u,v,GraphMinimum.unique_address distinct t t']

theorem unique (a : Represents old 0 p) (hit : i ∈ EndpointImage.addresses old 0 p)
    (l : checks old new f = true) (r : checks old new g = true) : f i = g i := by
  obtain ⟨w,_,arrive,_⟩ := reachable a hit
  have left := move_word l w arrive
  have right := move_word r w arrive
  simp only [checks,Bool.and_eq_true,beq_iff_eq] at l r
  rw [l.1] at left
  rw [r.1] at right
  exact Option.some.inj (left.symm.trans right)

/-- Equality of positions after all committed histories is equivalent to
    literal row equality for two covered layouts of the same source. -/
theorem positions_iff (a : Represents old 0 p) (b : Represents new 0 p)
    (ca : EndpointImage.covers old p = true) (cb : EndpointImage.covers new p = true) :
    (∀ w, follow old 0 w = follow new 0 w) ↔ old = new := by
  refine ⟨fun h => ?_, by rintro rfl; exact fun _ => rfl⟩
  have f := (checks_iff (f := id) a b ca).mpr fun w _ hit => (h w).symm.trans hit
  have g := (checks_iff (f := id) b a cb).mpr fun w _ hit => (h w).trans hit
  have identity (x : Instruction) : translate id x = x := by cases x <;> rfl
  apply List.ext_getElem?
  intro i
  cases row : old[i]? with
  | some x => simpa only [id_eq,identity] using (atRow f row).symm
  | none =>
    cases col : new[i]? with
    | none => rfl
    | some x => have := atRow g col; simp [row] at this

/-- Every covered destination has a preimage, so an address map can
    merge rows but can never need more destination rows. -/
theorem size (a : Represents old 0 p) (b : Represents new 0 p)
    (covered : EndpointImage.covers new p = true) (ok : checks old new f = true) :
    new.length ≤ old.length := by
  have subset : List.range new.length ⊆ (List.range old.length).map f := by
    intro j hj
    obtain ⟨w,_,h,_⟩ := reachable b (EndpointImage.covers_iff.mp covered j (List.mem_range.mp hj))
    obtain ⟨i,_,hit,_,rep⟩ := paired b a h
    have atJ := move_word ok w hit
    have entry := (Bool.and_eq_true _ _ |>.mp ok).1
    rw [beq_iff_eq.mp entry] at atJ
    refine List.mem_map.mpr ⟨i,List.mem_range.mpr ?_,Option.some.inj (atJ.symm.trans h)⟩
    cases rep with
    | pure row | seq row _ | receive row _ _ => exact (List.getElem?_eq_some_iff.mp row).choose
  simpa using List.nodup_range.length_le_of_subset subset

open Installed (drive)
open EndpointTarget (Row)

private theorem next_map (rep : Represents old i p) (ok : checks old new f = true)
    (slots : Installed.Slots) (e : BranchExecution.Event) :
    Installed.next (EndpointTarget.table new) slots (f i) e =
      (Installed.next (EndpointTarget.table old) slots i e).map f := by
  cases e with
  | host => rfl
  | poll a r =>
    obtain ⟨op,row⟩ : ∃ op, old[i]? = some op := by
      cases rep with
      | pure row | seq row _ | receive row _ _ => exact ⟨_,row⟩
    have dst := atRow ok row
    cases op <;>
      simp only [Installed.next,EndpointTarget.fetch_some row,EndpointTarget.fetch_some dst,
        Option.bind_eq_bind,Option.bind_some,translate,EndpointTarget.row,Row.next] <;>
      simp [guard] <;> split <;> first | rfl | simp [apply_ite f]

private theorem next_rep (rep : Represents old i p)
    (step : Installed.next (EndpointTarget.table old) slots i e = some j) :
    ∃ q, Represents old j q := by
  cases e with
  | host => cases Option.some.inj step; exact ⟨_,rep⟩
  | poll act r =>
    simp only [Installed.next, Option.bind_eq_bind, Option.bind_eq_some_iff] at step
    obtain ⟨row,fetch,_,_,eq⟩ := step
    cases Option.some.inj eq
    cases rep with
    | pure ins =>
      cases Option.some.inj ((EndpointTarget.fetch_some ins).symm.trans fetch)
      exact ⟨_,by simpa [Row.next,EndpointTarget.row] using Represents.pure ins⟩
    | seq ins tail =>
      cases Option.some.inj ((EndpointTarget.fetch_some ins).symm.trans fetch)
      simp only [Row.next,EndpointTarget.row,ite_self]
      split
      · exact ⟨_,tail⟩
      · exact ⟨_,.seq ins tail⟩
    | receive ins yes no =>
      cases Option.some.inj ((EndpointTarget.fetch_some ins).symm.trans fetch)
      simp only [Row.next,EndpointTarget.row]
      split
      · split
        · exact ⟨_,yes⟩
        · exact ⟨_,no⟩
      · exact ⟨_,.receive ins yes no⟩

/-- Transport commutes with the numeric driver on every schedule, including
    rejected polls. The owner sees the same independent sequence of events. -/
theorem drive_map (rep : Represents old i p) (ok : checks old new f = true)
    (slots : Installed.Slots) (es : List BranchExecution.Event) :
    drive (EndpointTarget.table new) slots (f i) es =
      (drive (EndpointTarget.table old) slots i es).map f := by
  induction es generalizing i p with
  | nil => rfl
  | cons e es ih =>
    simp only [drive,next_map rep ok]
    cases step : Installed.next (EndpointTarget.table old) slots i e with
    | none => rfl
    | some j =>
      obtain ⟨_,rest⟩ := next_rep rep step
      exact ih rest

/-- The actual resume table is a total translation from every covered
    layout of this same program. All admitted and rejected numeric runs
    commute with it, even when a host event or retry intervenes. -/
def Quotient (target : Code) (p : Program) : Prop :=
  ∀ {other}, Represents other 0 p → EndpointImage.covers other p = true →
    target.length ≤ other.length ∧
    ∃ f, checks other target f = true ∧
      table other target p p = (List.range other.length).map (fun i => some (f i)) ∧
      (∀ g, checks other target g = true → ∀ i < other.length, g i = f i) ∧
      ∀ slots es, drive (EndpointTarget.table target) slots 0 es =
        (drive (EndpointTarget.table other) slots 0 es).map f

theorem quotient (rep : Represents target 0 p) (covered : EndpointImage.covers target p = true)
    (distinct : target.Nodup) : Quotient target p := by
  intro other a ca
  obtain ⟨f,ok⟩ := compact a rep ca distinct
  refine ⟨size a rep covered ok, f, ok, (table_eq a rep ok ca).symm, ?_, ?_⟩
  · exact fun _ g i hi => unique a (EndpointImage.covers_iff.mp ca i hi) g ok
  · intro slots es
    have entry := (Bool.and_eq_true _ _ |>.mp ok).1
    simpa only [beq_iff_eq.mp entry] using drive_map a ok slots es

end Koto.LayoutMap
