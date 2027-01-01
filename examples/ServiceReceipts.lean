import ServicePath

/-! A handoff symbol carries both a deadline rank and the set of receipts
the pending client can still obtain. The same budget of symbols is shared
by all owners and receipt sets of a given action. -/
namespace Koto.ServiceReceipts
open ServiceHandoff ServicePath
open scoped Classical

variable {S A B O : Type} {q h n : Nat}
variable (r : Edge S) (a : S → A) (pay : Pay S O)

/-- The client observes a final receipt. The identity key forbids switching
to any other state while computing the local specification. -/
def receipts (s : S) (o : O) := ∃ xs, Run r id pay s xs o

theorem unfoldReceipts : Implements r id pay (receipts r pay) := by
  intro s o
  constructor
  · rintro ⟨_,run⟩
    cases run with
    | last p => exact .inl p
    | next step rest => exact .inr ⟨_,step,_,rest⟩
  rintro (p | ⟨t,step,_,rest⟩)
  · exact ⟨_,.last p⟩
  exact ⟨_,.next step rest⟩

/-- Under the deadline the local equation has a unique answer at every
inhabited key. Unused keys impose no constraint. -/
theorem exactReceipts (pos : 0 < h) (ready : Ready r pay) {k : S → B}
    (safe : Deadline r k h) (C : B → O → Prop) :
    Implements r k pay C ↔ ∀ s, C (k s) = receipts r pay s := by
  constructor
  · intro loc s
    obtain ⟨rank,desc⟩ := (ranking _ _ pos).mp safe
    have localDeadline : Deadline r id h :=
      (ranking _ _ pos).mpr ⟨fun t => rank (k t),desc⟩
    have fixed : Implements r id pay (fun t => C (k t)) := loc
    funext o
    apply propext
    constructor
    · intro wanted
      obtain ⟨xs,run,_⟩ := realize r id pay fixed ready localDeadline (s := s) wanted
      exact ⟨_,run⟩
    rintro ⟨_,run⟩
    exact sound r id pay fixed run
  intro eq s o
  simp only [eq]
  exact unfoldReceipts r pay s o

/-- A single encoding must work for all runs, even when the next owner
chooses a different representative after every step. -/
def Installed (q h : Nat) :=
  ∃ (send : S → Fin q) (C : A × Fin q → O → Prop),
    (∀ s, must r (key a send) pay (key a send s) h) ∧ Implements r (key a send) pay C

structure Plan (A O : Type) (q h : Nat) where
  rank : Table A q h
  accepts : A × Fin q → O → Prop

variable (p : Plan A O q h)

/-- The columns may be chosen afresh at every position of every word. -/
def Fits : Nat → List (A × (O → Prop)) → Prop
  | _, [] => True
  | n, (b,R)::xs => ∃ i, p.accepts (b,i) = R ∧
      (p.rank b i).val < n ∧ Fits (p.rank b i).val xs

def label (s : S) := (a s, receipts r pay s)

def Covers := ∀ xs, language r (label r a pay) xs → Fits p h xs

def Valid := Ready r pay ∧ ∃ send,
  Ranked r a p.rank send ∧ Implements r (key a send) pay p.accepts

private theorem projects {send} (ranked : Ranked r a p.rank send)
    (eq : ∀ s, p.accepts (key a send s) = receipts r pay s)
    {s xs} (path : Path r (label r a pay) s xs) (lt : (p.rank (a s) (send s)).val < n) :
    Fits p n xs := by
  induction path generalizing n with
  | one s => exact ⟨send s,eq s,lt,trivial⟩
  | @more s t xs e _ ih => exact ⟨send s,eq s,lt,ih (ranked s t e)⟩

-- Preserve every matching column. Redirect the others to one that matches.
-- The singleton path ensures that such a column exists on every used label.
private noncomputable def select (z : A × (O → Prop)) (i : Fin q) : Fin q :=
  if p.accepts (z.1,i) = z.2 then i
  else if ok : ∃ j, p.accepts (z.1,j) = z.2 then ok.choose else i

private noncomputable def ranks : Table (A × (O → Prop)) q h :=
  fun z i => p.rank z.1 (select p z i)

private theorem forget {xs} (ok : Fits p n xs) : ServicePath.Fits (ranks p) n xs := by
  induction xs generalizing n with
  | nil => trivial
  | cons z xs ih =>
    obtain ⟨b,R⟩ := z
    obtain ⟨i,eq,lt,rest⟩ := ok
    have keep : ranks p (b,R) i = p.rank b i := by simp [ranks,select,eq]
    refine ⟨i,?_⟩
    rw [keep]
    exact ⟨lt,ih rest⟩

theorem fixed (pos : 0 < h) : Valid r a pay p ↔ Ready r pay ∧ Covers r a pay p := by
  constructor
  · rintro ⟨ready,send,desc,loc⟩
    have safe := deadline r a p.rank pos desc
    have eq := (exactReceipts r pay pos ready safe _).mp loc
    exact ⟨ready,fun xs ⟨s,path⟩ => projects r a pay p desc eq path (p.rank _ _).isLt⟩
  rintro ⟨ready,ok⟩
  obtain ⟨choose,desc⟩ := synthesize r (label r a pay) (ranks p)
    (fun xs path => forget p (ok xs path))
  let send s := select p (label r a pay s) (choose s)
  have ranked : Ranked r a p.rank send := desc
  refine ⟨ready,send,ranked,(exactReceipts r pay pos ready (deadline r a p.rank pos ranked) _).mpr ?_⟩
  intro s
  obtain ⟨i,eq,_⟩ := ok _ ⟨s,.one s⟩
  have found : ∃ j, p.accepts (a s,j) = receipts r pay s := ⟨i,eq⟩
  change p.accepts (a s,select p (a s,receipts r pay s) (choose s)) = receipts r pay s
  unfold select
  split
  · assumption
  exact found.choose_spec

private theorem plans (pos : 0 < h) :
    Installed r a pay q h ↔ ∃ p : Plan A O q h, Valid r a pay p := by
  constructor
  · rintro ⟨send,C,safe,loc⟩
    obtain ⟨ready,d,desc⟩ := (total _ _ _ pos).mp safe
    exact ⟨⟨fun b i => d (b,i),C⟩,ready,send,desc,loc⟩
  rintro ⟨p,ready,send,desc,loc⟩
  exact ⟨send,p.accepts,(total _ _ _ pos).mpr ⟨ready,fun b => p.rank b.1 b.2,desc⟩,loc⟩

theorem synthesis (pos : 0 < h) :
    Installed r a pay q h ↔ Ready r pay ∧ ∃ p : Plan A O q h, Covers r a pay p := by
  rw [plans r a pay pos]
  simp only [fixed r a pay _ pos, exists_and_left]

/-- For a single supplementary symbol, the action alone must determine
both a decreasing rank and the entire set of possible receipts. -/
theorem erase (pos : 0 < h) :
    Installed r a pay 1 h ↔ Ready r pay ∧ Deadline r a h ∧
      ∀ s t, a s = a t → receipts r pay s = receipts r pay t := by
  rw [plans r a pay pos]
  constructor
  · rintro ⟨p,ready,send,desc,loc⟩
    have zero (s) : send s = 0 := Subsingleton.elim _ _
    have eq := (exactReceipts r pay pos ready (deadline r a p.rank pos desc) _).mp loc
    refine ⟨ready,(ranking r a pos).mpr ⟨fun b => p.rank b 0,?_⟩,?_⟩
    · intro s t step
      simpa only [zero] using desc s t step
    intro s t same
    rw [← eq s,← eq t]
    simp only [key,same,zero]
  rintro ⟨ready,safe,agree⟩
  obtain ⟨d,desc⟩ := (ranking r a pos).mp safe
  let slots : Table A 1 h := fun b _ => d b
  let send : S → Fin 1 := fun _ => 0
  let C (z : A × Fin 1) (o : O) := ∃ t, a t = z.1 ∧ receipts r pay t o
  have ranked : Ranked r a slots send := desc
  refine ⟨⟨slots,C⟩,ready,send,ranked,(exactReceipts r pay pos ready
    (deadline r a slots pos ranked) C).mpr ?_⟩
  intro s
  funext o
  apply propext
  constructor
  · rintro ⟨t,eq,ok⟩
    rwa [← agree t s eq]
  exact fun ok => ⟨s,rfl,ok⟩

variable {I : Type} {X : I → Type}
variable (next : ∀ i, Edge (X i)) (act : ∀ i, X i → A) (out : ∀ i, Pay (X i) O)

private theorem successors (i : I) (s : X i) (P : Sigma X → Prop) :
    (∃ t, union next ⟨i,s⟩ t ∧ P t) ↔ ∃ t, next i s t ∧ P ⟨i,t⟩ := by
  constructor
  · rintro ⟨t,⟨j,u,v,eq,rfl,step⟩,ok⟩
    cases eq
    exact ⟨v,step,ok⟩
  rintro ⟨t,step,ok⟩
  exact ⟨_,⟨i,s,t,rfl,rfl,step⟩,ok⟩

/-- A step stays in one component. Only its exposed key can change owners. -/
theorem shared :
    Valid (union next) (fun x => act x.1 x.2) (fun x => out x.1 x.2) p ↔
      ∀ i, Valid (next i) (act i) (out i) p := by
  have enabled (i) (s : X i) :
      (∃ t, union next ⟨i,s⟩ t) ↔ ∃ t, next i s t := by
    simpa only [and_true] using successors next i s (fun _ => True)
  constructor
  · rintro ⟨ready,send,desc,loc⟩ i
    refine ⟨fun s => (ready ⟨i,s⟩).imp_right (enabled i s).mp,fun s => send ⟨i,s⟩,
      fun s t e => desc _ _ ⟨i,s,t,rfl,rfl,e⟩,?_⟩
    intro s o
    exact (loc ⟨i,s⟩ o).trans (or_congr Iff.rfl (successors next i s _))
  intro each
  let send (x : Sigma X) := (each x.1).2.choose x.2
  refine ⟨?_,send,?_,?_⟩
  · rintro ⟨i,s⟩
    exact ((each i).1 s).imp_right (enabled i s).mpr
  · rintro x y ⟨i,s,t,rfl,rfl,step⟩
    exact (each i).2.choose_spec.1 s t step
  rintro ⟨i,s⟩ o
  have step := successors next i s (fun x => p.accepts (act x.1 x.2,send x) o)
  exact ((each i).2.choose_spec.2 s o).trans (or_congr Iff.rfl step.symm)

/-- Local receipt sets and path tests need only the original implementation.
The same table must work at every site. -/
theorem composition (pos : 0 < h) :
    Installed (union next) (fun x => act x.1 x.2) (fun x => out x.1 x.2) q h ↔
      ∃ p : Plan A O q h, ∀ i, Ready (next i) (out i) ∧ Covers (next i) (act i) (out i) p := by
  rw [plans _ _ _ pos]
  exact exists_congr fun d => (shared d next act out).trans
    (forall_congr' fun _ => fixed _ _ _ d pos)

end Koto.ServiceReceipts
