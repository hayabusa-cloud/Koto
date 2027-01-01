import Proof.Audit

/-! For state roles the owner needs to know where a release commits,
    but its payload is determined by the local order of declarations. -/
namespace Koto.Role.Retirement
open Sequence (Action Resource)
open Koto.Role.Execution (Shape)
open EndpointTarget (table actionTag)
open Sites (Call calls receipts signal)
open Kernel.Sites (Receipt settle)
open Installed (Slots)

variable {s : Spec} {g : Branch.Code} {entries : Entries} {slots : Slots}
  {i j : Nat} {p q : Plan} {a : Action} {r : Branch.Reply} {u : Sequence.State}

private theorem turn (f : Follows s.owned w p) (name : Installed.named slots a = true)
    (seen : p.poll (Execution.input r) = some (actionTag a,q)) :
    ∃ v, Shape s q v ∧ s.owned = (signal (a,r)).toList ++ v.owned := by
  cases f with
  | recur => contradiction
  | finish =>
    obtain ⟨tag,rfl⟩ := Prod.mk.inj (Option.some.inj seen)
    cases Installed.action_eq name (b := .close) rfl tag.symm
    split
    · exact ⟨_,.exit,rfl⟩
    · exact ⟨_,.turn .finish,rfl⟩
  | @send _ _ b tail =>
    obtain ⟨tag,rfl⟩ := Prod.mk.inj (Option.some.inj seen)
    cases Installed.action_eq name (b := .send (.bool b)) rfl tag.symm
    split
    · exact ⟨_,.turn tail,rfl⟩
    · exact ⟨_,.turn (.send tail),rfl⟩
  | recv yes no =>
    obtain ⟨tag,rfl⟩ := Prod.mk.inj (Option.some.inj seen)
    cases Installed.action_eq name (b := .recv .bool) rfl tag.symm
    split
    · split
      · exact ⟨_,.turn yes,rfl⟩
      · exact ⟨_,.turn no,rfl⟩
    · exact ⟨_,.turn (.recv yes no),rfl⟩

private theorem one (ok : check s g entries = true) (fit : fits g entries i p = true)
    (shape : Shape s p u) (schema : Installed.fits slots u.owned)
    (name : Installed.named slots a = true)
    (seen : source s (Execution.input r) p = some (actionTag a,q)) :
    ∃ v, Shape s q v ∧ u.owned = (signal (a,r)).toList ++ v.owned := by
  cases shape with
  | turn f =>
    cases p with
    | again k =>
      obtain ⟨body,entry,follow,_⟩ := turn_contract ok fit
      rw [source,entry,Option.bind_some] at seen
      exact turn follow name seen
    | _ => exact turn f name seen
  | @exit rs =>
    cases rs with
    | nil =>
      have zero : 0 = actionTag a := (Prod.mk.inj (Option.some.inj seen)).1
      exact False.elim (Installed.distinct_tags .unit a zero)
    | cons x xs =>
      have hx : Installed.named slots (.release x) = true :=
        beq_iff_eq.mpr (schema x (by simp))
      obtain ⟨tag,rfl⟩ := Prod.mk.inj (Option.some.inj seen)
      cases Installed.action_eq name hx tag.symm
      by_cases commit : r.observation.control = .ok
      · simp [signal,Kernel.Sites.release,Execution.input,commit]
        exact ⟨_,.exit (rs := xs),rfl⟩
      · simp [signal,Kernel.Sites.release,Execution.input,commit]
        exact ⟨_,.exit (rs := x::xs),rfl⟩

theorem ordered (ok : check s g entries = true) (fit : fits g entries i p = true)
    (shape : Shape s p u) (schema : Installed.fits slots u.owned)
    (driver : Independent.run (Sites.poll g slots) i cs = some j) :
    ∃ rest, u.owned = cs.filterMap signal ++ rest := by
  induction cs generalizing i u p with
  | nil => exact ⟨_,rfl⟩
  | cons c cs ih =>
    obtain ⟨k,front,later⟩ := Option.bind_eq_some_iff.mp driver
    have drive : Installed.drive (table g) slots i [.poll c.1 c.2] = some k := by
      unfold Sites.poll at front
      simp [Installed.drive,front]
    obtain ⟨named,steps⟩ := Execution.drive_iff.mp drive
    obtain ⟨op,d,ops,ht,tail,eq⟩ := Live.run_cons steps
    obtain ⟨rfl,_⟩ := List.cons.inj eq
    obtain ⟨_,next,_,hs,machine,fit'⟩ := step ok (Execution.input c.2) fit
    cases Option.some.inj (machine.symm.trans ht)
    obtain ⟨v,shape',splitOff⟩ := one ok fit shape schema (Bool.and_eq_true _ _ |>.mp named).1 hs
    have valid : Installed.fits slots v.owned := by
      intro x mem
      exact schema x (splitOff.symm ▸ List.mem_append_right _ mem)
    have d_eq : d = k := (Prod.mk.inj (Option.some.inj tail)).2
    obtain ⟨rest,eq⟩ := ih fit' shape' valid (d_eq.symm ▸ later)
    refine ⟨rest,?_⟩
    rw [splitOff,eq]
    cases e : signal c <;> simp [e]

-- The owner can decode each commit marker by taking the next resource.
def erase : Receipt → Option Lifetime.Event
  | .inl e => some e
  | .inr _ => none

def restore : List Resource → List (Option Lifetime.Event) → Option (List Receipt)
  | _, [] => some []
  | rs, some e :: os => (restore rs os).map (Sum.inl e :: ·)
  | [], none :: _ => none
  | r :: rs, none :: os => (restore rs os).map (Sum.inr r :: ·)

theorem restore_iff (rs : List Resource) (os : List Receipt) :
    restore rs (os.map erase) = some os ↔
      ∃ rest, rs = os.filterMap Sum.getRight? ++ rest := by
  induction os generalizing rs with
  | nil => simp [restore]
  | cons o os ih =>
    cases o with
    | inl e => simpa [erase,restore,List.filterMap_cons,Sum.getRight?,Option.map_eq_some_iff] using ih rs
    | inr r =>
      cases rs with
      | nil => simp [erase,restore,Sum.getRight?]
      | cons x rs =>
        simp [erase,restore,Sum.getRight?,Option.map_eq_some_iff,ih]
        exact and_comm

theorem restore_calls (ok : check s g entries = true) (schema : Installed.fits slots s.owned)
    (driver : Independent.run (Sites.poll g slots) 0 (calls es) = some j) :
    restore s.owned ((receipts es).map erase) = some (receipts es) := by
  have eq := (Sites.compatible (calls es) (receipts es)).mp ⟨es,rfl,rfl⟩
  obtain ⟨fit,_⟩ := Execution.start (loans := fun _ => []) ok schema
  apply (restore_iff ..).mpr
  rw [← eq]
  exact ordered ok fit (.turn .recur) schema driver

/-- A complete execution criterion including rejected histories. The owner
    needs the position of each marker. It never needs a remote slot number. -/
theorem exact (ok : check s g entries = true) (schema : Installed.fits slots s.owned) :
    Recursive.Executes s entries loans es h ↔
    (∃ j, Independent.run (Sites.poll g slots) 0 (calls es) = some j) ∧
    (restore s.owned ((receipts es).map erase)).bind
        (Independent.run (settle loans) (Execution.initial s)) = some h := by
  rw [Sites.exact ok schema]
  apply and_congr_right
  rintro ⟨j,driver⟩
  rw [restore_calls ok schema driver]
  rfl

private theorem restored {rs : List Resource} {os : List (Option Lifetime.Event)}
    {xs : List Receipt} (read : restore rs os = some xs) : xs.map erase = os := by
  induction os generalizing rs xs with
  | nil => cases read; rfl
  | cons o os ih =>
    cases o with
    | none =>
      cases rs with
      | nil => contradiction
      | cons r rs =>
        obtain ⟨_,rest,rfl⟩ := Option.map_eq_some_iff.mp read
        exact congrArg (none :: ·) (ih rest)
    | some e =>
      obtain ⟨_,rest,rfl⟩ := Option.map_eq_some_iff.mp read
      exact congrArg (some e :: ·) (ih rest)

private theorem count (xs : List Receipt) :
    ((xs.map erase).filter Option.isNone).length = (xs.filterMap Sum.getRight?).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [List.filterMap_cons,Sum.getRight?,erase,ih]

/-- Neither side needs a total order as input. The sole cross-check is the
    count of joint releases. The two logs retain the location of each one. -/
theorem independent (ok : check s g entries = true) (schema : Installed.fits slots s.owned)
    (cs : List Call) (os : List (Option Lifetime.Event)) :
    (∃ es, calls es = cs ∧ (receipts es).map erase = os ∧ Recursive.Executes s entries loans es h) ↔
    (∃ j, Independent.run (Sites.poll g slots) 0 cs = some j) ∧
    (cs.filterMap signal).length = (os.filter Option.isNone).length ∧
    (restore s.owned os).bind (Independent.run (settle loans) (Execution.initial s)) = some h := by
  constructor
  · rintro ⟨es,rfl,rfl,accepted⟩
    obtain ⟨d,own⟩ := (exact ok schema).mp accepted
    have eq := (Sites.compatible (calls es) (receipts es)).mp ⟨es,rfl,rfl⟩
    exact ⟨d,by rw [eq,count],own⟩
  · rintro ⟨⟨j,d⟩,width,run⟩
    obtain ⟨xs,read,own⟩ := Option.bind_eq_some_iff.mp run
    have recover := restored read
    obtain ⟨atPC,_⟩ := Execution.start (loans := loans) ok schema
    obtain ⟨ys,hs⟩ := ordered ok atPC (.turn .recur) schema d
    obtain ⟨zs,ht⟩ := (restore_iff s.owned xs).mp (by rw [recover,read])
    rw [← recover,count] at width
    have same := congrArg (List.take (cs.filterMap signal).length) (hs.symm.trans ht)
    rw [List.take_left,width,List.take_left] at same
    obtain ⟨es,left,right⟩ := (Sites.compatible cs xs).mpr same
    refine ⟨es,left,by rw [right,recover],(Sites.exact ok schema).mpr ?_⟩
    rw [left,right]
    exact ⟨⟨j,d⟩,own⟩

/-- Counts cannot replace the position relative to the last completion.
    The owner sees the same private event and the same number of releases. -/
theorem position {loans : Lifetime.Loans} {h k z : Installed.Host}
    {e : Lifetime.Event} {x : Resource} (advance : settle loans h (.inl e) = some k)
    (busy : settle loans h (.inr x) = none) (free : settle loans k (.inr x) = some z) :
    ¬∃ accept : List Lifetime.Event → Nat → Bool, ∀ os : List Receipt,
      accept (os.filterMap Sum.getLeft?) (os.filterMap Sum.getRight?).length = true ↔
        (Independent.run (settle loans) h os).isSome = true := by
  rintro ⟨accept,iff⟩
  have yes : accept [e] 1 = true := (iff [.inl e,.inr x]).mpr (by
    simp [Independent.run,advance,free])
  have no := (iff [.inr x,.inl e]).mp yes
  simp [Independent.run,busy] at no

/-- The obstruction is reachable for any single loan. -/
theorem last_completion (key : Lifetime.Key) (x : Resource) :
    let loans : Lifetime.Loans := fun _ => [x]
    let h : Installed.Host := ⟨[x],{issued := [key],live := [key]}⟩
    settle loans ⟨[x],{}⟩ (.inl (.admit key)) = some h ∧
    ¬∃ accept : List Lifetime.Event → Nat → Bool, ∀ os : List Receipt,
      accept (os.filterMap Sum.getLeft?) (os.filterMap Sum.getRight?).length = true ↔
        (Independent.run (settle loans) h os).isSome = true := by
  intro loans h
  refine ⟨?_,position (e := .cqe key false) (x := x)
    (k := ⟨[x],{issued := [key]}⟩) (z := ⟨[],{issued := [key],retired := [x]}⟩) ?_ ?_ ?_⟩ <;>
    simp [settle,Installed.observe,Execution.retire,Execution.HostAllowed,Lifetime.advance,
      Lifetime.State.complete,Lifetime.Clear,loans,h]

#koto_audit last_completion
#koto_audit independent
#koto_audit position
#koto_audit ordered
#koto_audit restore_iff
#koto_audit restore_calls
#koto_audit exact

end Koto.Role.Retirement
