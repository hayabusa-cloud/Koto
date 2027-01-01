import RoleText

/-! The switch emitted for a Go host. Each successful edge already knows
    whether it enters a return. A noncommitting host result skips the
    address assignment and the test of the received value. -/
namespace Koto.Role.Switch
open EndpointTarget (actionTag valueTag table)
open BranchExecution (Event)

structure Exit where
  pc : Nat
  done : Bool

inductive Arm where
  | stop (v : Sequence.Value)
  | call (a : Sequence.Action) (next : Exit)
  | receive (yes no : Exit)

def exit (g : Branch.Code) (i : Nat) : Exit :=
  ⟨i,match g[i]? with | some (.ret _) => true | _ => false⟩

def lower (g : Branch.Code) := g.map fun
  | .ret v => Arm.stop v
  | .action a j => .call a (exit g j)
  | .receive j k => .receive (exit g j) (exit g k)

def Arm.offer : Arm → Nat
  | .stop v => valueTag v
  | .call a _ => actionTag a
  | .receive .. => 7

def Arm.resume (i : Nat) (q : Poll) : Arm → Exit
  | .stop _ => ⟨i,true⟩
  | .call _ j => if q.commit then j else ⟨i,false⟩
  | .receive y n => if q.commit then (if q.bit then y else n) else ⟨i,false⟩

def poll (arms : List Arm) (q : Poll) (i : Nat) :=
  arms[i]?.map fun a => (a.offer,(a.resume i q).pc)

/-- The actual method returns progress and error even on a retry. -/
def step (arms : List Arm) (r : Branch.Reply) (i : Nat) : Option (Nat × Exit × Sequence.Observation) :=
  arms[i]?.map fun a =>
    let obs := match a with
      | .stop _ => ⟨0,.ok⟩
      | _ => r.observation
    (a.offer,a.resume i (Execution.input r),obs)

theorem poll_eq (g : Branch.Code) : poll (lower g) = target g := by
  funext q i
  rw [poll,target,EndpointTarget.fetch,lower,List.getElem?_map]
  rcases q with ⟨commit,bit⟩
  cases g[i]? with
  | none => rfl
  | some op => cases op <;> cases commit <;> cases bit <;> rfl

/-- A host-only event costs no call. Every poll, including a retry,
    performs exactly one matching call and returns the full observation. -/
inductive Calls (arms : List Arm) : Nat → List Event → Nat → Nat → Prop where
  | nil : Calls arms i [] i 0
  | host : Calls arms i es j n → Calls arms i (.host e :: es) j n
  | poll : step arms r i = some (actionTag a,d,r.observation) →
      Calls arms d.pc es j n → Calls arms i (.poll a r :: es) j (n+1)

variable {g : Branch.Code} {slots : Installed.Slots} {i j : Nat}

theorem attempt (move : Installed.next (table g) slots i (.poll a r) = some j) :
    step (lower g) r i = some (actionTag a,exit g j,r.observation) := by
  simp only [Installed.next,EndpointTarget.fetch] at move
  simp only [step,lower,List.getElem?_map]
  cases found : g[i]? with
  | none => simp [found] at move
  | some ins =>
    simp only [found,Option.map_some,Option.bind_eq_bind,Option.bind_some,guard,
      Bool.and_eq_true,beq_iff_eq] at move
    split at move
    · rename_i hit
      rw [← hit.2]
      cases move
      cases ins with
      | ret v => exact (Installed.distinct_tags v a hit.2).elim
      | action | receive =>
        cases commit : r.observation.control <;> cases bit : r.value <;>
          simp [Arm.offer,Arm.resume,exit,found,EndpointTarget.row,EndpointTarget.Row.next,
            Execution.input,commit,bit,actionTag]
    · contradiction

theorem exact_calls (run : Installed.drive (table g) slots i events = some j) :
    Calls (lower g) i events j (Execution.polls events).length := by
  induction events generalizing i with
  | nil => cases run; exact .nil
  | cons e es ih =>
    obtain ⟨k,first,rest⟩ := Option.bind_eq_some_iff.mp run
    cases e with
    | host => cases first; exact .host (ih rest)
    | poll => exact .poll (attempt first) (ih rest)

/-- The same arms supply the switch printer and this proof. -/
theorem implements (decoded : Text.read bytes = some (names,s)) (ok : check s g entries = true)
    (qs : List Poll) :
    ∃ ops next dst,
      (Text.read bytes).bind (fun (_,p) => run (source p) (.again p.start) qs) = some (ops,next) ∧
      run (poll (lower g)) 0 qs = some (ops,dst) ∧ fits g entries dst next = true ∧
      ops.length = qs.length := by
  rw [poll_eq]
  exact Text.implements decoded ok qs

end Koto.Role.Switch
