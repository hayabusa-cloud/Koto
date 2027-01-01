import Proof.RoleAlignment

/-! A replacement cursor needs the same future offers. Its layout and
    the addresses after a poll may differ from the checked graph. -/
namespace Koto.Role.Recursive
open Koto.Role.Execution (input)
open Sequence (Value Action)
open Installed (Slots Host)
open EndpointTarget (table actionTag)
open Kernel (Term Offer Node deliver)

def Matches (g : Branch.Code) (i : Nat) (c : Live.Cursor) : Prop :=
  ∀ qs ops j, run (target g) i qs = some (ops,j) →
    ∃ d, run (target c.1) c.2 qs = some (ops,d)

variable {s : Spec} {g : Branch.Code} {es : Entries} {i j tag : Nat} {p : Plan}
  {c : Live.Cursor} {slots : Slots} {loans : Lifetime.Loans} {h : Host}
  {a : Action} {r : Branch.Reply}

theorem Matches.refl (g : Branch.Code) (i : Nat) : Matches g i (g,i) :=
  fun _ _ j run => ⟨j,run⟩

theorem Matches.install (same : Matches g i c) (u : Live.Update) :
    Matches g i (Live.install u c) := by
  intro qs ops j act
  obtain ⟨_,run⟩ := same qs ops j act
  exact Live.installed u run

theorem Matches.poll (same : Matches g i c) (act : target g q i = some (tag,j)) :
    ∃ d, target c.1 q c.2 = some (tag,d) ∧ Matches g j (c.1,d) := by
  obtain ⟨_,one⟩ := same [q] [tag] j (by simp [run,act])
  obtain ⟨_,d,_,move,_,eq⟩ := Live.run_cons one
  cases (List.cons.inj eq).1
  refine ⟨d,move,?_⟩
  intro qs ops last rest
  obtain ⟨_,all⟩ := same (q :: qs) (tag :: ops) last (by simp [run,act,rest])
  obtain ⟨_,_,tail,first,later,cons⟩ := Live.run_cons all
  cases Option.some.inj (move.symm.trans first)
  cases (List.cons.inj cons).2
  exact ⟨_,later⟩

abbrev Sound (s : Spec) (es : Entries) (slots : Slots) (loans : Lifetime.Loans)
    (m : Node Value Unit) :=
  Kernel.Safe (signature s (keys es)) (fun _ => True) slots loans s.owned result m

/-- Either observation determines the action of the other machine.
    The slot schema recovers the kind erased by the numeric release tag. -/
theorem correspond (ok : check s g es = true) (fit : fits g es i p = true)
    (same : Matches g i c) (lim : Within s (ready s p))
    (safe : Sound s es slots loans ⟨.active (term (keys es) (ready s p)),time,h⟩)
    (seen : (∃ fs, Offer (term (keys es) (ready s p)) a fs) ∨
      (Installed.next (table c.1) slots c.2 (.poll a r)).isSome) :
    ∃ fs d j q n, Offer (term (keys es) (ready s p)) a fs ∧
      Installed.next (table c.1) slots c.2 (.poll a r) = some d ∧
      fits g es j q = true ∧ Matches g j (c.1,d) ∧
      (Within s (ready s q) ∧ n ≤ budget s) ∧
      (r.observation.control ≠ .ok → n = 0) ∧
      Pending s (keys es) q (deliver (program s (keys es))
        (term (keys es) (ready s p)) a fs r) n := by
  obtain ⟨tag,q,j,src,tgt,next⟩ := step ok (input r) fit
  obtain ⟨d,move,tail⟩ := same.poll tgt
  obtain ⟨row,fetch,eq⟩ := Option.map_eq_some_iff.mp move
  obtain ⟨label,dst⟩ := Prod.mk.inj eq
  rcases expose src next with ⟨rfl,done⟩ | ⟨b,fs,n,rfl,offer,le,wait,pending⟩
  · rcases seen with ⟨_,act⟩ | hit
    · rw [done] at act
      cases act
    · have ne : 0 ≠ actionTag a := Installed.distinct_tags .unit a
      simp [Installed.next,fetch,guard,label,ne,failure] at hit
  obtain ⟨_,_,phys,ty⟩ := safe
  obtain ⟨_,valid,_⟩ := offer.cut ty
  have named := Installed.named_valid phys.schema valid
  have identity : a = b := by
    rcases seen with ⟨_,act⟩ | hit
    · exact (act.unique offer).1
    · exact (Installed.offered_iff fetch named label r).mp hit
  subst b
  refine ⟨fs,d,j,q,n,offer,?_,next,tail,⟨lim.after ok src next,Nat.le_trans le lim.le⟩,wait,pending⟩
  simp only [input] at dst
  simp [Installed.next,fetch,guard,label,named,dst]

end Koto.Role.Recursive
