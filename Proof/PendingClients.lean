import Proof.HandlerPaths

/-! Observations of one pending request. A client can install a typed stack
    and supply one answer, try ordinary discard, or take a named terminal
    disposition. Only a resume produces a successor computation. -/
namespace Koto.OpenHandler.Pending
open EffectHandler (Tree)

inductive Use (Answer Disposition : Type) where
  | resume (answer : Answer)
  | discard
  | abort (disposition : Disposition)

variable {Op : Type} {R : Op → Type} {E F A X D V : Type}

def observe (p : Frames Op R (E × A) X) (env : E)
    (permit : D → Prop) (view : Tree Op R X → V) : Use A D → Option V → Prop
  | .resume a, result => result = some (view (erase p (env,a)))
  | .discard, result => quiet p = true ∧ result = none
  | .abort d, result => permit d ∧ result = none

theorem observations_iff (p : Frames Op R (E × A) X) (q : Frames Op R (F × A) X)
    (e : E) (f : F) (left right : D → Prop) (view : Tree Op R X → V) :
    (∀ u result, observe p e left view u result ↔ observe q f right view u result) ↔
      (∀ a, view (erase p (e,a)) = view (erase q (f,a))) ∧
      quiet p = quiet q ∧ (∀ d, left d ↔ right d) := by
  constructor
  · intro h
    refine ⟨fun a => Option.some.inj ((h (.resume a) _).mp rfl), ?_, ?_⟩
    · have same := h .discard none
      cases hp : quiet p <;> cases hq : quiet q <;> simp_all [observe]
    · intro d
      simpa [observe] using h (.abort d) none
  · rintro ⟨resume,discard,abort⟩ u result
    cases u <;> simp [observe,resume,discard,abort]

open Discard (mark Reply TestStack Same)

/-- Transfer an ordinary sequence of observations into the extended row.
    A marker used by the test harness has its own answer type. -/
private def embed : Tree Op R X → Tree (Option Op) (Reply R) X
  | .ret x => .ret x
  | .act a t => .act a (embed t)
  | .recv t => .recv fun b => embed (t b)
  | .ask o t => .ask (some o) fun a => embed (t a)

private def forget : Tree (Option Op) (Reply R) X → Tree Op R X
  | .ret x => .ret x
  | .act a t => .act a (forget t)
  | .recv t => .recv fun b => forget (t b)
  | .ask none t => forget (t ())
  | .ask (some o) t => .ask o fun a => forget (t a)

private theorem retract (t : Tree Op R X) : forget (embed t) = t := by
  induction t <;> simp_all [embed,forget]
  case recv k ih => funext b; cases b <;> simp_all

private theorem erase_mark (p : Frames Op R E X) (e : E) :
    erase (mark p) e = embed (erase p e) := by
  induction p <;> simp_all [mark, erase, embed, apply_ite]
  case recv t ih => funext b; cases b <;> simp_all
  case ask o t ih => exact funext (ih e)

/-- The same operation and its public parameter have already been observed.
    Each experiment spends one fresh instance of the pending continuation. -/
def Clients (p : Frames Op R (E × A) X) (q : Frames Op R (F × A) X)
    (e : E) (f : F) (left right : D → Prop) : Prop :=
  ∀ {Y} (s : TestStack R X Y) u result,
    observe (SavedStack.plug s (mark p)) e left id u result ↔
    observe (SavedStack.plug s (mark q)) f right id u result

/-- The resume comparison and the named exits separate from ordinary
    discard for every answer signature, including empty answer types. -/
theorem by_discard (p : Frames Op R (E × A) X) (q : Frames Op R (F × A) X)
    (e : E) (f : F) (left right : D → Prop) :
    Clients p q e f left right ↔
      (∀ a, erase p (e,a) = erase q (f,a)) ∧ Discard.Clients p q ∧ (∀ d, left d ↔ right d) := by
  constructor
  · intro h
    have base := (observations_iff ..).mp (h (.done : TestStack R X X))
    refine ⟨?_,fun s => ((observations_iff ..).mp (h s)).2.1,base.2.2⟩
    intro a
    have eq := base.1 a
    change erase (mark p) (e,a) = erase (mark q) (f,a) at eq
    rw [erase_mark,erase_mark] at eq
    simpa only [retract] using congrArg forget eq
  · rintro ⟨replies,disposition,exits⟩ Y s
    apply (observations_iff ..).mpr
    refine ⟨?_,disposition s,exits⟩
    intro a
    simp only [id_eq,SavedStack.erase_plug,erase_mark,replies a]

theorem sufficient {p : Frames Op R (E × A) X} {q : Frames Op R (F × A) X}
    {e : E} {f : F} {left right : D → Prop}
    (replies : ∀ a, erase p (e,a) = erase q (f,a)) (disposition : Same p q)
    (exits : ∀ d, left d ↔ right d) : Clients p q e f left right :=
  (by_discard ..).mpr ⟨replies,Discard.sufficient disposition,exits⟩

theorem clients_iff [DecidableEq Op] (answer : ∀ o, R o)
    (p : Frames Op R (E × A) X) (q : Frames Op R (F × A) X)
    (e : E) (f : F) (left right : D → Prop) :
    Clients p q e f left right ↔
      (∀ a, erase p (e,a) = erase q (f,a)) ∧ Same p q ∧ (∀ d, left d ↔ right d) := by
  rw [by_discard,Discard.clients_iff answer]

/-- Both versions expose the same unanswered operation on a stopped
    branch. Neither its possible resume nor its ordinary discard separates
    the extra alternative. Named exit permissions are supplied by the host. -/
theorem stopped_branch {o : Op} (empty : R o → False) (choose extra : E × A → Bool)
    (p : Frames Op R ((E × A) × R o) X) (q : Frames Op R (E × A) X) (e : E) (permit : D → Prop) :
    Clients (.branch choose (.ask o p) q)
      (.branch choose (.branch extra (.ask o p) (.ask o (rename Prod.fst q))) q) e e permit permit := by
  apply (by_discard ..).mpr
  refine ⟨?_,Discard.stopped_branch empty choose extra p q,fun _ => Iff.rfl⟩
  intro a
  cases c : choose (e,a) <;> cases d : extra (e,a) <;> simp [erase,c,d]
  exact funext fun r => (empty r).elim

/-- Run an ordinary stopping clause at an actual operation. The resulting
    endpoint returns Unit with the entering session and owned resources. -/
def stopImage (op : Op) (p : Frames Op R (E × R op) X) (env : E) : Option Branch.Program :=
  let h : Handler Op R X Sequence.Value X :=
    ⟨.ret (fun _ => .unit), fun _ => some (.stop .unit)⟩
  extract (handle .shallow h (.ask op p)) env

theorem stop_image (op : Op) (p : Frames Op R (E × R op) X) (env : E) :
    stopImage op p env = if quiet p then some (.pure .unit) else none := by rfl

theorem stop_admitted (op : Op) (p : Frames Op R (E × R op) X) (env : E) (s : Sequence.State) :
    (∃ g, stopImage op p env = some g ∧ Branch.Typed g s ⟨.unit,s⟩) ↔ quiet p = true := by
  rw [stop_image]
  cases quiet p <;> simp
  exact .pure

end Koto.OpenHandler.Pending
