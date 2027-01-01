import BelfrySchedule

/-! Solve an executable scene without using a schedule identifier in
the output. Inactive rows get a single unreachable dummy key and a
constant answer during synthesis. No dummy key is needed in the image. -/
namespace Koto.Belfry
open Braid Cairn
variable {W S V : Type}

structure Job (W S V : Type) where
  issue : W → Sum Bool S
  read : W → V
  result : W → Bool
  live : W → Bool

namespace Job
variable (j : Job W S V) (f : S → Bool)

def works (d : V → Bool → Bool) :=
  ∀ w, j.live w = true → d (j.read w) (value f (j.issue w)) = j.result w

def Legal :=
  ∀ w z, j.live w = true → j.live z = true → j.read w = j.read z →
    value f (j.issue w) = value f (j.issue z) → j.result w = j.result z

theorem address : (∃ d, j.works f d) ↔ j.Legal f := by
  constructor
  · rintro ⟨d,h⟩ w z a b c e
    rw [← h w a,← h z b,c,e]
  intro h
  let key := fun w : {w // j.live w = true} => (j.read w.val,value f (j.issue w.val))
  obtain ⟨d,g⟩ := (factor key (fun w => j.result w.val)).mpr
    (fun w z u => h _ _ w.property z.property (congrArg Prod.fst u) (congrArg Prod.snd u))
  exact ⟨fun x b => d (x,b),fun w a => g ⟨w,a⟩⟩

def masked : Task W (Sum Bool S) Unit (Option V) Bool where
  sense := j.issue
  view _ w := if j.live w then some (j.read w) else none
  answer _ w := j.live w && j.result w

def pins (S : Type) : List (Sum Bool S × Bool) := [(.inl false,false),(.inl true,true)]

theorem sound :
    j.masked.Correct (pins S) (value f) ↔ j.Legal f := by
  constructor
  · rintro ⟨_,h⟩ w z a b eq t
    have u := h () w z (by simp [masked,a,b,eq]) t
    simpa [masked,a,b] using u
  intro h
  constructor
  · intro x b m
    simp [pins] at m
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  intro i w z eq t
  cases a : j.live w <;> cases b : j.live z <;> simp [masked,a,b] at eq ⊢
  exact h w z a b eq t

def restrict (g : Sum Bool S → Bool) := fun x => g (.inr x)

theorem retract {g : Sum Bool S → Bool} (h : j.masked.Correct (pins S) g) :
    j.Legal (restrict g) := by
  have eq : value (restrict g) = g := by
    funext x
    rcases x with b | x
    · exact (h.1 _ b (by cases b <;> simp [pins])).symm
    rfl
  exact (j.sound _).mp (by rw [eq];exact h)

variable [DecidableEq S] [DecidableEq V] (cw : Cover W) (seed : S → Bool)

def compile :=
  (j.masked.synth cw ⟨[()],by simp⟩ (pins S) (value seed)).map restrict

theorem correct :
    match j.compile cw seed with
    | none => ¬∃ f d, j.works f d
    | some g => j.Legal g ∧ (j.Legal seed → g = seed) := by
  have h := j.masked.result cw ⟨[()],by simp⟩ (pins S) (value seed)
  unfold compile
  cases e : j.masked.synth cw ⟨[()],by simp⟩ (pins S) (value seed) with
  | none =>
    rw [e] at h
    rintro ⟨g,d,u⟩
    exact h _ ((j.sound g).mpr ((j.address g).mp ⟨d,u⟩))
  | some g =>
    rw [e] at h
    refine ⟨j.retract h.1,fun a => ?_⟩
    change restrict g = seed
    rw [h.2 ((j.sound seed).mpr a)]
    rfl

theorem success : (j.compile cw seed).isSome = true ↔ ∃ f d, j.works f d := by
  have h := j.correct cw seed
  cases e : j.compile cw seed with
  | none =>
    rw [e] at h
    exact ⟨by simp,fun u => (h u).elim⟩
  | some g =>
    rw [e] at h
    exact ⟨fun _ => ⟨g,(j.address g).mpr h.1⟩,fun _ => rfl⟩

end Job

namespace Scene
variable {F X : Type} (q : Scene F W X S V Bool) (p : Policy F)

noncomputable def job : Job W S V := by
  classical
  exact ⟨fun w => (q.source w).map id (q.issue.key p),q.read.key p,q.answer,
    fun w => decide (q.live p w)⟩

theorem erasure (f : S → Bool) (d : V → Bool → Bool) :
    (q.job p).works f d ↔ q.Local p f d := by
  have k (w) : value f ((q.source w).map id (q.issue.key p)) =
      value (fun x => f (q.issue.key p x)) (q.source w) := by cases q.source w <;> rfl
  simp only [Job.works,job,Local,decide_eq_true_eq,k]

theorem synthesis [DecidableEq S] [DecidableEq V] (cw : Cover W) (seed : S → Bool) :
    ((q.job p).compile cw seed).isSome = true ↔ meets p (loss q.rule) := by
  rw [Job.success,← q.criterion]
  simp only [feasible,q.erasure]

end Scene
end Koto.Belfry
