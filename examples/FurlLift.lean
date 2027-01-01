import FurlProduct

/-! Each local execution is a projection of one common schedule.
The projection preserves the actual order, even at shared events. -/
namespace Koto.FurlLift
open RippleCut FurlCause FurlSpace FurlEvent FurlProduct FurlQueue FurlRun
open FurlEvent.Action FurlFlow

variable {E P I X : Type} {d : Edge E}

def event (b : Pipe d P) : Action → E
  | offer i => b.face.emit i
  | accept i => b.face.take i

def projectCut (b : Pipe d P) (s : Seen E) : Seen Action := s ∘ event b

structure Label (b : Pipe d P) where
  erase : E → Option Action
  matchItem : ∀ a i, erase a = some i ↔ a = event b i

variable {b : Pipe d P} (label : Label b) {s t : Seen E}

theorem earlier {i j} (r : FurlEvent.dep (project b.face) i j) :
    i ≠ j ∧ Forces d (event b i) (event b j) := by
  cases i <;> cases j <;> simp only [FurlEvent.dep,event,ne_eq] at *
  · exact ⟨fun m => Nat.ne_of_lt r.1 (Action.offer.inj m),r.2⟩
  · subst_vars
    exact ⟨by simp,b.face.post _⟩
  · exact ⟨by simp,r.2⟩
  exact ⟨fun m => Nat.ne_of_lt r (Action.accept.inj m),b.face.serial _ _ (Nat.le_of_lt r)⟩

theorem advance (cl : Closed d s) {a i} (r : Ready d s a) (m : label.erase a = some i) :
    Ready (FurlEvent.dep (project b.face)) (projectCut b s) i := by
  have e := (label.matchItem _ _).mp m
  subst a
  refine ⟨r.1,?_⟩
  intro j edge
  obtain ⟨n,g⟩ := earlier edge
  have h := g _ (extend cl r) (.inl rfl)
  exact h.resolve_left (fun z => n (Option.some.inj (((label.matchItem _ _).mpr z.symm).symm.trans m)))

theorem filter (net : I → Pipe d P) {l} (cl : Closed d s)
    (e : Run net s l t) :
    Steps (FurlEvent.dep (project b.face)) (projectCut b s)
      (l.filterMap label.erase) (projectCut b t) := by
  induction e with
  | nil => exact .nil _
  | @cons s xs t a r _ ih =>
    have u := ih (extend cl r.1)
    rw [List.filterMap_cons]
    cases z : label.erase a with
    | none =>
      have eq : projectCut b (RippleCut.insert s a) = projectCut b s := by
        funext i
        have n : event b i ≠ a := by
          intro g
          have y := (label.matchItem a i).mpr g.symm
          rw [z] at y
          contradiction
        simp [projectCut,RippleCut.insert,n]
      rw [eq] at u
      exact u
    | some i =>
      have eq : projectCut b (RippleCut.insert s a) = RippleCut.insert (projectCut b s) i := by
        funext j
        have iff : event b j = a ↔ j = i := by
          rw [eq_comm,← label.matchItem,z,Option.some.injEq,eq_comm]
        simp only [projectCut,Function.comp_apply,RippleCut.insert,iff]
      rw [eq] at u
      exact .cons (advance label cl r.1 z) u

variable [DecidableEq P] (net : I → Pipe d P)

theorem execute {l} {c z : Cut} {q : FIFO P X} {x : Nat → X} (cl : Closed d s)
    (e : Run net s l t) (a : projectCut b s = events c) (u : projectCut b t = events z)
    (m : Rep (project b.face) b.port x c q) :
    ∃ v, Exec (project b.face) b.port b.watch x c q (l.filterMap label.erase)
      (receipts b.port x (l.filterMap label.erase)) z v ∧
      Rep (project b.face) b.port x z v := by
  have k := filter label net cl e
  rw [a,u] at k
  obtain ⟨v,g⟩ := backward b.safe m k
  exact ⟨v,g,(forward b.safe m g).2.2⟩


/-- A single finite schedule realizes the family. The prefix chosen
by an arbitrary bounded scheduler can already be fixed. -/
theorem joint (start : Closed (link net) s) (sub : Sub s t)
    (pool : List E) (finite : ∀ i, t i → ¬ s i → i ∈ pool)
    (aim : Closed (link net) t) (ok : Open net s t)
    (faces : ∀ r, Label (net r)) (x : I → Nat → X) (c z : I → Cut)
    (q : I → FIFO P X)
    (source : ∀ r, projectCut (net r) s = events (c r))
    (target : ∀ r, projectCut (net r) t = events (z r))
    (init : ∀ r, Rep (project (net r).face) (net r).port (x r) (c r) (q r))
    {u ys} (pre : Run net s ys u) (bound : Sub u t) :
    ∃ zs, Run net s (ys ++ zs) t ∧
      ∀ r, let b := net r
           let steps := (ys ++ zs).filterMap (faces r).erase
           ∃ v, Exec (project b.face) b.port b.watch (x r) (c r) (q r)
             steps (receipts b.port (x r) steps) (z r) v ∧
             Rep (project b.face) b.port (x r) (z r) v := by
  obtain ⟨_,e⟩ := (FurlProduct.exact net start sub pool finite).mpr ⟨aim,ok⟩
  obtain ⟨l,tail,_⟩ := extendAll net start e ys pre bound
  have cl : Closed d s := fun _ _ h a => start _ _ h (.inl a)
  have firstPart := (compile net cl).mp pre
  have last : Closed d u := fun _ _ h a => closed start firstPart _ _ h (.inl a)
  have run := (compile net cl).mpr (append firstPart ((compile net last).mp tail))
  exact ⟨l,run,fun r => execute (faces r) net cl run (source r) (target r) (init r)⟩

end Koto.FurlLift
