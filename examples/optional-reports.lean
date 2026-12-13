import Proof.Audit

/-! Deriving mandatory reports when other deliveries are optional.
The observer never receives a signal that collection has finished.
The order on evidence describes which observations can be extended. -/
namespace Koto.Notice
open ReportKernel
variable {W E T I X : Type}

structure Feed (W E : Type) where
  worlds : List W
  final : W → E
  below : E → E → Bool
  refl : ∀ e, below e e = true
  trans : ∀ {a b c}, below a b = true → below b c = true → below a c = true

variable (s : Feed W E) (f : W → Bool) (tag : W → T)

/-- Any finite delay is allowed, including before the first observation.
The full evidence of a world with no senders can be empty. -/
structure Delivery (x : W) (h : Nat → E) : Prop where
  grows : ∀ {i j}, i ≤ j → s.below (h i) (h j) = true
  arrives : ∃ n, ∀ k ≥ n, h k = s.final x

theorem Delivery.compatible {s : Feed W E} {x h} (run : Delivery s x h) (n : Nat) :
    s.below (h n) (s.final x) = true := by
  obtain ⟨k,hk⟩ := run.arrives
  rw [← hk (max k n) (Nat.le_max_left ..)]
  exact run.grows (Nat.le_max_right ..)

/-- The clock and the entire local history are available to a monitor. -/
abbrev Monitor (T E : Type) := T → (n : Nat) → (Fin (n+1) → E) → Option Bool

def Safe (run : Monitor T E) : Prop :=
  ∀ x ∈ s.worlds, ∀ h, Delivery s x h → ∀ n d,
    run (tag x) n (fun i => h i) = some d → f x = d

def Live (run : Monitor T E) : Prop :=
  ∀ x ∈ s.worlds, ∀ h, Delivery s x h → ∃ n, run (tag x) n (fun i => h i) = some (f x)

def Separates : Prop :=
  ∀ x ∈ s.worlds, ∀ y ∈ s.worlds, s.below (s.final x) (s.final y) = true →
    tag x = tag y → f x = f y

/-- A second world can reproduce every observation so far, including
the duration of the delay, then supply all its outstanding evidence. -/
theorem forced {run : Monitor T E} (safe : Safe s f tag run) {x h} (path : Delivery s x h)
    (n : Nat) {d} (out : run (tag x) n (fun i => h i) = some d)
    (y : W) (hy : y ∈ s.worlds) (same : tag x = tag y)
    (can : s.below (h n) (s.final y) = true) : f y = d := by
  let k := fun i => if i ≤ n then h i else s.final y
  have next : Delivery s y k := by
    refine ⟨fun {i j} ij => ?_,n+1,fun m hm => ite_eq_right (by omega)⟩
    unfold k
    split <;> split
    · exact path.grows ij
    · exact s.trans (path.grows (by assumption)) can
    · omega
    · exact s.refl _
  have agree : (fun i : Fin (n+1) => k i) = fun i : Fin (n+1) => h i :=
    funext fun i => ite_eq_left (Nat.le_of_lt_succ i.isLt)
  apply safe y hy k next n
  rw [agree,← same]
  exact out

section
variable [DecidableEq T]

/-- The empty fiber has no answer. A reachable fiber yields an answer
exactly when every compatible world requires it. -/
def read (t : T) (e : E) : Option Bool := do
  let xs := s.worlds.filter fun y => decide (t = tag y) && s.below e (s.final y)
  let x ← xs.head?
  if xs.all fun y => f y == f x then some (f x) else none

theorem read_iff {x : W} (hx : x ∈ s.worlds) {e : E}
    (can : s.below e (s.final x) = true) (d : Bool) :
    read s f tag (tag x) e = some d ↔
      ∀ y ∈ s.worlds, tag x = tag y → s.below e (s.final y) = true → f y = d := by
  let xs := s.worlds.filter fun y => decide (tag x = tag y) && s.below e (s.final y)
  have member (y) : y ∈ xs ↔ y ∈ s.worlds ∧ tag x = tag y ∧ s.below e (s.final y) = true := by
    simp [xs]
  have live := (member x).mpr ⟨hx,rfl,can⟩
  have eq : (∀ y ∈ s.worlds, tag x = tag y → s.below e (s.final y) = true → f y = d) ↔
      ∀ y ∈ xs, f y = d := by simp only [member,and_imp]
  rw [eq]
  change (xs.head?.bind fun z => if xs.all (fun y => f y == f z) then some (f z) else none) = _ ↔ _
  cases he : xs with
  | nil => simp [he] at live
  | cons a l =>
    simp only [List.head?_cons,Option.bind_some]
    split
    · rename_i all
      rw [List.all_eq_true] at all
      exact ⟨fun h y hy => (beq_iff_eq.mp (all y hy)).trans (Option.some.inj h),
        fun h => congrArg some (h _ List.mem_cons_self)⟩
    · rename_i bad
      refine ⟨by simp,fun h => (bad ?_).elim⟩
      exact List.all_eq_true.mpr fun y hy =>
        beq_iff_eq.mpr ((h y hy).trans (h a List.mem_cons_self).symm)

/-- Every safe answer, including a refusal, is already available from
the latest observation. In particular a timeout cannot add a verdict. -/
theorem earliest {run : Monitor T E} (safe : Safe s f tag run) {x h} (hx : x ∈ s.worlds)
    (path : Delivery s x h) (n : Nat) {d} (out : run (tag x) n (fun i => h i) = some d) :
    read s f tag (tag x) (h n) = some d :=
  (read_iff s f tag hx (path.compatible n) d).mpr (forced s f tag safe path n out)

theorem solvable_iff :
    (∃ run, Safe s f tag run ∧ Live s f tag run) ↔ Separates s f tag := by
  constructor
  · rintro ⟨run,safe,live⟩ x hx y hy le eq
    have done : Delivery s x (fun _ => s.final x) := ⟨fun _ => s.refl _,0,fun _ _ => rfl⟩
    obtain ⟨n,out⟩ := live x hx _ done
    exact (forced s f tag safe done n out y hy eq le).symm
  · intro split
    refine ⟨fun t n h => read s f tag t (h (Fin.last n)),?_,?_⟩
    · intro x hx h path n d out
      exact (read_iff s f tag hx (path.compatible n) d).mp out x hx rfl (path.compatible n)
    · intro x hx h path
      obtain ⟨n,hn⟩ := path.arrives
      refine ⟨n, (read_iff s f tag hx (path.compatible n) _).mpr ?_⟩
      rw [hn n (Nat.le_refl n)]
      exact fun y hy eq le => (split x hx y hy le eq).symm

end

/-- A challenge pairs a completed delivery with a world that can mimic it.
The installer does not get to see the pair. It only receives the reports. -/
abbrev Pairs := {p : W × W // p.1 ∈ s.worlds ∧ p.2 ∈ s.worlds ∧
  s.below (s.final p.1) (s.final p.2) = true}

variable (localInput : W → I → X)

def task : Task I X (Pairs s × Bool) (Pairs s) Bool :=
  let side := fun w : Pairs s × Bool => if w.2 then w.1.val.2 else w.1.val.1
  ⟨fun w => localInput (side w), Prod.fst, fun w d => f (side w) = d⟩

/-- Compile optional delivery into an ordinary mandatory report problem.
This exposes the existing least-report and composition tests to time-dependent
observers without giving the executable monitor an end-of-input event. -/
theorem mandatory_iff (emit : I → X → T) [DecidableEq (I → T)] :
    Works (task s f localInput) (ker emit) ↔
      ∃ run, Safe s f (fun w i => emit i (localInput w i)) run ∧
        Live s f (fun w i => emit i (localInput w i)) run := by
  rw [solvable_iff]
  constructor
  · intro works x hx y hy can eq
    let p : Pairs s := ⟨(x,y),hx,hy,can⟩
    obtain ⟨d,h⟩ := works (p,false)
    have a : f x = d := h (p,false) rfl (fun _ => rfl)
    have b : f y = d := h (p,true) rfl (congrFun eq)
    exact a.trans b.symm
  · rintro separates ⟨p,b⟩
    refine ⟨if b then f p.val.2 else f p.val.1,?_⟩
    rintro ⟨q,c⟩ eq same
    change p = q at eq
    subst q
    obtain ⟨hx,hy,can⟩ := p.property
    cases b <;> cases c
    · rfl
    · exact (separates _ hx _ hy can (funext same)).symm
    · exact separates _ hx _ hy can (funext same).symm
    · rfl

#koto_audit earliest
#koto_audit solvable_iff
#koto_audit mandatory_iff

end Koto.Notice
