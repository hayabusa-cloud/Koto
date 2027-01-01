import Proof.RecursiveBodies

/-! A finite experiment can contain any number of free instructions.
    Its depth counts only the chosen observations. A failed experiment
    has no result and cannot continue. -/
namespace Koto.RecursiveRelation

structure Test (L R C O : Type) where
  left : L → O
  right : R → O
  stepL : L → C → Option L
  stepR : R → C → Option R
  cost : C → Nat

namespace Test

variable {L R C O : Type}
abbrev State (L R : Type) := Option L × Option R
abbrev Query (L R : Type) := Nat × State L R

def budget (L R : Type) : Discipline (Query L R) where
  legal _ := True
  future q p := p.1 ≤ q.1 ∧ p.2 = q.2

variable (t : Test L R C O)

def now (s : State L R) := s.1.map t.left = s.2.map t.right

def move (s : State L R) (c : C) : State L R :=
  (s.1.bind fun x => t.stepL x c, s.2.bind fun y => t.stepR y c)

def body (T : Query L R → Prop) (q : Query L R) : Prop :=
  t.now q.2 ∧ (q.2.1.isSome = true → ∀ c, t.cost c ≤ q.1 → T (q.1 - t.cost c, t.move q.2 c))

theorem positive : Positive t.body :=
  fun _ _ le _ h => ⟨h.1,fun live c lim => le _ (h.2 live c lim)⟩

theorem stable {T} (ok : Admits (budget L R) T) :
    Admits (budget L R) (t.body T) where
  supported _ _ := trivial
  extend := by
    rintro ⟨n,s⟩ ⟨m,u⟩ ⟨(lt : m ≤ n),(eq : u = s)⟩ h
    subst u
    refine ⟨h.1,fun live c lim => ok.extend _ _ ?_ (h.2 live c (Nat.le_trans lim lt))⟩
    exact ⟨Nat.sub_le_sub_right lt _,rfl⟩

def layer : Layer (budget L R) where
  Index := Unit
  apply A := t.body (A ())
  mono _ _ h := t.positive _ _ (h ())
  closed _ h := t.stable (h ())

def protocol : Shape (budget L R) := .mu (.form t.layer fun _ => .var 0)

def related := greatest (budget L R) t.body

theorem interpretation (ρ : Env (Query L R)) : t.protocol.denote ρ = t.related := rfl

theorem unfold : Solves t.body t.related :=
  exact_unfold t.positive fun _ ok => t.stable ok

def price (t : Test L R C O) : List C → Nat
  | [] => 0
  | c::cs => t.cost c + t.price cs

def run (s : State L R) (cs : List C) : State L R := cs.foldl t.move s

def passes (q : Query L R) := ∀ cs, t.price cs ≤ q.1 → t.now (t.run q.2 cs)

theorem refused (cs : List C) : t.run (none,none) cs = (none,none) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact ih

theorem sound {T} (post : ∀ q, T q → t.body T q) (q) (h : T q) : t.passes q := by
  intro cs
  induction cs generalizing q with
  | nil => exact fun _ => (post q h).1
  | cons c cs ih =>
    rw [price]
    intro limit
    have pay : t.cost c ≤ q.1 := Nat.le_trans (Nat.le_add_right _ _) limit
    by_cases live : q.2.1.isSome = true
    · exact ih _ ((post q h).2 live c pay) (show t.price cs ≤ q.1 - t.cost c by omega)
    · have now := (post q h).1
      obtain ⟨n,a,b⟩ := q
      cases a <;> cases b <;> simp [Test.now] at live now
      rw [refused]
      rfl

theorem complete : ∀ q, t.passes q → t.related q := by
  have stableTests : Admits (budget L R) t.passes := by
    refine ⟨fun _ _ => trivial,?_⟩
    intro q p e h cs lim
    rw [e.2]
    exact h cs (Nat.le_trans lim e.1)
  apply coinduction stableTests
  intro q h
  refine ⟨h [] (Nat.zero_le _),?_⟩
  intro _ c lim cs rest
  apply h (c :: cs)
  change t.cost c + t.price cs ≤ q.1
  change t.price cs ≤ q.1 - t.cost c at rest
  omega

theorem exact (q) : t.related q ↔ t.passes q :=
  ⟨t.sound (fun i => (t.unfold i).mp) q,t.complete q⟩

theorem all_depths (s : State L R) :
    (∀ n, t.related (n,s)) ↔ ∀ cs, t.now (t.run s cs) := by
  constructor
  · exact fun h cs => (t.exact _).mp (h (t.price cs)) cs (Nat.le_refl _)
  · exact fun h _ => t.complete _ fun cs _ => h cs

/-- If all actual children have smaller budgets, the equation alone
    determines the relation. -/
theorem unique_paid (paid : ∀ c, 0 < t.cost c) {T} (h : Solves t.body T) :
    T = t.related := by
  have wf : WellFounded (fun _ _ : State L R => False) :=
    .intro fun q => .intro q fun _ e => e.elim
  refine unique (ranked wf) ?_ h t.unfold
  intro q A B eq
  apply and_congr_right
  intro _
  have ask (c : C) (lim : t.cost c ≤ q.1) :
      A (q.1 - t.cost c,t.move q.2 c) ↔ B (q.1 - t.cost c,t.move q.2 c) := by
    obtain ⟨n,s⟩ := q
    apply eq
    exact .left _ _ (Nat.sub_lt (Nat.lt_of_lt_of_le (paid c) lim) (paid c))
  exact ⟨fun a l c lim => (ask c lim).mp (a l c lim),fun b l c lim => (ask c lim).mpr (b l c lim)⟩

/-- Following a refusal produces no further question. -/
def asks (p q : Query L R) := q.2.1.isSome = true ∧
  ∃ c, t.cost c ≤ q.1 ∧ p = (q.1 - t.cost c, t.move q.2 c)

def finite (q : Query L R) := t.related q ∧ Acc t.asks q

theorem finite_unfold : Solves t.body t.finite := by
  intro q
  constructor
  · rintro ⟨rel,tree⟩
    obtain ⟨head,next⟩ := (t.unfold q).mp rel
    exact ⟨head,fun l c h => ⟨next l c h,tree.inv ⟨l,c,h,rfl⟩⟩⟩
  · rintro ⟨head,next⟩
    refine ⟨(t.unfold q).mpr ⟨head,fun l c h => (next l c h).1⟩,.intro q ?_⟩
    rintro _ ⟨l,c,h,rfl⟩
    exact (next l c h).2

theorem finite_stable : Admits (budget L R) t.finite := by
  refine ⟨fun _ _ => trivial,?_⟩
  intro q p e h
  refine ⟨(admissible _ _).extend q p e h.1,?_⟩
  have tree := h.2
  clear h
  induction tree generalizing p with
  | intro q _ ih =>
    refine .intro p ?_
    rintro _ ⟨l,c,h,rfl⟩
    have live : q.2.1.isSome = true := by rw [← e.2]; exact l
    apply ih _ ⟨live,c,Nat.le_trans h e.1,rfl⟩
    exact ⟨Nat.sub_le_sub_right e.1 _,congrArg (fun s => t.move s c) e.2⟩

theorem least {S} (pre : ∀ q, t.body S q → S q) (q) (h : t.finite q) : S q := by
  obtain ⟨rel,acc⟩ := h
  induction acc with
  | intro q _ ih =>
    obtain ⟨head,next⟩ := (t.unfold q).mp rel
    exact pre q ⟨head,fun l c h => ih _ ⟨l,c,h,rfl⟩ (next l c h)⟩

/-- The equation determines an answer at q precisely if a test can
    distinguish the states or the test tree is well founded there. -/
theorem determined_iff (q : Query L R) :
    (∀ S, Admits (budget L R) S → Solves t.body S → (S q ↔ t.related q)) ↔
      (t.passes q → Acc t.asks q) := by
  constructor
  · intro eq h
    exact ((eq t.finite t.finite_stable t.finite_unfold).mpr (t.complete q h)).2
  · intro tree S _ sol
    exact ⟨fun h => t.complete q (t.sound (fun x => (sol x).mp) q h),
      fun rel => t.least (fun x => (sol x).mpr) q ⟨rel,tree ((t.exact q).mp rel)⟩⟩

end Test
end Koto.RecursiveRelation
