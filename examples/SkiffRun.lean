import TernRun

/-! A patch changes finitely many decisions together. A dependency
R x y means installing x requires y already installed or in this patch. -/
namespace Koto.Skiff
variable {E : Type}

abbrev Mark (E : Type) := E → Prop

structure Order (E : Type) where
  dep : E → E → Prop
  self : ∀ e, dep e e
  via : ∀ {x y z}, dep x y → dep y z → dep x z

instance : CoeFun (Order E) (fun _ => E → E → Prop) := ⟨Order.dep⟩

def Sub (u v : Mark E) := ∀ e, u e → v e
def SumOf (u v : Mark E) : Mark E := fun e => u e ∨ v e
def Extra (u v : Mark E) : Mark E := fun e => v e ∧ ¬u e
def Small (u : Mark E) := ∃ l : List E, ∀ x, u x → x ∈ l

theorem Small.sub {u v : Mark E} (h : Small v) (le : Sub u v) : Small u := by
  obtain ⟨l,c⟩ := h
  exact ⟨l,fun x a => c x (le x a)⟩

theorem Small.union {u v : Mark E} (h : Small u) (g : Small v) : Small (SumOf u v) := by
  obtain ⟨l,c⟩ := h
  obtain ⟨k,d⟩ := g
  exact ⟨l++k,fun x a => List.mem_append.mpr (Or.imp (c x) (d x) a)⟩

theorem Small.family {A : Type} {p : Mark A} {s : A → Mark E}
    (fin : Small p) (each : ∀ a, p a → Small (s a)) :
    Small (fun x => ∃ a, p a ∧ s a x) := by
  classical
  obtain ⟨l,c⟩ := fin
  let f := fun a => if t : p a then (each a t).choose else []
  refine ⟨l.flatMap f,?_⟩
  rintro x ⟨a,h,b⟩
  exact List.mem_flatMap.mpr ⟨a,c a h,by simpa only [f,dite_eq_left h] using (each a h).choose_spec x b⟩

structure Permit (E : Type) where
  ok : Mark E → Prop
  less : ∀ {u v}, Sub u v → ok v → ok u
  idle : ok (fun _ => False)

variable (R : Order E) (C : Permit E)

def Cut (u : Mark E) := ∀ ⦃x y⦄, u x → R x y → u y
def Together (e : E) : Mark E := fun y => R e y ∧ R y e

structure Step (u v : Mark E) : Prop where
  keep : Sub u v
  closed : Cut R v
  finite : Small (Extra u v)
  auth : C.ok (Extra u v)

inductive Run : Mark E → Mark E → Prop where
  | stop (u) : Run u u
  | push {u v w} (r : Run u v) (s : Step R C v w) : Run u w

def Built (u) := Run R C (fun _ => False) u

variable {R C} {u v w : Mark E}

theorem Run.join (p : Run R C u v) (q : Run R C v w) : Run R C u w := by
  induction q with
  | stop => exact p
  | push _ h ih => exact .push ih h

theorem Run.keep (p : Run R C u v) : Sub u v := by
  induction p with
  | stop => exact fun _ a => a
  | push _ h ih => exact fun x a => h.keep x (ih x a)

theorem Built.cut (h : Built R C u) : Cut R u := by
  unfold Built at h
  cases h with
  | stop => exact fun _ _ a => False.elim a
  | push _ s => exact s.closed

theorem Built.small (h : Built R C u) : Small u := by
  unfold Built at h
  induction h with
  | stop => exact ⟨[],fun _ a => False.elim a⟩
  | @push v w _ s ih =>
    exact (ih.union s.finite).sub (fun x h => (Classical.em (v x)).imp id (fun n => ⟨h,n⟩))

theorem Run.overlay (h : Run R C u v) (c : Cut R w) :
    Run R C (SumOf w u) (SumOf w v) := by
  induction h with
  | stop => exact .stop _
  | @push a b _ s ih =>
    have d : Sub (Extra (SumOf w a) (SumOf w b)) (Extra a b) := by
      rintro e ⟨x,n⟩
      exact ⟨x.resolve_left (fun a => n (.inl a)),fun b => n (.inr b)⟩
    refine .push ih ⟨fun i => Or.imp_right (s.keep i),?_,s.finite.sub d,C.less d s.auth⟩
    intro i j m t
    exact m.imp (fun f => c f t) (fun f => s.closed f t)

theorem Built.after (h : Built R C v) (c : Cut R u) : Run R C u (SumOf u v) := by
  have g := Run.overlay h c
  have e : SumOf u (fun _ => False) = u := funext fun e => or_false (u e)
  rw [e] at g
  exact g

theorem Built.union (h : Built R C u) (g : Built R C v) : Built R C (SumOf u v) :=
  Run.join h (g.after h.cut)

theorem Built.extend (h : Built R C v) (c : Cut R u) (s : Sub u v) : Run R C u v := by
  have eq : SumOf u v = v :=
    funext fun i => propext ⟨fun a => a.elim (s i) id,Or.inr⟩
  exact eq ▸ h.after c

end Koto.Skiff
