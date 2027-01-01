import PrismRun

/-! Exact boundary for a branch-only implementation in which every
transcript of replies must be a possible observation of a single world. -/
namespace Koto.Prism

open Lookout

variable {E Y Z : Type} {p : Order E} {w v u : World E} {i j : E}
    {f : World E → Y} {xs : List E}

variable {feed : Feed E} {n : Nat} {g : Context E} {y : Y} {t : Script E Y} {log : Log E}

def Robust (p : Order E) (g : Context E) (t : Script E Y) (n : Nat) :=
  ∀ feed log y, Walk feed n t log y → ∃ w, p.Cut w ∧ g.Fits w ∧ Records w log

def overrideAt (feed : Feed E) (n : Nat) (b : Bool) : Feed E :=
  fun k i => if k = n then b else feed k i

theorem Walk.after (r : Walk feed n t log y) {k : Nat} (h : k < n) (b : Bool) :
    Walk (overrideAt feed k b) n t log y := by
  induction r with
  | ret => exact .ret
  | yes a _ ih =>
    exact .yes (by simp [overrideAt,Ne.symm (Nat.ne_of_lt h),a]) (ih (Nat.lt_succ_of_lt h))
  | no a _ ih =>
    exact .no (by simp [overrideAt,Ne.symm (Nat.ne_of_lt h),a]) (ih (Nat.lt_succ_of_lt h))

variable [DecidableRel p.rel]

theorem Robust.direct (safe : Robust p g t n) : Direct p g t := by
  induction t generalizing g n with
  | ret => exact .ret
  | probe i l r left right =>
    have yes : Robust p (g.hit p i) l (n+1) := by
      intro raw xs z run
      obtain ⟨x,c,h,a⟩ := safe _ _ _ (.yes (by simp [overrideAt])
        (run.after (Nat.lt_succ_self n) true))
      exact ⟨x,c,hitFits c h ((a i _ List.mem_cons_self).mpr rfl),
        fun _ _ m => a _ _ (List.mem_cons_of_mem _ m)⟩
    have no : Robust p (g.miss p i) r (n+1) := by
      intro raw xs z run
      obtain ⟨x,c,h,a⟩ := safe _ _ _ (.no (by simp [overrideAt])
        (run.after (Nat.lt_succ_self n) false))
      exact ⟨x,c,missFits c h (fun b => Bool.false_ne_true ((a i _ List.mem_cons_self).mp b)),
        fun _ _ m => a _ _ (List.mem_cons_of_mem _ m)⟩
    refine .probe ?_ (left yes) (right no)
    obtain ⟨_,_,a⟩ := terminates (.probe i l r) (fun _ _ => true) n
    obtain ⟨_,_,b⟩ := terminates (.probe i l r) (fun _ _ => false) n
    obtain ⟨x,_,h,e⟩ := safe _ _ _ a
    obtain ⟨z,_,k,d⟩ := safe _ _ _ b
    cases a with
    | no a _ => contradiction
    | yes =>
      cases b with
      | yes b _ => contradiction
      | no =>
        exact ⟨Bool.eq_false_iff.mpr (fun t => Bool.false_ne_true
          ((d i false List.mem_cons_self).mp (k.1 i t))),
          Bool.eq_false_iff.mpr (fun t => h.2 i t ((e i true List.mem_cons_self).mpr rfl))⟩

theorem Direct.robust (s : Sound p g) (d : Direct p g t) (n : Nat) : Robust p g t n := by
  intro feed log y r
  let low : World E := fun _ => False
  let top : World E := fun _ => True
  obtain ⟨x,c,_,_,h,a⟩ := d.realize (u:=low) (v:=top) r s
    (fun _ _ _ b => b) (fun _ _ _ b => b) (fun _ _ => trivial)
    ⟨fun _ _ e => e.elim,fun _ _ _ => trivial⟩
    ⟨fun _ e => e.elim,fun _ _ => trivial⟩
  exact ⟨x,c,h,a⟩

theorem Direct.fixed (d : Direct p g t) : stage p g t = t := by
  induction d with
  | ret => rfl
  | probe m _ _ a b => simp [stage,m.1,m.2,a,b]

theorem exactBoundary (s : Sound p g) :
    Robust p g t n ↔ stage p g t = t := by
  refine ⟨fun h => h.direct.fixed,fun h => ?_⟩
  have d := emitted p g t
  rw [h] at d
  exact d.robust s n

theorem idempotent (p : Order E) [DecidableRel p.rel] (g : Context E) (t : Script E Y) :
    stage p g (stage p g t) = stage p g t := (emitted p g t).fixed

def nodes : Script E Y → Nat
  | .ret _ => 0
  | .probe _ l r => 1 + nodes l + nodes r

theorem size (p : Order E) [DecidableRel p.rel] (g : Context E) (t : Script E Y) :
    nodes (stage p g t) ≤ nodes t := by
  induction t generalizing g with
  | ret => exact Nat.le_refl _
  | probe i l r a b =>
    rw [stage,nodes]
    split
    · have := a g
      omega
    split
    · have := b g
      omega
    rw [nodes]
    exact Nat.add_le_add (Nat.add_le_add_left (a _) _) (b _)

end Koto.Prism
