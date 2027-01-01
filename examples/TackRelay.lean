import TackGate

/-! Route installation may invalidate the historical order. Its
observable history is indexed by event, including earlier receipts. -/
namespace Koto.TackRelay
open RippleCut RippleClock RippleClock.Event RipplePorts RippleExec TackSpan
variable {A V W R : Type} [DecidableEq A] (p q : Program A V W R)

def Caches (l : Cut A) (i : A) (cell : Nat) (w : W) :=
  ∃ r, pending p.src i l r ∧ address p i r = cell ∧ frame p r (p.src r i) = w

/-- No comparison of producer identities, orders, or discarded messages. -/
structure Fits (l : Cut A) : Prop where
  down : Closed (Dep q.src) l
  registers : ∀ i r, l (take r i) → ¬ l (take (r+1) i) →
    value p (r+1) i = value q (r+1) i
  idle : ∀ i, ¬ l (take 0 i) → p.initial i = q.initial i
  banks : ∀ i cell w, Caches p l i cell w ↔ Caches q l i cell w

variable {l : Cut A} {x y : State A V W} {es : List (Event A)} {os : List (Option R)}

theorem install (a : Related p x l) : Related q x l ↔ Fits p q l := by
  have index (i : A) (r) : l (take r i) ↔ 2*r+1 < x.pc i := a.cursor _
  constructor
  · intro b
    have regs (i) := (a.state i).symm.trans (b.state i)
    refine ⟨b.closed,?_,?_,fun i j w => (a.memory i j w).symm.trans (b.memory i j w)⟩
    · intro i r m h
      rw [index] at m h
      rw [← show x.pc i / 2 = r+1 by omega]
      exact regs i
    intro i m
    rw [index] at m
    have z := regs i
    rw [show x.pc i / 2 = 0 by omega] at z
    exact z
  intro f
  refine ⟨f.down,a.cursor,fun i j w => (a.memory i j w).trans (f.banks i j w),?_⟩
  intro i
  rw [a.state]
  cases h : x.pc i / 2 with
  | zero => exact f.idle i (by rw [index]; omega)
  | succ r => exact f.registers i r (by rw [index]; omega) (by rw [index]; omega)

def seen (x : State A V W) (e : Event A) := rank e < x.pc (site e)
def Same (l : Cut A) := ∀ e, l e → reply p e = reply q e

inductive Run : Program A V W R → State A V W → List (Event A) →
    Program A V W R → State A V W → List (Option R) → Prop where
  | nil (pr : Program A V W R) (v : State A V W) : Run pr v [] pr v []
  | doStep {pr qr w v z e ev o obs} : Step pr w e v o → Run pr v ev qr z obs →
      Run pr w (e::ev) qr z (o::obs)
  | change {pr qr t w v ev obs} : Fits pr qr (seen w) → Same pr qr (seen w) →
      Run qr w ev t v obs → Run pr w ev t v obs

variable {p q}

theorem fixed (run : Exec p x es y os) : Run p x es p y os := by
  induction run with
  | nil => exact .nil _ _
  | cons h _ ih => exact .doStep h ih

theorem erase (run : Run p x es q y os) (a : Related p x l) :
    ∃ t, Related q y t ∧ Sub l t ∧ es.Nodup ∧
      (∀ e, e ∈ es ↔ t e ∧ ¬ l e) ∧ Same p q l ∧ os = es.map (reply q) := by
  induction run generalizing l with
  | nil =>
    exact ⟨l,a,fun _ => id,.nil,by simp,fun _ _ => rfl,rfl⟩
  | @change p u q x y es os f same _ ih =>
    have h : seen x = l := funext fun e => propext (a.cursor e).symm
    rw [h] at f same
    obtain ⟨t,b,s,d,m,r,o⟩ := ih ((install _ _ a).mpr f)
    exact ⟨t,b,s,d,m,fun e he => (same e he).trans (r e he),o⟩
  | @doStep p q x y z e es o os step _ ih =>
    obtain ⟨go,b,out⟩ := preserve p a step
    obtain ⟨t,c,s,d,m,r,h⟩ := ih b
    refine ⟨t,c,fun _ u => s _ (.inr u),List.nodup_cons.mpr ⟨?_,d⟩,?_,
      fun _ u => r _ (.inr u),?_⟩
    · exact fun u => ((m e).mp u).2 (.inl rfl)
    · intro i
      rw [List.mem_cons,m]
      by_cases eq : i = e
      · subst i
        exact iff_of_true (.inl rfl) ⟨s _ (.inl rfl),go.1⟩
      simp only [RippleCut.insert,eq,false_or]
    rw [List.map,out,r e (.inl rfl),h]

/-- Re-execute from scratch on the final architecture. The same
event-indexed results are obtained, possibly in another order. -/
theorem replay (xs : List A) (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (n : Nat)
    (run : Run p (start p) es q y os) (done : Done n y) :
    (∃ order, es.Perm order ∧ Exec q (start q) order y (order.map (reply q))) ∧
    es.length = 2*n*xs.length ∧ os = es.map (reply q) ∧
    y.localVal = value q n ∧ ∀ i cell, y.inbox i cell = none := by
  obtain ⟨t,rel,s,d,m,_,out⟩ := erase run (initial p)
  obtain rfl := (stop q n rel).mp done
  obtain ⟨order,path⟩ := finish q.src xs all n s
  obtain ⟨z,ex,b⟩ := lower q (initial q) path
  have perm := (List.perm_ext_iff_of_nodup d (once path)).mpr
    (fun e => (m e).trans (items path e).symm)
  rw [unique q b rel] at ex
  exact ⟨⟨order,perm,ex⟩,perm.length_eq.trans (work _ xs all nd n path),out,final _ n rel⟩

end Koto.TackRelay
