import Proof.RoleCycleLive

/-! An arbitrary role program has only finitely many request futures as
    soon as two distinct answer counts become indistinguishable. -/
namespace Koto.RecursiveFunctions.Usage.Roles
open Koto.OpenHandler.Discard Koto.OpenHandler.Discard.Recursive
open Cycle (requests after_path Adequate)

def FiniteReports (n : Nat) (e : Term) (name : Fin n → α) (R : α → Type) : Prop :=
  ∃ (M : Type), Nonempty (Enumeration M) ∧ ∃ send : Residual n e → M, Adequate name R send

private theorem coherent (e : Term) (name : Fin n → α) : Coherent (requests e name) := by
  refine ⟨⟨[],_,_,.stop,rfl,by simp⟩,?_⟩
  rintro u v b ⟨w,a,z,p,eq,_⟩
  obtain ⟨x,y,rfl,hx,_⟩ := List.append_eq_map_iff.mp eq
  obtain ⟨_,_,q⟩ := p.prefix
  exact ⟨_,_,_,q,hx.symm,by simp⟩

variable {name : Fin n → α} {R : α → Type}

theorem requests_iff [DecidableEq α] (reply : ∀ a, R a) (x y : Term) :
    Indistinguishable (requests x name) (requests y name) R ↔
      requests x name = requests y name := by
  constructor
  · intro h
    have cuts := ((clients_iff reply _ _ (coherent x name) (coherent y name)).mp h).2 trivial
    exact congrArg (OpenHandler.Discard.Recursive.Source.mk True)
      (funext (fun w => funext (fun b => propext (cuts w b))))
  · intro eq Y s; rw [eq]

theorem report_iff [DecidableEq α] (reply : ∀ a, R a) (send : Residual n e → M) :
    Adequate name R send ↔ ∀ p q, send p = send q →
      requests p.remaining name = requests q.remaining name := by
  constructor
  · intro ok p q eq
    apply (requests_iff reply _ _).mp
    intro Y s
    obtain ⟨read,spec⟩ := ok s
    rw [← spec,← spec,eq]
  · intro ok Y s
    refine ⟨fun m => ∃ q, send q = m ∧ Allows (requests q.remaining name) s,fun p => ?_⟩
    exact ⟨fun ⟨q,eq,pass⟩ => (ok q p eq) ▸ pass,fun pass => ⟨p,rfl,pass⟩⟩

namespace Residual

private theorem earlier (p q : Residual n e) (le : p.word.length ≤ q.word.length) :
    p.word <+: q.word := by
  rcases p.path.compare q.path with ⟨_,w,_,_,h⟩ | ⟨_,w,_,_,h⟩
  · exact ⟨w,h.symm⟩
  · rw [h,List.length_append] at le
    rw [h,List.eq_nil_of_length_eq_zero (show w.length = 0 by omega),List.append_nil]
    exact List.prefix_rfl

theorem same_age (p q : Residual n e) (name : Fin n → α) (eq : p.word.length = q.word.length) :
    requests p.remaining name = requests q.remaining name := by
  suffices (requests p.remaining name).cut = (requests q.remaining name).cut from
    congrArg (OpenHandler.Discard.Recursive.Source.mk True) this
  funext w b
  exact propext (by rw [after_path p.path,after_path q.path,(p.earlier q (Nat.le_of_eq eq)).eq_of_length eq])

/-- Remove the segment between two indistinguishable cuts, retaining
    the whole later suffix, including any final result. -/
private theorem shorten (p q : Residual n e) (lt : p.word.length < q.word.length)
    (eq : requests p.remaining name = requests q.remaining name)
    (z : Residual n e) (le : q.word.length ≤ z.word.length) :
    ∃ y : Residual n e, y.word.length < z.word.length ∧
      requests y.remaining name = requests z.remaining name := by
  obtain ⟨v,hv⟩ := q.earlier z le
  have hit : (requests q.remaining name).cut (v.map name) .pending := by
    rw [after_path q.path,← List.map_append,hv]
    exact ⟨_,_,_,z.path,rfl,by simp⟩
  rw [← eq] at hit
  obtain ⟨w,_,_,t,vis,_⟩ := hit
  refine ⟨⟨_,_,_,p.path.append t⟩,?_,?_⟩
  · have len := congrArg List.length vis
    simp only [List.length_map] at len
    change (p.word ++ w).length < z.word.length
    rw [← hv,List.length_append,List.length_append]
    omega
  · suffices (requests _ name).cut = (requests z.remaining name).cut from
      congrArg (OpenHandler.Discard.Recursive.Source.mk True) this
    funext u b
    apply propext
    rw [after_path t,← vis,eq,after_path q.path,after_path z.path,← hv,List.map_append,List.append_assoc]

private theorem representative (p q : Residual n e) (lt : p.word.length < q.word.length)
    (eq : requests p.remaining name = requests q.remaining name) (z : Residual n e) :
    ∃ y : Residual n e, y.word.length < q.word.length ∧
      requests y.remaining name = requests z.remaining name := by
  by_cases le : q.word.length ≤ z.word.length
  · obtain ⟨y,shorter,same⟩ := shorten p q lt eq z le
    obtain ⟨x,small,h⟩ := representative p q lt eq y
    exact ⟨x,small,h.trans same⟩
  · exact ⟨z,by omega,rfl⟩
termination_by z.word.length

theorem collision (p q : Residual n e) (lt : p.word.length < q.word.length)
    (eq : requests p.remaining name = requests q.remaining name) (R : α → Type) :
    FiniteReports n e name R := by
  let rep (z : Residual n e) := Classical.choose (representative p q lt eq z)
  have spec (z : Residual n e) : (rep z).word.length < q.word.length ∧
      requests (rep z).remaining name = requests z.remaining name :=
    Classical.choose_spec (representative p q lt eq z)
  let send (z : Residual n e) : Fin q.word.length := ⟨_,(spec z).1⟩
  refine ⟨_,⟨⟨List.finRange _,List.mem_finRange⟩⟩,send,?_⟩
  intro Y s
  refine ⟨fun i => ∃ z, send z = i ∧ Allows (requests z.remaining name) s,fun z => ?_⟩
  constructor
  · rintro ⟨y,h,ok⟩
    have same := (rep y).same_age (rep z) name (congrArg Fin.val h)
    rwa [← (spec z).2,← same,(spec y).2]
  · exact fun yes => ⟨z,rfl,yes⟩

end Residual

/-- With no finite adequate report, each answer count that occurs is a
    different future. The conclusion is independent of internal step counts. -/
theorem age_exact_of_infinite [DecidableEq α] (reply : ∀ a, R a) (no : ¬ FiniteReports n e name R)
    (p q : Residual n e) :
    Indistinguishable (requests p.remaining name) (requests q.remaining name) R ↔
      p.word.length = q.word.length := by
  rw [requests_iff reply]
  constructor
  · intro h
    rcases Nat.lt_trichotomy p.word.length q.word.length with lt | eq | gt
    · exact False.elim (no (p.collision q lt h R))
    · exact eq
    · exact False.elim (no (q.collision p gt h.symm R))
  · exact p.same_age q name

end Koto.RecursiveFunctions.Usage.Roles
