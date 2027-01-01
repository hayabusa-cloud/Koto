import PennonChain

namespace Koto.Pennon.Tree
open Skiff
variable {m h : Nat}

theorem fromFan {s : Mark (Option (Readers m h))} (g : (fan _).Public s) :
    (net m h).Public s := by
  apply g.induct (Plant.beginAt _)
  rintro t p _ _ q ⟨u,r,rfl⟩
  cases p with
  | some j =>
    refine ⟨_,r.more (reader (j := j)),?_⟩
    funext x; simp [Plant.view,add,or_and_right,exists_or,net,expose,name,eq_comm]
  | none =>
    obtain ⟨j,t⟩ := fanPast q (d := Or.inl rfl)
    obtain ⟨y,k,e⟩ := t.resolve_left (by simp)
    have s : u (.inl j) := by
      cases y with
      | inl j' =>
        have z : j' = j := Option.some.inj (Option.some.inj e)
        exact z ▸ k
      | inr => simp [net,expose,name] at e
    obtain ⟨v,path,root,b⟩ := climb j 0 (by simp) s
    refine ⟨_,r.append path,?_⟩
    funext x; apply propext
    constructor
    · rintro ⟨i,f,z⟩
      rcases b i f with d|⟨l,rfl⟩
      · exact Or.inr ⟨_,d,z⟩
      simp [net,expose,name] at z
      exact Or.inl z.2.symm
    rintro (rfl|⟨i,t,d⟩)
    · exact ⟨_,root,by simp [net,expose,name]⟩
    exact ⟨i,path.keep i t,d⟩

theorem toFan {s : Mark (Option (Readers m h))} (g : (net m h).Public s) :
    (fan _).Public s := by
  apply g.induct (Plant.beginAt _)
  rintro t p _ _ ⟨v,q,e⟩ ⟨u,r,b⟩
  rw [identity (p := fan _) rfl] at b
  subst t
  refine ⟨_,r.more (i := p) ?_,identity (p := fan _) rfl _⟩
  cases p with
  | some => trivial
  | none =>
    have z : (net m h).view v none := (congrFun e none).mpr (Or.inl rfl)
    obtain ⟨x,c,k⟩ := z
    cases x with
    | inl => simp [net,expose,name] at k
    | inr =>
      obtain ⟨j,l⟩ := present q c
      have m := (congrFun e (some j)).mp ⟨_,l,rfl⟩
      exact ⟨j,m.resolve_left (by simp)⟩

theorem sharp (m h : Nat) :
    Owners (@name m h) ∧ (silent m h).length = h ∧
    (∀ x : Nodes m h, name x = none → x ∈ silent m h) ∧
    (net m h).Public = (fan (m+1+m*h)).Public ∧
    ∀ b, Width (net m h).Public (Fin b) ↔ m+1+m*h ≤ b := by
  have eq : (net m h).Public = (fan (m+1+m*h)).Public :=
    funext fun _ => propext ⟨toFan,fromFan⟩
  exact ⟨unique,by simp [silent],cover,eq,fun b => by rw [eq];exact fanWidth⟩

end Koto.Pennon.Tree
