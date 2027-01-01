import HelmTrace

/-! A finite list requests one more marked result per entry. The
requester need not describe a protocol, the other sites, the bytes
or the number of internal steps to get there. -/
namespace Koto.HelmSolve
open HelmHead HelmTrace

variable {I O S : Type} [DecidableEq I] (f : Code I O S) (mark : O → Bool)

def solve : Nat → S → List I → Option (List (I × O) × S)
  | _,s,[] => some ([],s)
  | 0,_,_::_ => none
  | n+1,s,i::g => do
    let (j,a,t) ← pull f s (n+1) i
    let (ys,u) ← solve n t (pay mark (i::g) (j,a))
    return ((j,a)::ys,u)

variable {f mark} {n : Nat} {s t u : S} {g : List I} {xs ys : List (I × O)}

def Covers (f : Code I O S) (mark : O → Bool) (s : S) (g : List I)
    (xs : List (I × O)) (t : S) := Run f s xs t ∧ due mark g xs = []

theorem empty (h : Covers f mark s g [] t) : g = [] := h.2

theorem complete (law : Laws f) (e : Covers f mark s g xs t) (l : xs.length ≤ n) :
    ∃ ys u, solve f mark n s g = some (ys,u) := by
  induction n generalizing g s xs with
  | zero =>
    have h : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    rw [empty e]
    exact ⟨[],s,rfl⟩
  | succ n ih =>
    cases g with
    | nil => exact ⟨[],s,rfl⟩
    | cons i g =>
      have m := must e.2 (List.mem_cons_self (a:=i))
      obtain ⟨j,a,u,h⟩ := enough law e.1 m l
      obtain ⟨step,needed⟩ := found law h
      obtain ⟨ys,r,q⟩ := front law step e.1 (needed _ _ e.1 m)
      have sub : Covers f mark u (pay mark (i::g) (j,a)) ys t :=
        ⟨r,(paid q).symm.trans e.2⟩
      have len := (perm q).length_eq
      simp only [List.length_cons] at len
      obtain ⟨zs,v,p⟩ := ih sub (by omega)
      exact ⟨(j,a)::zs,v,by simp [solve,h,p]⟩

theorem least (law : Laws f) (h : solve f mark n s g = some (xs,t)) :
    Covers f mark s g xs t ∧ xs.length ≤ n ∧
    ∀ ys u, Covers f mark s g ys u → ∃ zs, Run f t zs u ∧ Shuffle ys (xs ++ zs) := by
  induction n generalizing s g xs with
  | zero =>
    cases g with
    | nil =>
      cases h
      exact ⟨⟨.nil _,rfl⟩,Nat.le_refl 0,fun l _ e => ⟨l,e.1,.refl _⟩⟩
    | cons => contradiction
  | succ n ih =>
    cases g with
    | nil =>
      cases h
      exact ⟨⟨.nil _,rfl⟩,Nat.zero_le _,fun l _ e => ⟨l,e.1,.refl _⟩⟩
    | cons i g =>
      cases hp : pull f s (n+1) i with
      | none => simp [solve,hp] at h
      | some out =>
        obtain ⟨j,a,v⟩ := out
        obtain ⟨step,needed⟩ := found law hp
        cases hs : solve f mark n v (pay mark (i::g) (j,a)) with
        | none => simp [solve,hp,hs] at h
        | some p =>
          obtain ⟨ws,z⟩ := p
          simp [solve,hp,hs] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨c,l,m⟩ := ih hs
          refine ⟨⟨.cons step c.1,c.2⟩,Nat.succ_le_succ l,?_⟩
          intro ys u e
          have first := needed _ _ e.1 (must e.2 (List.mem_cons_self (a:=i)))
          obtain ⟨rs,r,q⟩ := front law step e.1 first
          obtain ⟨zs,w,k⟩ := m rs u ⟨r,(paid q).symm.trans e.2⟩
          exact ⟨zs,w,.trans q (.cons _ k)⟩

theorem exact (law : Laws f) :
    (∃ xs t, solve f mark n s g = some (xs,t)) ↔
    ∃ ys u, Covers f mark s g ys u ∧ ys.length ≤ n := by
  constructor
  · rintro ⟨xs,t,h⟩
    exact ⟨xs,t,(least law h).1,(least law h).2.1⟩
  rintro ⟨ys,u,e,l⟩
  exact complete law e l

theorem factor (law : Laws f) (h : solve f mark n s g = some (xs,t))
    (e : Covers f mark s g ys u) :
    ∃ zs, Run f t zs u ∧ ys.length = xs.length + zs.length ∧
      ∀ i, view i ys = view i xs ++ view i zs := by
  obtain ⟨zs,r,q⟩ := (least law h).2.2 _ _ e
  refine ⟨zs,r,by simpa using (perm q).length_eq,fun i => (same q i).trans ?_⟩
  simp [view]

end Koto.HelmSolve
