import MastOrder

/-! A finite obstruction theorem over arbitrary input and environment
types. With d possible replies, at most d private inputs suffice to
refute a proposed report class, independently of its population. -/
namespace Koto.MastCover
open MastCut
variable {X E Y O U : Type}

def column (g : X → E → Y) (xs : List X) (e : E) := xs.map fun x => g x e

def Apart (g : X → E → Y) (xs : List X) (es : List E) :=
  es.Pairwise fun i j => column g xs i ≠ column g xs j

theorem unique {A B : Type} {f : A → B} {l : List A} {a b : A}
    (p : l.Pairwise fun i j => f i ≠ f j) (u : a ∈ l) (v : b ∈ l) (e : f a = f b) : a = b := by
  induction l with
  | nil => simp at u
  | cons i l ih =>
    obtain ⟨h,t⟩ := List.pairwise_cons.mp p
    rcases List.mem_cons.mp u with rfl|m <;> rcases List.mem_cons.mp v with rfl|n
    · rfl
    · exact False.elim (h _ n e)
    · exact False.elim (h _ m e.symm)
    exact ih t m n

theorem grow (g : X → E → Y) (n : Nat)
    (more : ∀ ts : List E, ts.length ≤ n → ∃ e, ∀ t ∈ ts, ∃ x, g x e ≠ g x t) :
    ∃ xs es, xs.length ≤ n ∧ es.length = n+1 ∧ Apart g xs es := by
  induction n with
  | zero =>
    obtain ⟨e,_⟩ := more [] (by simp)
    exact ⟨[],[e],Nat.le_refl _,rfl,by simp [Apart]⟩
  | succ n ih =>
    obtain ⟨xs,es,size,len,apart⟩ := ih (fun ts h => more ts (Nat.le_succ_of_le h))
    obtain ⟨e,fresh⟩ := more es (Nat.le_of_eq len)
    by_cases hit : ∃ t ∈ es, column g xs e = column g xs t
    · obtain ⟨t,m,eq⟩ := hit
      obtain ⟨x,diff⟩ := fresh t m
      refine ⟨x::xs,e::es,by simp; omega,by simp [len],List.pairwise_cons.mpr ⟨?_,?_⟩⟩
      · intro j mj clash
        have same := List.cons.inj clash
        have jt := unique apart mj m (same.2.symm.trans eq)
        exact diff (jt ▸ same.1)
      exact List.Pairwise.imp (fun d eq => d (List.cons.inj eq).2) apart
    exact ⟨xs,e::es,Nat.le_succ_of_le size,by simp [len],
      List.pairwise_cons.mpr ⟨fun t m eq => hit ⟨t,m,eq⟩,apart⟩⟩


variable (f : Task X E Y O) (u : X → U) (d : Nat)

def Shortage (a : U) :=
  ∃ xs es, xs.length ≤ d ∧ es.length = d+1 ∧
    (∀ x ∈ xs, u x = a) ∧ Apart f.here xs es

theorem excludes (a : U) (h : Shortage f u d a) : ¬ Capacity f u (Fin d) := by
  rintro c
  obtain ⟨xs,es,_,len,same,p⟩ := h
  obtain ⟨encode,ok⟩ := c a
  let name := fun t => encode ⟨residual f u a t,t,rfl⟩
  have nd : (es.map name).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ p
    intro i j ne eq
    apply ne
    apply List.map_inj_left.mpr
    intro x m
    exact congrFun (congrArg Subtype.val (ok eq)) ⟨x,same x m⟩
  have le := nd.length_le_of_subset (l₂:=List.finRange d) (fun _ _ => List.mem_finRange _)
  simp [len] at le
  omega

theorem index {A : Type} (l : List A) (n : Nat) (le : l.length ≤ n) :
    ∃ code : {x // x ∈ l} → Fin n, Function.Injective code := by
  classical
  have bound (x : {x // x ∈ l}) := List.idxOf_lt_length_iff.mpr x.property
  refine ⟨fun x => ⟨_,Nat.lt_of_lt_of_le (bound x) le⟩,?_⟩
  intro x y eq
  have i : l.idxOf x.val = l.idxOf y.val := congrArg Fin.val eq
  apply Subtype.ext
  calc
    x.val = l[l.idxOf x.val]'(bound x) := (List.getElem_idxOf (bound x)).symm
    _ = l[l.idxOf y.val]'(bound y) := by congr 1
    _ = y.val := List.getElem_idxOf (bound y)

theorem bounded : Capacity f u (Fin d) ↔ ∀ a, ¬ Shortage f u d a := by
  constructor
  · exact fun h a m => excludes f u d a m h
  intro no a
  classical
  by_cases finite : ∃ ts : List E, ts.length ≤ d ∧
      ∀ e, ∃ t ∈ ts, residual f u a e = residual f u a t
  · obtain ⟨ts,len,cover⟩ := finite
    let l := ts.map (residual f u a)
    have mem (v : Image f u a) : v.val ∈ l := by
      obtain ⟨e,h⟩ := v.property
      obtain ⟨t,m,eq⟩ := cover e
      exact List.mem_map.mpr ⟨t,m,eq.symm.trans h⟩
    obtain ⟨code,inj⟩ := index l d (by simpa [l] using len)
    exact ⟨fun v => code ⟨v.val,mem v⟩,fun _ _ h => Subtype.ext (congrArg (fun i : {v // v ∈ l} => i.val) (inj h))⟩
  have fresh (ts : List E) (len : ts.length ≤ d) :
      ∃ e, ∀ t ∈ ts, ∃ x : {x // u x = a}, f.here x.val e ≠ f.here x.val t := by
    apply Classical.byContradiction
    intro bad
    apply finite
    refine ⟨ts,len,fun e => Classical.byContradiction fun miss => bad ⟨e,?_⟩⟩
    intro t m
    exact Classical.byContradiction fun h => miss ⟨t,m,funext fun x =>
      Classical.byContradiction fun diff => h ⟨x,diff⟩⟩
  obtain ⟨xs,es,size,len,p⟩ := grow (fun x : {x // u x = a} => f.here x.val) d fresh
  apply False.elim (no a ?_)
  refine ⟨xs.map Subtype.val,es,by simpa using size,len,?_,?_⟩
  · exact List.forall_mem_map.mpr fun x _ => x.property
  simpa [Apart,column,List.map_map,Function.comp_def] using p

end Koto.MastCover
