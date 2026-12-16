import Proof.PortUpdates

/-! The owner can choose a message from the live cells at this cut.
    Reading dead cells or keeping a separate receive log is unnecessary. -/
namespace Koto.Port.Cut.Handoff.Update

open Target

private def Same (xs : List Op) (u v : List Nat) :=
  ∀ a ∈ xs, ∀ w ∈ fields a, ∀ future, w.eval (u ++ future) = w.eval (v ++ future)

private theorem head {a xs u v} (h : Same (a :: xs) u v) :
    (fields a).map (Word.eval u) = (fields a).map (Word.eval v) := by
  apply List.map_inj_left.mpr
  intro w mem
  simpa using h a (by simp) w mem []

private theorem next {l c v d ys} (ok : poll l c true v = some d)
    (same : Same c.rest c.data ys) :
    ∃ zs, poll l {c with data := ys} true v = some {d with data := zs} ∧
      Same d.rest d.data zs ∧ d.worker = c.worker := by
  cases top : c.rest with
  | nil => simp [poll,top] at ok
  | cons op xs =>
    rw [top] at same
    have tail : Same xs c.data ys := fun a h => same a (List.mem_cons_of_mem _ h)
    cases op with
    | recv schema n r =>
      cases v with
      | none => simp [poll,top] at ok
      | some rank =>
        have more : Same xs (c.data ++ [rank]) (ys ++ [rank]) := by
          intro a ma w mw future
          rw [List.append_assoc,List.append_assoc]
          exact tail a ma w mw _
        refine ⟨ys ++ [rank],?_⟩
        simp [poll,top,guard,calls,failure] at ok ⊢
        grind
    | send schema n r w =>
      have value : w.eval c.data = w.eval ys := by
        simpa [fields,Word.eval] using head same
      refine ⟨ys,?_⟩
      simp [poll,top,guard,calls,failure,value] at ok ⊢
      grind
    | _ =>
      refine ⟨ys,?_⟩
      cases v <;>
        simp [poll,top,calls,relinquish,bind,Option.bind_eq_some_iff] at ok ⊢ <;> grind

private theorem follows {l c d vs ys} (ok : play l c vs = some d)
    (same : Same c.rest c.data ys) :
    answer l {c with data := ys} vs = some (offer (erase d)) := by
  induction vs generalizing c ys with
  | nil =>
    cases ok
    unfold answer play
    simp only [List.map_nil,run,Option.map_some,offer,erase]
    cases top : d.rest with
    | nil => rfl
    | cons a xs =>
      rw [top] at same
      exact congrArg some (head same).symm
  | cons v vs ih =>
    simp only [play,List.map_cons,run,Option.bind_eq_some_iff,advance,ite_true] at ok
    obtain ⟨e,step,rest⟩ := ok
    obtain ⟨zs,other,agree,worker⟩ := next step same
    simp only [answer,play,List.map_cons,run,advance,ite_true,other]
    rw [← worker] at rest ⊢
    exact ih rest agree

/-- The address fixes the receive count. Dead cells may still contain
    old bits. Only the selected cells contribute to the key. -/
def key (plan : Layout) (m : Layout.Machine) :=
  ((demand m.n m.rest).filter (· < m.n)).map fun i => m.bank[plan.addr i]?

variable {X : Type} (s : CutData X) (plan : Layout) (machines : X → Layout.Machine)
  (correct : ∀ x, plan.Represents (erase (localAt s x)) (machines x))
  (count : ∀ x y, (machines x).n = (machines y).n)

private theorem operand {a : Op} {w : Word} {i : Nat}
    (field : w ∈ fields a) (mem : i ∈ w.inputs) : i ∈ a.inputs := by
  cases a <;> simp [fields] at field <;> rcases field with rfl | rfl | rfl | rfl <;>
    simp [Op.inputs,Word.inputs] at * <;> assumption

include correct count in
private theorem same_inputs {x y} (eq : key plan (machines x) = key plan (machines y)) :
    Same s.base.rest (s.history x) (s.history y) := by
  have rx := correct x
  have ry := correct y
  have pos (z) : (machines z).rest = s.base.rest := (correct z).rest
  have len (z) : (machines z).n = (s.history z).length := (correct z).count
  have size : (s.history x).length = (s.history y).length := by
    rw [← len,← len,count x y]
  rw [key,key,pos,pos,count x y,List.map_inj_left] at eq
  intro a mem w field future
  have identity (t : Word) : t.rename id = t := by
    induction t <;> simp_all only [Word.rename,id_eq]
  have agree (i) (read : i ∈ w.inputs) :
      (s.history x ++ future)[id i]? = (s.history y ++ future)[i]? := by
    by_cases earlier : i < (s.history y).length
    · have used : i ∈ s.base.rest.flatMap Op.inputs :=
        List.mem_flatMap.mpr ⟨a,mem,operand field read⟩
      have live : i < (machines y).n := (len y).symm ▸ earlier
      have h := eq i (List.mem_filter.mpr ⟨(demand_iff live).mpr used,decide_eq_true live⟩)
      rw [rx.agree i (by rw [count x y]; exact live) (by rw [pos]; exact used),
        ry.agree i live (by rw [pos]; exact used)] at h
      rw [id_eq,List.getElem?_append_left (by omega : i < (s.history x).length),
        List.getElem?_append_left earlier]
      exact h
    · rw [id_eq,List.getElem?_append_right (by omega : (s.history x).length ≤ i),
        List.getElem?_append_right (by omega : (s.history y).length ≤ i),size]
  simpa only [identity] using Word.eval_rename agree

include correct count in
theorem retained (l b done) :
    Robust s (fun x => key plan (machines x)) l b done := by
  apply robust_of_sufficient
  intro x y eq vs
  have same := same_inputs s plan machines correct count eq
  let atCut := fun z => rebind (localAt s z) (afterCompletions b done)
  change answer l (atCut x) vs = answer l (atCut y) vs
  cases hx : play l (atCut x) vs with
  | some d =>
    unfold answer
    rw [hx]
    exact (follows hx (ys := s.history y) same).symm
  | none =>
    cases hy : play l (atCut y) vs with
    | none => simp [answer,hx,hy]
    | some d =>
      have back := follows hy (ys := s.history x) (fun a h w m f => (same a h w m f).symm)
      change answer l (atCut x) vs = _ at back
      simp [answer,hx] at back

variable {xs : List X} (all : ∀ x, x ∈ xs) (l : Lifetime.Loans) (b : Cursor)
  (upper batch : List Lifetime.Key)

/-- A finite table computed before deployment. Its runtime argument
    contains only the current live cells in the compiler's layout. -/
def encoder :=
  xs.map fun x => (key plan (machines x),(send s all l b upper batch x).val)

include correct count in
theorem encode_exact (x : X) :
    (encoder s plan machines all l b upper batch).lookup (key plan (machines x)) =
      some (send s all l b upper batch x).val := by
  have consistent (y) (eq : key plan (machines y) = key plan (machines x)) :
      send s all l b upper batch y = send s all l b upper batch x := by
    have same (done) := (least s all l b done _).mp
      (retained s plan machines correct count l b done) y x eq
    exact send_eq s all l b upper batch y x (same _) (same _)
  have lookup (ys : List X) (mem : x ∈ ys) :
      (ys.map fun y => (key plan (machines y),(send s all l b upper batch y).val)).lookup
        (key plan (machines x)) = some (send s all l b upper batch x).val := by
    induction ys with
    | nil => contradiction
    | cons y ys ih =>
      by_cases eq : key plan (machines y) = key plan (machines x)
      · simp [eq,consistent y eq]
      · have ne : x ≠ y := by rintro rfl; contradiction
        have test : (key plan (machines x) == key plan (machines y)) = false := by
          simp [Ne.symm eq]
        simp [List.lookup,test,ih ((List.mem_cons.mp mem).resolve_left ne)]
  exact lookup xs (all x)

end Koto.Port.Cut.Handoff.Update
