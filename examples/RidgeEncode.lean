import RidgeSearch

/-! A lazy agenda for quotas and the actual finite alphabet used at each cut. -/
namespace Koto.Ridge
open Grove Grove.System Braid
variable {X U I : Type} {s : System I}

def reps [DecidableEq U] (f : X → U) : List X → List X
  | [] => []
  | x :: xs =>
    let ys := reps f xs
    if f x ∈ ys.map f then ys else x::ys

theorem keys [DecidableEq U] (f : X → U) (xs : List X) :
    (reps f xs).map f = unique (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [reps,List.map_cons,unique,ih]
    split <;> simp only [List.map_cons,ih]

variable [DecidableEq s.Atom] (m : s.Menu) (l : Clause s)

theorem same (h : s.Closed (mem l)) (i : I) (x y : s.Val i) :
    message m l i x = message m l i y ↔ mem l i x y := by
  rw [message,message,List.map_inj_left]
  constructor
  · intro w
    exact of_decide_eq_true ((w y ((m.vals i).full y)).trans (decide_eq_true ((h.eqv i).refl y)))
  intro b j _
  have e := h.eqv i
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact ⟨e.trans (e.symm b),e.trans b⟩)

def classes (i : I) := reps (message m l i) (m.vals i).items

def number (i : I) (n : Nat) [NeZero n] (x : s.Val i) : Fin n :=
  let rows := (classes m l i).map (message m l i)
  ⟨rows.idxOf (message m l i x) % n,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

theorem measured (h : s.Closed (mem l)) (i : I) :
    (classes m l i).Pairwise (fun x y => ¬ mem l i x y) := by
  have nd : ((classes m l i).map (message m l i)).Nodup := by
    rw [classes,keys]
    exact uniqueOnce _
  exact (List.pairwise_map.mp nd).imp fun {x y} ne e => ne ((same m l h i x y).mpr e)

theorem packed (h : s.Closed (mem l)) (i : I) {n : Nat} [NeZero n]
    (b : (classes m l i).length ≤ n) (x y : s.Val i) :
    number m l i n x = number m l i n y ↔ mem l i x y := by
  let f := message m l i
  let rows := (classes m l i).map f
  have hit (z : s.Val i) : rows.idxOf (f z) < rows.length := by
    apply List.idxOf_lt_length_iff.mpr
    unfold rows classes f
    rw [keys]
    exact uniqueMem.mpr (List.mem_map.mpr ⟨z,(m.vals i).full _,rfl⟩)
  have lt (z) := Nat.lt_of_lt_of_le (hit z) (show rows.length ≤ n by simpa [rows] using b)
  rw [← same m l h i]
  constructor
  · intro eq
    have j : rows.idxOf (f x) % n = rows.idxOf (f y) % n := congrArg Fin.val eq
    rw [Nat.mod_eq_of_lt (lt x),Nat.mod_eq_of_lt (lt y)] at j
    exact (List.getElem_idxOf (hit x)).symm.trans
      (by simp only [j]; exact List.getElem_idxOf (hit y))
  intro e
  simp only [number,e]

variable (cuts : Cover I) (k : I → Nat)

/-- Find one overfull cut and try only collisions of distinct classes. -/
def excess (l : Clause s) :=
  cuts.items.find? (fun i => decide (k i < (classes m l i).length))

def menu (l : Clause s) : Option (Clause s) :=
  (excess m cuts k l).map fun i =>
    (collisions ((classes m l i).take (k i + 1))).map fun a => ⟨i,a⟩

theorem fits {l : Clause s} (e : excess m cuts k l = none) (i : I) :
    (classes m l i).length ≤ k i := by
  simpa using List.find?_eq_none.mp e i (cuts.full i)

def limits (pos : ∀ i, NeZero (k i)) : Agenda s (quota s k) where
  pick := menu m cuts k
  done l h e := by
    have n : excess m cuts k l = none := by simpa [menu] using e
    rintro _ ⟨i,xs,len,rfl⟩
    letI := pos i
    have a : Names (mem l i) (k i) := ⟨_,packed m l h i (fits m cuts k n i)⟩
    obtain ⟨v,b,w⟩ := pigeon.mp (bounded a) xs len
    exact ⟨⟨i,v⟩,List.mem_map.mpr ⟨v,b,rfl⟩,w⟩
  newChoice l c h e := by
    unfold menu at e
    cases b : excess m cuts k l with
    | none => simp [b] at e
    | some i =>
      rw [b,Option.map_some] at e
      obtain rfl := Option.some.inj e
      unfold excess at b
      have big : k i < (classes m l i).length := by simpa using List.find?_some b
      refine ⟨⟨i,_,?_,rfl⟩,?_⟩
      · rw [List.length_take,Nat.min_eq_left big]
      intro a v
      obtain ⟨t,w,rfl⟩ := List.mem_map.mp v
      exact (apart _).mpr ((measured m l h i).sublist (List.take_sublist _ _)) t w

/-- Every computed relation compiles to a word in the prescribed alphabet.
Even when later constraints are added, no upward functions need enumeration. -/
theorem realize (pos : ∀ i, NeZero (k i)) {u : Clause s}
    (v : u ∈ solve m (limits m cuts k pos)) (i : I) (x y : s.Val i) :
    @number _ _ _ m u i (k i) (pos i) x = @number _ _ _ m u i (k i) (pos i) y ↔ mem u i x y := by
  obtain ⟨ok,w⟩ := quotaLaw.mp ((basis m _).1 u v)
  letI := pos i
  exact packed m u ok.1 i (bounded (w i) _ (measured m u ok.1 i)) x y

end Koto.Ridge
