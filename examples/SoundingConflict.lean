import SoundingGame

namespace Koto.Sounding
variable {X Q R : Type} {g : Game X Q R} {n : Nat} {B : X → Prop}

/-- One starting state per possible interrogation word and desired
answer. The words in this certificate share their reply prefixes. -/
def Index (Q : Type) : Nat → Type
  | 0 => Bool
  | n+1 => Q × Index Q n

def Conflict (g : Game X Q R) : (n : Nat) → (Index Q n → X) → Prop
  | 0, w => ∀ b : Bool, g.due (w b) = b
  | n+1, w => ∀ q, ∃ r, ∃ v : Index Q n → X,
      Conflict g n v ∧ ∀ i, g.step (w (q,i)) q r (v i)

theorem extract (bad : ¬ Win g n B) :
    ∃ w, Conflict g n w ∧ ∀ i, B (w i) := by
  induction n generalizing B with
  | zero =>
    have h := split.mp (mt zero.mpr bad)
    exact ⟨fun b : Bool => Classical.choose (h b),
      fun b => (Classical.choose_spec (h b)).2,
      fun i => (Classical.choose_spec (h i)).1⟩
  | succ n ih =>
    have each (q : Q) : ∃ f : Index Q n → X, (∀ i, B (f i)) ∧ ∃ r, ∃ v,
        Conflict g n v ∧ ∀ i, g.step (f i) q r (v i) := by
      have neg : ¬ ∀ r, Win g n (after g B q r) :=
        fun h => bad (round.mpr (.inr ⟨q,h⟩))
      obtain ⟨r,h⟩ := Classical.not_forall.mp neg
      obtain ⟨v,c,l⟩ := ih h
      exact ⟨fun i => Classical.choose (l i),fun i => (Classical.choose_spec (l i)).1,
        r,v,c,fun i => (Classical.choose_spec (l i)).2⟩
    exact ⟨fun i : Q × Index Q n => Classical.choose (each i.1) i.2,
      fun q => (Classical.choose_spec (each q)).2,
      fun i => (Classical.choose_spec (each i.1)).1 i.2⟩

theorem Conflict.both [Nonempty Q] {w : Index Q n → X}
    (c : Conflict g n w) (b : Bool) : ∃ i, g.due (w i) = b := by
  induction n with
  | zero => exact ⟨b,c b⟩
  | succ n ih =>
    let q := Classical.ofNonempty (α := Q)
    obtain ⟨r,v,a,e⟩ := c q
    obtain ⟨i,h⟩ := ih a
    exact ⟨(q,i),(g.keep (e i)).symm.trans h⟩

theorem Conflict.refute [Nonempty Q] {w : Index Q n → X}
    (c : Conflict g n w) (m : ∀ i, B (w i)) : ¬ Win g n B := by
  have mixed : ¬ Uniform g B := by
    apply split.mpr
    intro b
    obtain ⟨i,e⟩ := c.both b
    exact ⟨w i,m i,e⟩
  induction n generalizing B with
  | zero => exact mt zero.mp mixed
  | succ n ih =>
    intro u
    obtain ⟨q,k⟩ := (round.mp u).resolve_left mixed
    obtain ⟨r,v,d,e⟩ := c q
    have l : ∀ i, after g B q r (v i) := fun i => ⟨w (q,i),m _,e i⟩
    have h : ¬ Uniform g (after g B q r) := by
      apply split.mpr
      intro b
      obtain ⟨i,p⟩ := d.both b
      exact ⟨v i,l i,p⟩
    exact ih d l h (k r)

theorem obstruction [Nonempty Q] :
    ¬ Win g n B ↔ ∃ w, Conflict g n w ∧ ∀ i, B (w i) :=
  ⟨extract,fun ⟨_,c,h⟩ => c.refute h⟩

/-- The exact list bound also applies to infinite state and reply
types. A cover with duplicates gives a possibly looser bound. -/
def positions (qs : List Q) : (n : Nat) → List (Index Q n)
  | 0 => [false,true]
  | n+1 => qs.flatMap fun q => (positions qs n).map (fun i => (q,i))

theorem positionsFull {qs : List Q} (k : ∀ q, q ∈ qs) (i : Index Q n) :
    i ∈ positions qs n := by
  induction n with
  | zero => change Bool at i; change i ∈ ([false,true] : List Bool); cases i <;> simp
  | succ n ih =>
    obtain ⟨q,t⟩ := i
    exact List.mem_flatMap.mpr ⟨q,k q,List.mem_map.mpr ⟨t,ih _,rfl⟩⟩

theorem positionsSize (qs : List Q) (n : Nat) :
    (positions qs n).length = 2 * qs.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have l (xs : List Q) :
        (xs.flatMap fun q => (positions qs n).map (fun i => (q,i))).length =
          (positions qs n).length * xs.length := by
      induction xs with
      | nil => simp
      | cons q xs h => simp only [List.flatMap_cons,List.length_append,List.length_map,h,
          List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm]
    exact (l qs).trans (by rw [ih,Nat.pow_succ,Nat.mul_assoc])

theorem small [Nonempty Q] {qs : List Q} (k : ∀ q, q ∈ qs) (bad : ¬ Win g n B) :
    ∃ xs : List X, xs.length ≤ 2 * qs.length ^ n ∧
      (∀ x, x ∈ xs → B x) ∧ ¬ Win g n (fun x => x ∈ xs) := by
  obtain ⟨w,c,l⟩ := extract bad
  refine ⟨(positions qs n).map w,by simp [positionsSize],?_,c.refute ?_⟩
  · intro x p
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp p
    exact l i
  exact fun i => List.mem_map.mpr ⟨i,positionsFull k _,rfl⟩

end Koto.Sounding
