import BraidEpoch

/-! Flat tables. Each address is a mixed-radix index. A counted read is
one vector fetch. The generation path can search graphs, the data path
has no graph argument. -/
namespace Koto.Braid
variable {n m : Nat} {V Q : Type}

def index (i : Fin n) (j : Fin m) : Fin (n*m) :=
  ⟨j.val+m*i.val,by
    have h := Nat.mul_le_mul_left m i.isLt
    change m * (i.val+1) ≤ m*n at h
    rw [Nat.mul_succ,Nat.mul_comm m n] at h
    omega⟩

def unpack [NeZero m] (i : Fin (n*m)) : Fin n × Fin m :=
  ⟨⟨i.val/m,(Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m))).mpr i.isLt⟩,
    ⟨i.val%m,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩⟩

theorem unpackIndex [NeZero m] (i : Fin n) (j : Fin m) : unpack (index i j) = (i,j) := by
  apply Prod.ext
  · apply Fin.ext
    simp [unpack,index,Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (NeZero.ne m)),
      Nat.div_eq_of_lt j.isLt]
  · apply Fin.ext
    simp [unpack,index,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]

def flat [NeZero m] (f : Fin n → Fin m → V) :=
  Vector.ofFn (fun i : Fin (n*m) => f (unpack i).1 (unpack i).2)

def read (tab : Vector V n) (i : Fin n) := (tab.get i,1)

theorem one [NeZero m] (f : Fin n → Fin m → V) (i : Fin n) (j : Fin m) :
    read (flat f) (index i j) = (f i j,1) := by
  simp [read,flat,Vector.get,Vector.ofFn]
  change f (unpack (index i j)).1 (unpack (index i j)).2 = f i j
  rw [unpackIndex]

structure Tables (n m : Nat) (V : Type) where
  step : Vector (Bool × V × Fin n) (n*m)
  join : Vector (Fin n) (n*n*n)

variable [NeZero n] [NeZero m] [BEq V] [LawfulBEq V] [BEq Q] [LawfulBEq Q]
  {M : World (Fin n) (Fin m) V} {G : Menu Q (Fin m)} {e : Cover Q} {i j : Q}
  {s t x y : Fin n} {b : Fin m} {same : Fin n → Fin n → Bool}

def compile (M : World (Fin n) (Fin m) V) (G : Menu Q (Fin m)) (e : Cover Q)
    (same : Fin n → Fin n → Bool) (i : Q) : Tables n m V :=
  ⟨flat (fun s a => (allow M G (indices n) e same i s a,M.answer s a,M.next s a)),
   flat (fun xy z => merge M G (indices n) e same i (unpack xy).1 (unpack xy).2 z)⟩

def direct (M : World (Fin n) (Fin m) V) :=
  flat (fun s a => (M.answer s a,M.next s a))

theorem hot (ex : Exact M same) :
    let cell := read (compile M G e same i).step (index s b)
    cell.2 = 1 ∧ (cell.1.1 = true ↔ Permit M (words G i) s b) ∧
      (cell.1.2,cell.2) = read (direct M) (index s b) := by
  simp only [compile,one,direct]
  exact ⟨trivial,allowed ex,trivial⟩

omit [LawfulBEq V] [LawfulBEq Q] in
theorem joinRead :
    read (compile M G e same i).join (index (index s x) y) =
      (merge M G (indices n) e same i s x y,1) := by
  simp only [compile,one,unpackIndex]

omit [LawfulBEq V] in
theorem staged {D : Type} {p h : D} {u v : List (Fin m)} {l r : List V}
    (f : Fork M G i s j (.ready p x) (.ready h y) u v l r) (ex : Exact M same) :
    let cell := read (compile M G e same i).join (index (index s x) y)
    cell.2 = 1 ∧ Closes M s u v l r cell.1 := by
  rw [joinRead]
  exact ⟨rfl,fun _ _ _ z => f.close ex z⟩

end Koto.Braid
