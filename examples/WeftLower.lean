import WeftCircuit

namespace Koto.Weft
open Telltale

variable {s m n : Nat} (c : Circuit s m n) (a : Mask m)

def faithful (r : Signals m n) (k : Nat) :=
  ∀ e, a e = true → c.stamp e < k → ∀ x y, r e x = r e y ↔
    best (plant c) (slots c a) e (c.stamp e) x = best (plant c) (slots c a) e (c.stamp e) y

theorem memory {r : Signals m n} {k : Nat} (h : faithful c a r k)
    (i : Fin s) (t : Nat) (l : t ≤ k) :
    kernel (key c a r i t) = blind (plant c) (slots c a) i t := by
  funext x y
  apply propext
  rw [← same_best]
  change key c a r i t x = key c a r i t y ↔ _
  rw [keyEq]
  constructor
  · rintro ⟨g,b⟩
    refine ⟨g,?_⟩
    rintro e _ ⟨j,rfl⟩ z u
    have v := (member c a (e:=e) (i:=i) (t:=t)).mpr ⟨j,z,u⟩
    exact (h e j (Nat.lt_of_lt_of_le (earlier c a v) l) x y).mp (b e v)
  rintro ⟨g,b⟩
  refine ⟨g,?_⟩
  intro e v
  obtain ⟨j,z,u⟩ := (member c a).mp v
  exact (h e j (Nat.lt_of_lt_of_le (earlier c a v) l) x y).mpr (b e _ ⟨j,rfl⟩ z u)

theorem faithful_wires (k : Nat) : faithful c a (wires c a k) k := by
  induction k with
  | zero => exact fun _ _ l => False.elim (Nat.not_lt_zero _ l)
  | succ k ih =>
    intro e on l x y
    by_cases b : c.stamp e = k
    · have eq : wires c a (k+1) e = (transmit c a (wires c a k) e).get := by
        simp only [wires,layer,fetched,b,on,decide_true, Bool.and_self,ite_true]
        rfl
      rw [eq,transmitted,memory c a ih _ _ (Nat.le_of_eq b)]
      exact row.symm
    have eq : wires c a (k+1) e = wires c a k e := by
      simp [wires,layer,fetched,b]
    rw [eq]
    exact ih e on (by omega) x y

def limit := ((List.finRange m).map c.stamp ++ (List.finRange s).map c.due).foldl max 0 + 1

theorem upper (l : List Nat) (u v : Nat) (h : u ∈ l) : u ≤ l.foldl max v := by
  have grow (l : List Nat) (v : Nat) : v ≤ l.foldl max v := by
    induction l generalizing v with
    | nil => exact Nat.le_refl _
    | cons a l ih => exact Nat.le_trans (Nat.le_max_left v a) (ih _)
  induction l generalizing v with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl|k
    · exact Nat.le_trans (Nat.le_max_right _ _) (grow l _)
    exact ih _ k

theorem before (e : Fin m) : c.stamp e < limit c :=
  Nat.lt_succ_of_le (upper _ _ _ (List.mem_append.mpr (.inl (List.mem_map.mpr
    ⟨e,List.mem_finRange e,rfl⟩))))

theorem byDue (i : Fin s) : c.due i ≤ limit c :=
  Nat.le_succ_of_le (upper _ _ _ (List.mem_append.mpr (.inr (List.mem_map.mpr
    ⟨i,List.mem_finRange i,rfl⟩))))

def labels := wires c a (limit c)

theorem localSend (e : Fin m) (b : a e = true) (x y : Fin n)
    (z : key c a (labels c a) (c.src e) (c.stamp e) x =
         key c a (labels c a) (c.src e) (c.stamp e) y ∨ c.permit e x = c.permit e y) :
    labels c a e x = labels c a e y := by
  apply (faithful_wires c a _ e b (before c e) x y).mpr
  apply row.mpr
  rcases z with g|g
  · apply Joined.localEq
    rw [← memory c a (faithful_wires c a (limit c)) _ _ (Nat.le_of_lt (before c e))]
    exact g
  exact .hidden g

end Koto.Weft
