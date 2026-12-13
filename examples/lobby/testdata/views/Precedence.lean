import Order

/-! Derive the receive order from two fixed chains. A cross-chain
precedence gives a lower or upper bound on the number of required
slots after a particular optional vote. All bounds are inclusive. -/
namespace Koto.Participation.Order

variable {A : Type}

structure Window (A : Type) where
  voter : A
  least : Nat
  most : Nat

def required (a : A) : Slot A := (a,.required 0 false)

/-- Stable interleaving. Required positions outside the current
window stay in their original relative order. -/
inductive Legal : List A → List (Window A) → List (Slot A) → Prop
  | finish (hs) : Legal hs [] (hs.map required)
  | place {pre post : List A} {w : Window A} {ws p} (bounds : w.least ≤ post.length ∧ post.length ≤ w.most)
      (tail : Legal post ws p) :
      Legal (pre ++ post) (w :: ws) (pre.map required ++ (w.voter,.optional) :: p)

variable {hs : List A} {ws : List (Window A)} {p : List (Slot A)}

theorem Legal.slots (ok : Legal hs ws p) :
    p.Perm (ws.map (fun w => (w.voter,.optional)) ++ hs.map required) := by
  induction ok with
  | finish => exact .refl _
  | @place pre post w ws p bounds tail ih =>
    simp only [List.map_cons,List.map_append,List.cons_append]
    apply List.perm_middle.trans
    apply List.Perm.cons
    apply (ih.append_left (pre.map required)).trans
    simpa [List.append_assoc] using
      (List.perm_append_comm (l₁ := pre.map required)
        (l₂ := ws.map (fun w => (w.voter,Kind.optional)))).append_right (post.map required)

theorem Legal.names (ok : Legal hs ws p) :
    (p.map Prod.fst).Perm (ws.map Window.voter ++ hs) := by
  simpa [Function.comp_def,required] using ok.slots.map Prod.fst

private theorem required_prefix (pre : List A) (t : List (Slot A)) :
    guests (pre.map required ++ t) = guests t ∧
    (Aligned (pre.map required ++ t) ↔ Aligned t) := by
  induction pre with
  | nil => simp
  | cons a pre ih => simp [Aligned,guests,required,removable,ih.1,ih.2]

private theorem Legal.count (ok : Legal hs ws p) : guests p = ws.length := by
  induction ok with
  | finish xs => simpa [guests] using (required_prefix xs []).1
  | place _ _ ih => rw [(required_prefix ..).1,guests,ih,List.length_cons]

/-- A cut leaves r required and k optional successors. -/
private def Admits (w : Window A) (n k r : Nat) :=
  w.least ≤ r ∧ r ≤ w.most ∧ r ≤ n ∧ 3 ≤ r+k ∧ (r+k)%2 = 1

private def Room : Nat → List (Window A) → Prop
  | _, [] => True
  | n, w :: ws => ∃ r, Admits w n ws.length r ∧ Room r ws

private theorem Room.grow {n l} (room : Room l ws) (le : l ≤ n) : Room n ws := by
  cases ws with
  | nil => trivial
  | cons w ws =>
    rw [Room] at room ⊢
    obtain ⟨r,⟨lo,hi,avail,size,odd⟩,rest⟩ := room
    exact ⟨r,⟨lo,hi,Nat.le_trans avail le,size,odd⟩,rest⟩

private theorem Legal.room (ok : Legal hs ws p) (aligned : Aligned p) :
    Room hs.length ws := by
  induction ok with
  | finish => trivial
  | @place pre post w ws p bounds tail ih =>
    rw [(required_prefix ..).2,Aligned] at aligned
    have size : p.length = post.length + ws.length := by
      have := tail.names.length_eq
      simp only [List.length_map,List.length_append] at this
      omega
    have valid := aligned.1 rfl
    rw [size] at valid
    exact ⟨post.length,⟨bounds.1,bounds.2,by simp,valid⟩,ih aligned.2⟩

/-- At most one parity correction, even for a long window. -/
def leave (w : Window A) (n k : Nat) :=
  let cap := min n w.most
  if (cap+k)%2 = 1 then cap else cap-1

private theorem greatest {w : Window A} {n k r} (h : Admits w n k r) :
    Admits w n k (leave w n k) ∧ r ≤ leave w n k := by
  unfold Admits at *
  simp only [leave]
  split <;> omega

structure Obstruction (A : Type) where
  window : Window A
  available : Nat
  later : Nat

/-- Select the earliest permitted optional position. This leaves the
largest possible suffix for every later window. -/
def arrange (hs : List A) : List (Window A) → Except (Obstruction A) (List (Slot A))
  | [] => .ok (hs.map required)
  | w :: ws =>
    let n := hs.length
    let k := ws.length
    let r := leave w n k
    if w.least ≤ r ∧ 3 ≤ r+k ∧ (r+k)%2 = 1 then
      match arrange (hs.drop (n-r)) ws with
      | .ok p => .ok ((hs.take (n-r)).map required ++ (w.voter,.optional) :: p)
      | .error fail => .error fail
    else .error ⟨w,n,k⟩

private def Checked (hs : List A) (ws : List (Window A)) :
    Except (Obstruction A) (List (Slot A)) → Prop
  | .ok p => Legal hs ws p ∧ Aligned p
  | .error fail => ¬ Room hs.length ws ∧
    ∀ r, ¬ Admits fail.window fail.available fail.later r

private theorem checked (hs : List A) (ws : List (Window A)) :
    Checked hs ws (arrange hs ws) := by
  induction ws generalizing hs with
  | nil => exact ⟨.finish hs, by simpa using (required_prefix hs []).2.mpr trivial⟩
  | cons w ws ih =>
    rw [arrange]
    let r := leave w hs.length ws.length
    have cap : r ≤ w.most ∧ r ≤ hs.length := by
      simp only [r,leave]
      split <;> omega
    let post := hs.drop (hs.length-r)
    have size : post.length = r := by unfold post; rw [List.length_drop]; omega
    have enough (ok : Room hs.length (w :: ws)) : Admits w hs.length ws.length r ∧
        Room post.length ws := by
      obtain ⟨l,admit,tail⟩ := ok
      rw [size]
      exact ⟨(greatest admit).1,tail.grow (greatest admit).2⟩
    split
    next valid =>
      specialize ih post
      cases eq : arrange post ws with
      | error fail =>
        rw [eq,Checked] at ih
        rw [Checked]
        exact ⟨fun h => ih.1 (enough h).2,ih.2⟩
      | ok p =>
        rw [eq,Checked] at ih
        rw [Checked]
        refine ⟨?_,(required_prefix ..).2.mpr ⟨fun _ => ?_,ih.2⟩⟩
        · have legal := Legal.place (pre := hs.take (hs.length-r)) (w := w)
            ⟨by rw [size]; exact valid.1,by rw [size]; exact cap.1⟩ ih.1
          unfold post at legal
          rw [List.take_append_drop] at legal
          exact legal
        · have len := ih.1.names.length_eq
          simp only [List.length_map,List.length_append,size] at len
          rw [len,Nat.add_comm]
          exact valid.2
    next invalid =>
      refine ⟨fun h => ?_,fun l admit => ?_⟩
      · obtain ⟨lo,_,_,rest⟩ := (enough h).1
        exact invalid ⟨lo,rest⟩
      · obtain ⟨lo,_,_,rest⟩ := (greatest admit).1
        exact invalid ⟨lo,rest⟩

/-- The blocked window has no admissible position even after maximizing
the room left by all its predecessors. No other interleaving can fit. -/
theorem impossible {fail} (two : 2 ≤ ws.length) (err : arrange hs ws = .error fail) :
    (∀ r, ¬ (fail.window.least ≤ r ∧ r ≤ fail.window.most ∧ r ≤ fail.available ∧
      3 ≤ r+fail.later ∧ (r+fail.later)%2 = 1)) ∧
    ∀ t, Legal hs ws t → ¬ Fits t := by
  have proof := checked hs ws
  rw [err,Checked] at proof
  refine ⟨proof.2,fun _ ok fit => proof.1 (ok.room (necessary ?_ fit))⟩
  rw [ok.count]
  exact two

theorem compiled [DecidableEq A] (names : (ws.map Window.voter ++ hs).Nodup)
    (nonempty : ws ≠ []) (ok : arrange hs ws = .ok p) :
    Legal hs ws p ∧ Exact ((machine p.length).on (disclose (distance p))) p := by
  have proof := checked hs ws
  rw [ok,Checked] at proof
  refine ⟨proof.1, realizes ?_ (ranked (proof.1.names.nodup_iff.mpr names)) proof.2⟩
  have count := proof.1.count
  rintro rfl
  simp [guests] at count
  exact nonempty (List.length_eq_zero_iff.mp count.symm)

#koto_audit impossible
#koto_audit compiled

/-- Parity forces one more required successor at each earlier window.
In particular, the block bound alone misses two required voters. -/
private theorem Room.spare {n} (ok : Room n ws) (live : ws ≠ []) :
    ws.length + 2 ≤ n := by
  induction ws generalizing n with
  | nil => contradiction
  | cons w ws ih =>
    obtain ⟨r,⟨_,_,limit,size,odd⟩,rest⟩ := ok
    rw [List.length_cons]
    by_cases last : ws = []
    · subst ws
      simp only [List.length_nil] at *
      omega
    have := ih rest last
    omega

def free (h : Nat) (xs : List A) := xs.map fun a => Window.mk a 0 h

private theorem enough {n h : Nat} (xs : List A) (limit : n ≤ h) (size : xs.length + 2 ≤ n) :
    Room n (free h xs) := by
  induction xs generalizing n with
  | nil => trivial
  | cons a xs ih =>
    rw [List.length_cons] at size
    refine ⟨xs.length+3,?_,ih (n := xs.length+3) (by omega) (by omega)⟩
    simp only [Admits,List.length_map]
    omega

/-- With no cross-chain constraints, g optional voters need exactly
g+2 required voters to attain both minima at once, for g ≥ 2. -/
theorem free_iff [DecidableEq A] {xs : List A} (names : (xs ++ hs).Nodup)
    (two : 2 ≤ xs.length) :
    (∃ p, Legal hs (free hs.length xs) p ∧ Fits p) ↔ xs.length + 2 ≤ hs.length := by
  have many : 2 ≤ (free hs.length xs).length := by simpa [free] using two
  have live : free hs.length xs ≠ [] := by intro h; simp [h] at many
  constructor
  · rintro ⟨p,legal,fit⟩
    have ok := legal.room (necessary (by rw [legal.count]; exact many) fit)
    simpa [free] using ok.spare live
  · intro size
    cases h : arrange hs (free hs.length xs) with
    | ok p =>
      obtain ⟨legal,exactly⟩ := compiled (by simpa [free,Function.comp_def] using names) live h
      exact ⟨p,legal,_,_,exactly⟩
    | error fail =>
      have proof := checked hs (free hs.length xs)
      rw [h,Checked] at proof
      exact False.elim (proof.1 (enough xs (Nat.le_refl _) size))

#koto_audit free_iff

end Koto.Participation.Order
