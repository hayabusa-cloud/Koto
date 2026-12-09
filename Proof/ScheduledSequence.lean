import Proof.ScheduledHandlers

/-! Sequential composition of independently summarized callbacks. The
    last withdrawal gap of the first stage is also the first gap of the
    second stage. -/
namespace Koto.OpenHandler.Scheduled
open Discard
variable {Op : Type} {R : Op → Type}

variable [DecidableEq Op]

theorem follows_seq (a : Op) (left right : List (Sigma R)) {p : Frames Op R E X} {q : Frames Op R X Y}
    (hp : Follows a left p) (hq : Follows a right q) : Follows a (left++right) (seq p q) := by
  intro w h
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_words_seq p q w).mp h
  change visible a (u++v) = _
  rw [show visible a (u++v) = visible a u ++ visible a v by simp [visible],hp u hu,hq v hv,List.map_append]

private def appendSlot (n i j : Nat) := if i ≠ 0 then i else if j = 0 then 0 else n+j

private theorem slot_append (a : Op) (u v : List Op) :
    slot a (u++v) = appendSlot (visible a u).length (slot a u) (slot a v) := by
  by_cases h : a ∈ u
  · have cut : (u.takeWhile (· != a)).length ≠ u.length := by
      induction u with
      | nil => simp at h
      | cons b u ih =>
        by_cases eq : b = a <;> simp_all [Ne.symm]
    simp [slot,appendSlot,h,List.takeWhile_append,cut]
  · have no : ∀ x ∈ u, (x != a) = true := fun x hx => bne_iff_ne.mpr fun eq => h (eq ▸ hx)
    have clean : visible a u = u := by simpa only [visible,List.filter_eq_self] using no
    by_cases k : a ∈ v <;> simp [slot,appendSlot,h,k,clean,List.takeWhile_append_of_pos no,Nat.add_assoc]

/-- Compile one queried bit of a sequential composition. A positive slot
    from the first stage requires the second stage to permit some disposition.
    A slot from the second stage requires a normal-return path in the first. -/
def appendBit (n : Nat) (left : BitVec (n+2)) (right : BitVec m) (i : Nat) : Bool :=
  if i = 0 then left.getLsbD 0 && right.getLsbD 0 else
    ((right != 0) && left.getLsbD i) || (left.getLsbD 0 && decide (n < i) && right.getLsbD (i-n))

omit [DecidableEq Op] in
private theorem has_word (p : Frames Op R E X) (h : quiet p = true) : ∃ w, w ∈ words p := by
  have live : words p ≠ [] := by
    intro empty
    have test := test_words p (fun _ => false)
    simp [test_false,h,empty] at test
  exact List.exists_mem_of_ne_nil _ live

theorem appendBit_exact (a : Op) (left right : List (Sigma R)) (p : Frames Op R E X) (q : Frames Op R X Y)
    (hp : Follows a left p) (hq : Follows a right q) (i : Nat) :
    (encode a (left++right).length (seq p q)).getLsbD i =
      appendBit left.length (encode a left.length p) (encode a right.length q) i := by
  have joint := follows_seq a left right hp hq
  by_cases lp : quiet p = true
  · by_cases lq : quiet q = true
    · have leftBit (k : Nat) : (encode a left.length p).getLsbD k = true ↔ ∃ u ∈ words p, slot a u = k := by
        rw [has_slot a left p hp,lp]; simp
      have rightBit (k : Nat) : (encode a right.length q).getLsbD k = true ↔ ∃ v ∈ words q, slot a v = k := by
        rw [has_slot a right q hq,lq]; simp
      have live : (encode a right.length q != 0) = true := bne_iff_ne.mpr
        fun e => Bool.noConfusion (lq.symm.trans ((encode_zero a right q hq).mp e))
      apply Bool.eq_iff_iff.mpr
      rw [has_slot a (left++right) _ joint i]
      simp only [quiet_seq,lp,lq,true_and,Bool.true_and]
      obtain ⟨other,ho⟩ := has_word q lq
      have atPair (u v : List Op) (hu : u ∈ words p) :
          slot a (u++v) = appendSlot left.length (slot a u) (slot a v) := by
        rw [slot_append,hp u hu,List.length_map]
      by_cases zero : i = 0
      · subst i
        simp only [appendBit,↓reduceIte,Bool.and_eq_true,leftBit,rightBit,eq_self]
        constructor
        · rintro ⟨w,hw,pos⟩
          obtain ⟨u,hu,v,hv,rfl⟩ := (mem_words_seq p q _).mp hw
          rw [atPair u v hu] at pos
          by_cases x : slot a u = 0
          · by_cases y : slot a v = 0
            · exact ⟨⟨u,hu,x⟩,v,hv,y⟩
            · simp [appendSlot,x,y] at pos
          · simp [appendSlot,x] at pos
        · rintro ⟨⟨u,hu,x⟩,v,hv,y⟩
          exact ⟨u++v,(mem_words_seq ..).mpr ⟨u,hu,v,hv,rfl⟩,by simp [atPair u v hu,appendSlot,x,y]⟩
      · simp only [appendBit,zero,↓reduceIte,live,Bool.true_and,Bool.or_eq_true,Bool.and_eq_true,
          decide_eq_true_eq,leftBit,rightBit]
        constructor
        · rintro ⟨w,hw,pos⟩
          obtain ⟨u,hu,v,hv,rfl⟩ := (mem_words_seq p q _).mp hw
          rw [atPair u v hu] at pos
          by_cases x : slot a u = 0
          · by_cases y : slot a v = 0
            · simp [appendSlot,x,y] at pos; omega
            · simp [appendSlot,x,y] at pos
              exact .inr ⟨⟨⟨u,hu,x⟩,by omega⟩,v,hv,by omega⟩
          · exact .inl ⟨u,hu,by simpa [appendSlot,x] using pos⟩
        · rintro (⟨u,hu,x⟩ | ⟨⟨⟨u,hu,x⟩,later⟩,v,hv,y⟩)
          · exact ⟨u++other,(mem_words_seq ..).mpr ⟨u,hu,other,ho,rfl⟩,by simp [atPair u other hu,appendSlot,x,zero]⟩
          · have nz : slot a v ≠ 0 := by omega
            exact ⟨u++v,(mem_words_seq ..).mpr ⟨u,hu,v,hv,rfl⟩,by simp [atPair u v hu,appendSlot,x,nz]; omega⟩
    · have rq := (encode_zero a right q hq).mpr (by simpa using lq)
      have qr := (encode_zero a (left++right) _ joint).mpr (by simp [quiet_seq,lp,lq])
      simp [appendBit,rq,qr]
  · have rp := (encode_zero a left p hp).mpr (by simpa using lp)
    have qr := (encode_zero a (left++right) _ joint).mpr (by simp [quiet_seq,lp])
    simp [appendBit,rp,qr]

/-- Combine two whole receipts using fixed-width masks and one shift.
    A suffix that must run prevents an ordinary stop anywhere in the pair. -/
def appendCode (n m : Nat) (left : BitVec (n+2)) (right : BitVec (m+2)) : BitVec (n+m+2) :=
  if right = 0 then 0 else
    let early := left.setWidth' (show n+2 ≤ n+m+2 by omega) &&& ~~~1
    let late := right.setWidth' (show m+2 ≤ n+m+2 by omega)
    if left.getLsbD 0 then early ||| (late &&& 1) ||| ((late &&& ~~~1) <<< n) else early

private theorem appendCode_bit (n m : Nat) (left : BitVec (n+2)) (right : BitVec (m+2)) (i : Nat)
    (bound : i < n+m+2) :
    (appendCode n m left right).getLsbD i = appendBit n left right i := by
  by_cases zero : right = 0
  · subst right; simp [appendCode,appendBit]
  have live := bne_iff_ne.mpr zero
  have shifted : i-n < n+m+2 := by omega
  have diff : i-n = 0 ↔ ¬ n < i := by omega
  simp only [appendCode,ite_eq_right zero,appendBit,live,Bool.true_and]
  cases leftEnd : left.getLsbD 0 <;> simp only [Bool.false_eq_true,eq_self,↓reduceIte,
    BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth',bound,shifted,decide_true,Bool.true_and]
  all_goals by_cases start : i = 0 <;> by_cases later : n < i <;> by_cases cut : i < n
  all_goals first | omega | skip
  all_goals simp_all <;> grind

theorem sequence_code (a : Op) (left right : List (Sigma R)) (p : Frames Op R E X) (q : Frames Op R X Y)
    (hp : Follows a left p) (hq : Follows a right q) :
    (encode a (left++right).length (seq p q)).cast (by simp) =
      appendCode left.length right.length (encode a left.length p) (encode a right.length q) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_cast,appendBit_exact a left right p q hp hq,appendCode_bit _ _ _ _ _ hi]

end Koto.OpenHandler.Scheduled
