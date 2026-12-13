import Proof.Pool

/-! Several decisions may depend on the same comparison at a cut.
    The low bit records its result. The remaining bits recover the
    original observation, so each key can keep its old permission. -/
namespace Koto.Role.Pool.Shared

variable {n : Nat} {f : Delta n} {root : Cut} {rows : Table n}
    {v : View n} {read : Cut → Nat} {p q : Policy n} {lo hi t : Nat}

def observe (v : View n) (read : Cut → Nat) (t : Nat) : View n :=
  fun s i => 2 * v s i + if read s < t then 1 else 0

def allow (bad below above : List (Key n)) : Policy n :=
  fun i j d => permit bad i j (d / 2) ||
    decide ((i,j,d / 2) ∈ if d % 2 = 1 then below else above)

theorem allows_iff (bad below above : List (Key n)) (s : Cut) (i : Fin n) :
    allow bad below above i (phase s i) (observe v read t s i) = true ↔
      permit bad i (phase s i) (v s i) = true ∨
      (i,phase s i,v s i) ∈ (if read s < t then below else above) := by
  unfold allow observe
  have odd : (2 * v s i + 1) / 2 = v s i := by omega
  by_cases h : read s < t <;> simp [h, odd, Nat.add_mod]

def mix (p q : Policy n) : Policy n :=
  fun i j d => if d % 2 = 1 then q i j d else p i j d

/-- The observed branch chooses a policy for the entire cut. Even
    coverage by a different actor at each endpoint is enough. -/
theorem interpolate (left : Preserves f root (observe v read lo) p)
    (right : Preserves f root (observe v read hi) q) (a : lo ≤ t) (b : t ≤ hi) :
    Preserves f root (observe v read t) (mix p q) := by
  intro s reach
  by_cases h : read s < t
  · have u := Nat.lt_of_lt_of_le h b
    simpa [mix,observe,h,u,Nat.add_mod] using right s reach
  · have l : ¬ read s < lo := fun out => h (Nat.lt_of_lt_of_le out a)
    simpa [mix,observe,h,l] using left s reach

theorem controller (left : Preserves f root (observe v read lo) p)
    (right : Preserves f root (observe v read hi) p) (a : lo ≤ t) (b : t ≤ hi) :
    Preserves f root (observe v read t) p := by
  have same : mix p p = p := by funext i j d; simp [mix]
  exact same ▸ interpolate left right a b

theorem interval (left : ¬ Possible f root (observe v read lo))
    (first : Preserves f root (observe v read (lo+1)) p)
    (last : Preserves f root (observe v read hi) p)
    (right : ¬ Possible f root (observe v read (hi+1))) (t : Nat) :
    Possible f root (observe v read t) ↔ lo < t ∧ t ≤ hi := by
  constructor
  · rintro ⟨q,ok⟩
    constructor
    · exact Nat.lt_of_not_ge fun h => left ⟨_,interpolate ok first h (by omega)⟩
    · exact Nat.le_of_not_gt fun h => right ⟨_,interpolate last ok (by omega) h⟩
  · rintro ⟨a,b⟩
    exact ⟨_,controller first last a b⟩

/-- At an excluded threshold, each enabled key at one reachable cut
    must also occur on a losing edge with the same comparison result. -/
theorem blocked (h : Valid f root rows) {a : Row n}
    (mem : a ∈ rows) (live : a.remaining ≠ some 0)
    (loss : ∀ i, (edge a i).isSome = true →
      ∃ b ∈ rows, Loses v (i,phase a.cut i,v a.cut i) b) :
    ¬ Possible f root v := by
  rintro ⟨p,ok⟩
  obtain ⟨safe,total⟩ := (preserves_iff h p).mp ok
  obtain ⟨i,on,yes⟩ := total a mem live
  obtain ⟨b,m,ph,d,enabled,no⟩ := loss i on
  exact Bool.noConfusion (no.symm.trans
    (safe b m i enabled (by rw [ph,d]; exact yes)))

/-- Views may use the phase and next depth differently at every
    decision. Equal keys and equal readings still force the same view. -/
def Uses {α : Type} (base : View n) (sample : Cut → α) (w : View n) :=
  ∀ a b i, phase a i = phase b i → base a i = base b i →
    sample a = sample b → w a i = w b i

/-- One live row and a list of losing rows. Only optimal moves
    need witnesses, since safety already forbids the other moves. -/
def conflict {α : Type} [DecidableEq α] (idx : Index n) (base : View n)
    (sample : Cut → α) (ref : Nat × List Nat) : Bool :=
  (idx.get ref.1).any fun a =>
    decide (a.remaining ≠ some 0 ∧ ∀ i, grant a i = true →
      ∃ k ∈ ref.2, (idx.get k).any (fun b => decide
        (Loses base (i,phase a.cut i,base a.cut i) b ∧ sample b.cut = sample a.cut)) = true)

/-- No recoding of the reading can separate the permitted move
    from its losing occurrence. This also covers a pair of readings
    when the second input leaves the same witnesses indistinguishable. -/
theorem excludes {α : Type} [DecidableEq α] {idx : Index n} {base : View n}
    {sample : Cut → α} {ref : Nat × List Nat}
    (h : Valid f root idx.rows) (ok : Possible f root v)
    (clash : conflict idx base sample ref = true) : ¬ Uses base sample v := by
  intro uses
  obtain ⟨p,works⟩ := ok
  obtain ⟨safe,total⟩ := (preserves_iff h p).mp works
  obtain ⟨a,atA,check⟩ := (Option.any_eq_true _ _).mp clash
  rw [idx.correct] at atA
  have ma := List.mem_of_getElem? atA
  obtain ⟨live,losses⟩ := of_decide_eq_true check
  obtain ⟨i,on,yes⟩ := total a ma live
  obtain ⟨k,_,lost⟩ := losses i (safe a ma i on yes)
  obtain ⟨b,atB,matchKey⟩ := (Option.any_eq_true _ _).mp lost
  rw [idx.correct] at atB
  obtain ⟨⟨ph,d,enabled,no⟩,eq⟩ := of_decide_eq_true matchKey
  have same := uses b.cut a.cut i ph d eq
  exact Bool.noConfusion (no.symm.trans
    (safe b (List.mem_of_getElem? atB) i enabled (by rw [same,ph]; exact yes)))

end Koto.Role.Pool.Shared
