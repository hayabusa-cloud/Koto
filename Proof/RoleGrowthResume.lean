import Proof.RoleGrowthBlock
import Proof.RoleGrowthShared

/-! One call sequence serves every phase. A host may change the import
    table on installation, then reuses it unchanged across repetitions. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Growth.Resume
open Koto.UtilityBinding
open Koto.OpenHandler.Discard Koto.OpenHandler.Discard.Recursive

def LengthOK (p : Growth String) (m : Nat) :=
  if p.period = [] then m = 0 else 0 < m ∧ p.modulus ∣ m

instance (p : Growth String) (m : Nat) : Decidable (LengthOK p m) := by
  unfold LengthOK
  split <;> infer_instance

def labels (p : Growth String) (t m : Nat) := take (shift p.period t) m

def Serves (p : Growth String) (t : Nat) (slots : List Nat) (table : Table) :=
  ∃ w, Matches table slots w ∧ ∀ x, reads (shift p.period t) x ↔ reads w x

theorem source (g : Growth (Fin n)) (name : Fin n → String) (h : (g.map name).commutes)
    (p : Residual n g.program) (slots : List Nat) (table : Table) :
    Serves (g.map name) (p.word.length % (g.map name).modulus) slots table ↔
      ∃ w, Matches table slots w ∧ ∀ x b,
        (Cycle.requests p.remaining name).cut x b ↔ b = .pending ∧ reads w x := by
  simp only [Serves,at_cut g name h]
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  exact ⟨fun eq x _ => and_congr_right fun _ => eq x,
    fun eq x => by simpa using eq x .pending⟩

variable {slots : List Nat}

private theorem length_of_match (fits : Matches table slots w) : w.length = slots.length := by
  simpa using congrArg List.length (Eq.symm fits)

/-- Executing the same table k times yields a legal pending trace.
    A host that records calls forces the exact same order and cost. -/
theorem exact_calls (g : Growth (Fin n)) (name : Fin n → String) (h : (g.map name).commutes)
    (p : Residual n g.program) (ok : Serves (g.map name)
      (p.word.length % (g.map name).modulus) slots table) (k : Nat) :
    ∃ w, Matches table (copies slots k) w ∧
      (Cycle.requests p.remaining name).cut w .pending ∧
      ∀ v, (∀ f : String → List String → List String,
        UtilityTarget.run f v [] = UtilityTarget.run f w []) →
        v = w ∧ v.length = k * slots.length := by
  obtain ⟨row,fits,trace⟩ := (source g name h p slots table).mp ok
  refine ⟨copies row k,?_,(trace _ _).mpr ⟨rfl,k,List.prefix_rfl⟩,?_⟩
  · unfold Matches at fits ⊢
    induction k with
    | zero => rfl
    | succ k ih => rw [copies,copies,List.map_append,List.map_append,ih,fits]
  · intro v same
    have eq := (UtilityTarget.word_iff ..).mp same
    exact ⟨eq,by rw [eq,copies_length,length_of_match fits]⟩

theorem labels_length {p : Growth String} (ok : LengthOK p m) (t : Nat) :
    (labels p t m).length = m := by
  unfold LengthOK at ok
  split at ok
  · simp [labels,take,ok]
  · exact take_length (by simpa [← List.length_pos_iff,shift_length] using
      (show p.period ≠ [] from by assumption)) _

theorem serves_iff (p : Growth String) (h : p.commutes) (t : Nat) (slots : List Nat)
    (table : Table) :
    Serves p t slots table ↔ LengthOK p slots.length ∧ Matches table slots (labels p t slots.length) := by
  unfold Serves
  simp only [exact_block]
  unfold LengthOK labels modulus
  rw [ite_eq_left h]
  constructor
  · rintro ⟨w,fits,ok,eq⟩
    rw [length_of_match fits] at ok eq
    exact ⟨ok,eq ▸ fits⟩
  · rintro ⟨ok,fits⟩
    exact ⟨_,fits,by rwa [length_of_match fits],by rw [length_of_match fits]⟩

def Supports (p : Growth String) (n : Nat) (slots : List Nat) :=
  ∀ t, ∃ table, table.size = n ∧ Serves p t slots table

/-- Quantifying over rotations gives exactly the same implementations as
    quantifying over reachable residuals of the checked source. The table
    may depend on the entire residual, including unobservable history. -/
theorem supports_iff {g : Growth (Fin n)} (checked : Certified s g)
    (name : Fin n → String) (h : (g.map name).commutes)
    (count : Nat) (slots : List Nat) :
    Supports (g.map name) count slots ↔
      ∀ p : Residual n s.raw, ∃ table : Table, table.size = count ∧
        ∃ w, Matches table slots w ∧ ∀ x b,
          (Cycle.requests p.remaining name).cut x b ↔ b = .pending ∧ reads w x := by
  rw [← checked.source]
  simp only [← source g name h]
  constructor
  · exact fun all _ => all _
  · intro actual t
    obtain ⟨p,eq⟩ : ∃ p : Residual n g.program,
        p.word.length % (g.map name).modulus = t % (g.map name).modulus := by
      by_cases silent : g.period = []
      · exact ⟨g.atRound 0,by simp [g.silent name silent,Nat.mod_one]⟩
      obtain ⟨p,hp⟩ := g.at_age silent t
      exact ⟨p,by rw [hp]⟩
    have same : shift (g.map name).period (p.word.length % (g.map name).modulus) =
        shift (g.map name).period t := by
      rw [eq,shift_iff]
      simp [modulus,h]
    simpa only [Serves,same] using actual p

def tableAt (p : Growth String) (t m : Nat) : Table :=
  ((labels p t m).map some).toArray

theorem canonical (p : Growth String) (h : p.commutes) (ok : LengthOK p m) :
    Supports p m (List.range m) := by
  intro t
  refine ⟨tableAt p t m,by simp [tableAt,labels_length ok],(serves_iff _ h ..).mpr ?_⟩
  rw [List.length_range]
  refine ⟨ok,?_⟩
  unfold Matches
  apply List.ext_getElem?
  intro i
  by_cases hi : i < m
  · simp [List.getElem?_map,tableAt,hi,labels_length ok]
  · rw [List.getElem?_eq_none (by simpa using hi),
      List.getElem?_eq_none (by simpa [labels_length ok] using hi)]

/-- Sharing a slot forces agreement under *every* rotation. -/
theorem separates (p : Growth String) (h : p.commutes)
    (all : Supports p n slots) {i j : Nat} (hi : i < slots.length) (hj : j < slots.length)
    (eq : slots[i] = slots[j]) : i % p.modulus = j % p.modulus := by
  rw [modulus,ite_eq_left h,← shift_iff]
  apply List.ext_getElem?
  intro t
  by_cases ht : t < p.period.length
  · rw [reads_at (whole _) t (by rwa [shift_length]),reads_at (whole _) t (by rwa [shift_length]),
      ← shift_add,← shift_add,Nat.add_comm i,Nat.add_comm j,shift_add,shift_add]
    obtain ⟨table,_,s⟩ := all t
    obtain ⟨ok,fits⟩ := (serves_iff _ h ..).mp s
    have left := position fits i
    have right := position fits j
    rw [List.getElem?_eq_getElem hi,eq] at left
    rw [List.getElem?_eq_getElem hj] at right
    have same := left.symm.trans right
    have atSlot (k : Nat) (lt : k < slots.length) :=
      reads_at (w := labels p t slots.length) (take_reads ..) k (by rwa [labels_length ok t])
    rw [atSlot i hi,atSlot j hj] at same
    cases a : (shift (shift p.period t) i)[0]? <;>
      cases b : (shift (shift p.period t) j)[0]? <;> simp [a,b] at same ⊢ <;> assumption
  · rw [List.getElem?_eq_none (by rw [shift_length];omega),
      List.getElem?_eq_none (by rw [shift_length];omega)]

private theorem bounded (p : Growth String) (all : Supports p n slots)
    (i : Nat) (hi : i < slots.length) : slots[i] < n := by
  obtain ⟨table,rfl,w,fits,_⟩ := all 0
  have row := position fits i
  have h : i < w.length := by rwa [length_of_match fits]
  simp [hi,h] at row
  exact (Array.getElem?_eq_some_iff.mp row).choose

theorem active_length (p : Growth String) (h : p.commutes) (ne : p.period ≠ [])
    (all : Supports p n slots) : 0 < slots.length ∧ p.modulus ∣ slots.length := by
  obtain ⟨table,_,s⟩ := all 0
  simpa only [LengthOK,ne,↓reduceIte] using ((serves_iff p h ..).mp s).1

/-- Distinct residues in the first complete block need distinct imports. -/
theorem slot_bound {js : List Nat} {m : Nat} (p : Growth String) (all : Supports p n js)
    (le : m ≤ js.length)
    (unique : ∀ i j (hi : i < js.length) (hj : j < js.length),
      js[i] = js[j] → i % m = j % m) : m ≤ n := by
  have lt (i : Fin m) := Nat.lt_of_lt_of_le i.isLt le
  let f (i : Fin m) : Fin n := ⟨js[i.val]'(lt i),bounded p all _ (lt i)⟩
  have inj (i j : Fin m) (eq : f i = f j) : i = j := by
    have same := congrArg Fin.val eq
    have id := unique i j (lt i) (lt j) same
    rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at id
    exact Fin.ext id
  have nd : ((List.finRange m).map f).Nodup :=
    (List.nodup_finRange m).map (S := fun x y : Fin n => x ≠ y) (f := f)
      (fun x y ne eq => ne (inj x y eq))
  simpa using nd.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)

/-- The least common multiple controls both the number of calls and
    the number of independent imports even with unrestricted choice
    of a different table at every cut. -/
def span (a b : Growth String) :=
  if b.period = [] then 0 else Nat.lcm a.modulus b.modulus

structure Optimal (a b : Growth String) (m : Nat) : Prop where
  left : Supports a m (List.range m)
  right : Supports b m (List.range m)
  least {n : Nat} {js : List Nat} : Supports a n js → Supports b n js → m ≤ js.length ∧ m ≤ n

theorem optimal (a b : Growth String) (ha : a.commutes) (hb : b.commutes)
    (silence : a.period = [] ↔ b.period = []) : Optimal a b (span a b) := by
  unfold span
  split
  next z =>
    exact ⟨canonical a ha (by simp [LengthOK,silence.mpr z]),
      canonical b hb (by simp [LengthOK,z]),fun _ _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
  next active =>
    have old := mt silence.mp active
    have pos : 0 < Nat.lcm a.modulus b.modulus := by
      rw [modulus,modulus,ite_eq_left ha,ite_eq_left hb]
      exact Nat.lcm_pos (width_spec _).1 (width_spec _).1
    refine ⟨canonical a ha ?_,canonical b hb ?_,?_⟩
    · rw [LengthOK,ite_eq_right old]
      exact ⟨pos,Nat.dvd_lcm_left ..⟩
    · rw [LengthOK,ite_eq_right active]
      exact ⟨pos,Nat.dvd_lcm_right ..⟩
    intro n js left right
    have ⟨nonempty,da⟩ := active_length a ha old left
    have db := (active_length b hb active right).2
    have le := Nat.le_of_dvd nonempty (Nat.lcm_dvd da db)
    refine ⟨le,slot_bound a left le ?_⟩
    intro i j hi hj same
    exact (Phase.joint ..).mpr
      ⟨separates a ha left hi hj same,separates b hb right hi hj same⟩

theorem shared (plan : Growth (Fin n)) (old next : Fin n → String)
    (ha : (plan.map old).commutes) (hb : (plan.map next).commutes) :
    Optimal (plan.map old) (plan.map next) (span (plan.map old) (plan.map next)) :=
  optimal _ _ ha hb (by simp [period,map])

end Koto.RecursiveFunctions.Usage.Roles.Growth.Resume
