import Proof.PortChoice
import Proof.PortTarget
import Proof.PortArithmetic

/-! The source of an output remembers its decision tables. Its interpretation
    uses intersections, independently of the word supplied for each table. -/
namespace Koto.Port.Choice

def answer : Rows → Option Nat
  | [] => none
  | first :: rest => (first.filter (allows rest)).min?

theorem answer_iff {rows : Rows} {a : Nat} :
    answer rows = some a ↔ rows ≠ [] ∧ Common rows a ∧ ∀ b, Common rows b → a ≤ b := by
  cases rows with
  | nil => simp [answer]
  | cons first rest =>
    have cons (x : Nat) : Common (first :: rest) x ↔ x ∈ first ∧ Common rest x := by
      simp [Common]
    simp only [answer, List.min?_eq_some_iff, List.mem_filter, allows_iff, cons]
    simp

theorem answer_none {rows : Rows} :
    answer rows = none ↔ rows = [] ∨ ∀ a, ∃ row ∈ rows, a ∉ row := by
  cases rows with
  | nil => simp [answer]
  | cons first rest =>
    simp [answer, List.min?_eq_none_iff, List.filter_eq_nil_iff, allows_iff, Common]
    constructor
    · intro h a
      by_cases ha : a ∈ first
      · exact Or.inr (h a ha)
      · exact Or.inl ha
    · intro h a ha
      exact (h a).resolve_left (fun h => h ha)

/-- The reference compiler makes one test per row group. The emitted code
    may coalesce equal answers and balance the tests instead. -/
def synth (view : Word) (base : Nat) : List Rows → Option Word
  | [] => some (.lit 0)
  | rows :: rest => do
    let a ← answer rows
    let next ← synth view (base + 1) rest
    return .choose (base + 1) view (.lit a) next

private theorem check_of_answer {view word i rows a}
    (selected : answer rows = some a) (reads : observe view i word = some a) :
    checkAt view word i rows := by
  cases rows with
  | nil => simp [answer] at selected
  | cons row rest =>
    obtain ⟨_, common, least⟩ := answer_iff.mp selected
    simp only [checkAt, reads, Bool.and_eq_true]
    refine ⟨allows_iff.mpr common, List.all_eq_true.mpr ?_⟩
    intro b member
    by_cases yes : allows rest b
    · have hb : Common (row :: rest) b := by
        simp [Common]
        exact ⟨member, allows_iff.mp yes⟩
      simp [least b hb]
    · simp [yes]

private theorem synth_at {view base table word} (built : synth view base table = some word)
    {i rows} (atRow : table[i]? = some rows) :
    ∃ a, answer rows = some a ∧ observe view (base + i) word = some a := by
  induction table generalizing base i word with
  | nil => simp at atRow
  | cons first rest ih =>
    simp only [synth, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at built
    obtain ⟨a, ha, next, hn, rfl⟩ := built
    cases i with
    | zero =>
      simp at atRow
      exact ⟨a, atRow ▸ ha, by simp [observe]⟩
    | succ i =>
      obtain ⟨b, hb, atNext⟩ := ih hn (i := i) (by simpa using atRow)
      refine ⟨b, hb, ?_⟩
      rw [show base + (i+1) = base + 1 + i by omega]
      simpa [observe, Nat.not_lt_of_ge (Nat.le_add_right (base+1) i)] using atNext

theorem synth_sound {view table word} (built : synth view 0 table = some word) :
    checked view word table.length table := by
  simp only [checked, beq_self_eq_true, Bool.true_and, List.all_eq_true]
  intro i hi
  have here := List.getElem?_eq_getElem (List.mem_range.mp hi)
  obtain ⟨a, selected, reads⟩ := synth_at built here
  rw [here, Option.getD_some]
  exact check_of_answer selected (by simpa using reads)

/-- Failure is decisive, even against a different tree or an arbitrary
    selector on the same tags. An uncovered tag counts as a missing rule. -/
theorem synth_iff (view : Word) (base : Nat) (table : List Rows) :
    (∃ w, synth view base table = some w) ↔
      ∀ rows ∈ table, rows ≠ [] ∧ ∃ a, Common rows a := by
  have available (rows : Rows) : (∃ a, answer rows = some a) ↔ rows ≠ [] ∧ ∃ a, Common rows a := by
    rw [← Option.ne_none_iff_exists', Ne, answer_none]
    simp [Common]
  induction table generalizing base with
  | nil => simp [synth]
  | cons first rest ih =>
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨w, built⟩
      simp only [synth, bind, Option.bind_eq_some_iff] at built
      obtain ⟨a, ha, next, hn, _⟩ := built
      exact ⟨(available first).mp ⟨a,ha⟩, (ih _).mp ⟨next,hn⟩⟩
    · rintro ⟨head, tail⟩
      obtain ⟨a, ha⟩ := (available first).mpr head
      obtain ⟨w, hw⟩ := (ih (base + 1)).mpr tail
      simp [synth, ha, hw]

theorem complete (view : Word) (table : List Rows) :
    (∃ w, checked view w table.length table) ↔ ∃ w, synth view 0 table = some w := by
  constructor
  · rintro ⟨w, ok⟩
    apply (synth_iff ..).mpr
    intro rows member
    obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨present,a,ha,_⟩ := (sound ok).2 _ _ atRow
    exact ⟨present,a,ha⟩
  · rintro ⟨w, built⟩
    exact ⟨w, synth_sound built⟩

/-- A choice can be erased even when it is nested in another view or its
    implementation no longer reads any input. -/
inductive Term where
  | lit (n : Nat)
  | input (i : Nat)
  | offset (n : Nat) (v : Term)
  | pair (base : Nat) (x y : Term)
  | field (stride width : Nat) (v : Term)
  | payload (start width : Nat) (v : Term)
  | choose (cut : Nat) (v a b : Term)
  | select (v : Term) (size : Nat) (table : List Rows) (tree : Word)

def Term.lower : Term → Word
  | .lit a => .lit a
  | .input i => .input i
  | .offset n v => .offset n v.lower
  | .pair n x y => .pair n x.lower y.lower
  | .field n m v => .field n m v.lower
  | .payload n m v => .payload n m v.lower
  | .choose n v a b => .choose n v.lower a.lower b.lower
  | .select _ _ _ tree => tree

def Term.eval (r : List Nat) : Term → Option Nat
  | .lit a => some a
  | .input i => some (r[i]?.getD 0)
  | .offset n v => do return n + (← v.eval r)
  | .pair n x y => do return (← x.eval r) * n + (← y.eval r)
  | .field n m v => do return (← v.eval r) / n % m
  | .payload n m v => do return ((← v.eval r) - n) % m
  | .choose n v a b => do if (← v.eval r) < n then a.eval r else b.eval r
  | .select v _ table _ => do answer (← table[← v.eval r]?)

def Term.valid (sizes : List Nat) : Term → Bool
  | .lit _ | .input _ => true
  | .offset _ v | .field _ _ v | .payload _ _ v => v.valid sizes
  | .pair _ x y => x.valid sizes && y.valid sizes
  | .choose _ v a b => v.valid sizes && a.valid sizes && b.valid sizes
  | .select v size table tree =>
    v.valid sizes && v.lower.valid sizes && v.lower.width sizes ≤ size &&
      checked v.lower tree size table

theorem Term.correct {r sizes : List Nat} (fit : Fits r sizes) {e : Term}
    (ok : e.valid sizes) : e.eval r = some (e.lower.eval r) := by
  induction e with
  | lit | input => rfl
  | offset _ _ ih | field _ _ _ ih | payload _ _ _ ih =>
    simp only [valid] at ok
    simp [eval, lower, Word.eval, ih ok]
  | pair _ _ _ ix iy =>
    simp only [valid, Bool.and_eq_true] at ok
    simp [eval, lower, Word.eval, ix ok.1, iy ok.2]
  | choose _ _ _ _ iv ia ib =>
    simp only [valid, Bool.and_eq_true] at ok
    simp [eval, lower, Word.eval, iv ok.1.1, ia ok.1.2, ib ok.2, apply_ite some]
  | select v size table tree ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨len, all⟩ := sound ok.2
    have lt : v.lower.eval r < table.length :=
      len.symm ▸ Nat.lt_of_lt_of_le (v.lower.bounded fit ok.1.1.2) ok.1.2
    have here := List.getElem?_eq_getElem lt
    obtain ⟨present, a, common, least, reads⟩ := all _ _ here
    have selected := answer_iff.mpr ⟨present, common, least⟩
    simp [eval, lower, ih ok.1.1.1, here, selected, reads r rfl]

def output : Op → Option Word
  | .send _ _ _ w | .ret _ w => some w
  | _ => none

def extend (sizes : List Nat) : Op → List Nat
  | .recv _ n _ => sizes ++ [n]
  | _ => sizes

/-- Keep the expression at its instruction address, including under reuse.
    The endpoint supplies the actual word and the sizes of earlier receives. -/
def along {α : Type} (test : List Nat → Op → α → Bool)
    (sizes : List Nat) : List Op → List α → Bool
  | [], [] => true
  | op :: ops, x :: xs => test sizes op x && along test (extend sizes op) ops xs
  | _, _ => false

def aligned := along (fun sizes op (term : Option Term) =>
  term.map Term.lower == output op && term.all (Term.valid sizes))

/-- An arm which unwraps the final alternative of a sum and rebuilds
    it at the same offset can forward the input rank. Only do this
    under the original discriminant and with its declared bound. -/
def rebuild (sizes : List Nat) (n : Nat) (v a b : Word) : Word :=
  match v with
  | .input i =>
    let top := sizes[i]?.getD 0
    if n < top ∧ b = .offset n (.payload n (top-n) (.input i)) then
      if n = 1 ∧ a = .lit 0 then .input i else .choose n (.input i) a (.input i)
    else .choose n (.input i) a b
  | w => .choose n w a b

private theorem rebuild_eval {r s : List Nat} (fit : Fits r s) (n : Nat) (v a b : Word) :
    (rebuild s n v a b).eval r = (Word.choose n v a b).eval r := by
  cases v <;> try rfl
  case input i =>
    simp only [rebuild]
    split
    · rename_i h
      obtain ⟨lt,rfl⟩ := h
      have limit := fit i (by omega)
      have small := Nat.mod_eq_of_lt
        (show r[i]?.getD 0 - n < s[i]?.getD 0 - n by omega)
      split
      · rename_i h
        obtain ⟨rfl,rfl⟩ := h
        simp only [Word.eval,small]
        split <;> omega
      · by_cases low : r[i]?.getD 0 < n <;> simp [Word.eval,small,low] <;> omega
    · rfl

def forward (s : List Nat) : Word → Word
  | .choose n v a b => rebuild s n v (forward s a) (forward s b)
  | w => w

theorem forward_eval {r s : List Nat} (fit : Fits r s) (w : Word) :
    (forward s w).eval r = w.eval r := by
  induction w <;> try rfl
  case choose n v a b _ ia ib =>
    rw [forward,rebuild_eval fit]
    simp only [Word.eval,ia,ib]

theorem forward_reads (s : List Nat) (w : Word) (i : Nat) :
    i ∈ (forward s w).inputs → i ∈ w.inputs := by
  induction w <;> try exact id
  case choose n v a b _ ia ib =>
    rw [forward]
    cases v <;> simp only [rebuild] <;> (repeat' split) <;>
      simp only [Word.inputs,List.mem_append] at * <;> grind

/-- Count tests and arithmetic operators in the emitted expression.
    Reads, assignments, calls and machine instructions are separate costs. -/
def operations : Word → Nat
  | .lit _ | .input _ => 0
  | .offset _ v => 1 + operations v
  | .pair _ x y => 2 + operations x + operations y
  | .field _ _ v => 2 + operations v
  | .payload _ _ v => 3 + operations v
  | .choose _ v a b => 1 + operations v + operations a + operations b

theorem forward_cost (s : List Nat) (w : Word) : operations (forward s w) ≤ operations w := by
  induction w <;> try exact Nat.le_refl _
  case choose n v a b _ ia ib =>
    rw [forward]
    cases v <;> simp only [rebuild] <;> (repeat' split) <;> simp only [operations] <;> omega

private def recovered (f : Nat → Nat) (sizes : List Nat) (v : Option Word) (w : Word) :=
  if v = some (w.rename f) then w else forward sizes w

def operands (f : Nat → Nat) := along (fun sizes op value =>
  match output op with
  | none => value.isNone
  | some w =>
    let u := recovered f sizes value w
    value == some (u.rename f) && w.valid sizes && w.immediates && u.valid sizes && u.immediates)

private theorem fits_append {r s : List Nat} {v n : Nat}
    (len : r.length = s.length) (fit : Fits r s) (ok : v < n) :
    Fits (r ++ [v]) (s ++ [n]) := by
  intro i
  by_cases small : i < s.length
  · rw [List.getElem?_append_left small, List.getElem?_append_left (len.symm ▸ small : i < r.length)]
    exact fit i
  rw [List.getElem?_append_right (Nat.le_of_not_gt small),
      List.getElem?_append_right (show r.length ≤ i by omega), len]
  cases i - s.length with
  | zero => exact fun _ => ok
  | succ => simp

private theorem suffix {α : Type} {test : List Nat → Op → α → Bool}
    {d e : Direct} {rs : List Reply} {sizes : List Nat}
    {ts : List α} (len : d.data.length = sizes.length) (fit : Fits d.data sizes)
    (ok : along test sizes d.rest ts) (h : execute d rs = some e) :
    ∃ before bounds, d.rest = before ++ e.rest ∧ e.data.length = bounds.length ∧
      Fits e.data bounds ∧ along test bounds e.rest (ts.drop before.length) := by
  induction rs generalizing d sizes ts with
  | nil =>
    cases h
    exact ⟨[],sizes,rfl,len,fit,ok⟩
  | cons r rs ih =>
    simp only [execute, Option.bind_eq_some_iff] at h
    obtain ⟨next,one,more⟩ := h
    obtain ⟨xs,data⟩ := d
    obtain ⟨commit,v⟩ := r
    cases xs with
    | nil => simp [invoke] at one
    | cons op xs =>
      cases commit with
      | false =>
        simp [invoke, bind, Option.bind_eq_some_iff] at one
        obtain ⟨_,rfl⟩ := one
        exact ih len fit ok more
      | true =>
        cases ts with
        | nil => simp [along] at ok
        | cons term ts =>
          simp only [along, Bool.and_eq_true] at ok
          have step : next.rest = xs ∧ next.data.length = (extend sizes op).length ∧
              Fits next.data (extend sizes op) := by
            cases op <;> cases v <;> simp [invoke,calls,bind,Option.bind_eq_some_iff] at one
            all_goals first
              | subst next; exact ⟨rfl,len,fit⟩
              | obtain ⟨_,rfl⟩ := one; exact ⟨rfl,len,fit⟩
              | obtain ⟨_,lt,rfl⟩ := one
                simp [guard] at lt
                exact ⟨rfl,by simpa [extend] using len, fits_append len fit lt⟩
          obtain ⟨rest, count, valid⟩ := step
          obtain ⟨past,bounds,eq,size,fits,checked⟩ := ih count valid (rest.symm ▸ ok.2) more
          exact ⟨op :: past,bounds,congrArg (List.cons op) (rest.symm.trans eq),size,fits,checked⟩

private theorem reached {α : Type} {test : List Nat → Op → α → Bool}
    {p : Interface} {ts : List α} {loans es d op ops}
    (ok : along test [] p.code ts) (h : run loans (start p) es = some d)
    (atOp : d.rest = op :: ops) :
    ∃ x bounds, ts[p.code.length - d.rest.length]? = some x ∧
      d.data.length = bounds.length ∧ Fits d.data bounds ∧ test bounds op x := by
  obtain ⟨past,bounds,eq,len,fit,tail⟩ := suffix rfl (by simp [Fits,erase,start]) ok (direct h)
  change p.code = past ++ d.rest at eq
  change along test bounds d.rest _ = true at tail
  rw [eq, List.length_append, Nat.add_sub_cancel, ← List.head?_drop]
  rw [atOp] at tail
  cases left : ts.drop past.length with
  | nil => simp [left,along] at tail
  | cons x xs =>
    simp only [left,along,Bool.and_eq_true] at tail
    exact ⟨x,bounds,rfl,len,fit,tail.1⟩

/-- At every reached send or return, reading the normalized expression gives
    the offered rank. The statement also covers the very first attempt. -/
theorem offered {p : Interface} {ts : List (Option Term)} {loans es d}
    (ok : aligned [] p.code ts) (h : run loans (start p) es = some d)
    {op ops w} (atOp : d.rest = op :: ops) (uses : output op = some w) :
    ∃ term, ts[p.code.length - d.rest.length]? = some (some term) ∧
      term.eval d.data = some (w.eval d.data) := by
  unfold aligned at ok
  obtain ⟨term,bounds,here,_,fit,yes⟩ := reached ok h atOp
  cases term with
  | none => simp [uses] at yes
  | some e =>
    simp [uses] at yes
    exact ⟨e,here,yes.1 ▸ Term.correct fit yes.2⟩

/-- The recovered expression runs on the actual compact bank, even when
    a worker retries an action and when both arms are evaluated eagerly. -/
theorem rank32 {p : Interface} {vs : List (Option Word)} {l : Target.Layout} {loans es d}
    (layout : l.valid p.code) (ok : operands l.addr [] p.code vs)
    (h : run loans (start p) es = some d)
    {op ops w} (atOp : d.rest = op :: ops) (uses : output op = some w) :
    ∃ m value z, l.play (l.initial p) (attempts es) = some m ∧ m.rest = d.rest ∧
      vs[p.code.length - d.rest.length]? = some (some value) ∧
      value.eval32 m.bank = some z ∧ z.toNat = w.eval d.data := by
  unfold operands at ok
  obtain ⟨value,bounds,here,len,fit,yes⟩ := reached ok h atOp
  simp only [uses,Bool.and_eq_true,beq_iff_eq] at yes
  obtain ⟨⟨⟨⟨found, _⟩, _⟩, valid⟩, small⟩ := yes
  let u := recovered l.addr bounds value w
  have eqv : u.eval d.data = w.eval d.data := by
    unfold u recovered
    split
    · rfl
    · exact forward_eval fit w
  obtain ⟨m,ran,rep⟩ := Target.Layout.replay layout h
  have cells (i) (input : i ∈ u.inputs) (lt : i < d.data.length) :
      m.bank[l.addr i]? = d.data[i]? := by
    have hi : i ∈ w.inputs := by
      unfold u recovered at input
      split at input
      · exact input
      · exact forward_reads bounds w i input
    apply rep.agree
    · rw [rep.count]
      exact lt
    · rw [rep.rest]
      change i ∈ d.rest.flatMap Op.inputs
      rw [atOp]
      apply List.mem_append_left
      cases op <;> simp [output] at uses
      all_goals simp [Op.inputs,uses,hi]
  obtain ⟨z,hz,eq⟩ := Word.exact32 len fit valid small cells
  exact ⟨m,u.rename l.addr,z,ran,rep.rest,by rw [here,found],hz,eq.trans eqv⟩

/-- The compact machine reads that same rank even when the source expression
    mentions a view whose register has disappeared. -/
theorem compact {p : Interface} {ts : List (Option Term)} {l : Target.Layout} {loans es d}
    (valid : p.valid) (ok : aligned [] p.code ts) (layout : l.valid p.code)
    (h : run loans (start p) es = some d)
    {op ops w} (atOp : d.rest = op :: ops) (uses : output op = some w) :
    ∃ m term, l.play (l.initial p) (attempts es) = some m ∧ m.rest = d.rest ∧
      ts[p.code.length - d.rest.length]? = some (some term) ∧
      term.eval d.data = some ((w.rename l.addr).eval m.bank) := by
  obtain ⟨term, atTerm, eq⟩ := offered ok h atOp uses
  obtain ⟨m, _, ran, _, rest, _, _, fields⟩ := Target.compact valid layout h
  have field : w ∈ Target.fields op := by
    cases op <;> simp [output] at uses
    all_goals simp [Target.fields,uses]
  exact ⟨m,term,ran,rest,atTerm,by rw [(fields op ops atOp w field).2, eq]⟩

/-- Linking uses the very same code as the output check. -/
theorem projected {ps : List Interface} {plan : List Beat} {i : Nat} {p : Interface}
    {ts : List (Option Term)} {loans es d}
    (link : linked ps plan) (member : (p,i) ∈ ps.zipIdx)
    (ok : aligned [] p.code ts) (h : run loans (start p) es = some d)
    {op ops w} (atOp : d.rest = op :: ops) (uses : output op = some w) :
    ∃ past term, project i plan = past ++ op :: ops ∧
      ts[past.length]? = some (some term) ∧ term.eval d.data = some (w.eval d.data) := by
  obtain ⟨term, atTerm, eq⟩ := offered ok h atOp uses
  obtain ⟨past, code, _⟩ := Target.address (direct h)
  change p.code = past ++ d.rest at code
  rw [code, List.length_append, Nat.add_sub_cancel] at atTerm
  exact ⟨past, term, by rw [(projects link member).2, code, atOp], atTerm, eq⟩

end Koto.Port.Choice
