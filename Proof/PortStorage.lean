import Proof.PortDirect

/-! A slot holds one unchanged input rank. A worker must retain every
    operand of every future offer, even across a blocked release. -/
namespace Koto.Port

def Word.inputs : Word → List Nat
  | .lit _ => []
  | .input i => [i]
  | .offset _ x | .field _ _ x | .payload _ _ x => x.inputs
  | .pair _ x y => x.inputs ++ y.inputs
  | .choose _ x a b => x.inputs ++ a.inputs ++ b.inputs

def Word.rename (f : Nat → Nat) : Word → Word
  | .lit n => .lit n
  | .input i => .input (f i)
  | .offset n x => .offset n (x.rename f)
  | .pair n x y => .pair n (x.rename f) (y.rename f)
  | .field n m x => .field n m (x.rename f)
  | .payload n m x => .payload n m (x.rename f)
  | .choose n x a b => .choose n (x.rename f) (a.rename f) (b.rename f)

theorem Word.eval_rename {f : Nat → Nat} {bank data : List Nat} {w : Word}
    (agree : ∀ i ∈ w.inputs, bank[f i]? = data[i]?) :
    (w.rename f).eval bank = w.eval data := by
  induction w with
  | lit => rfl
  | input i => simp [rename,eval,agree i (by simp [inputs])]
  | offset _ _ ih | field _ _ _ ih | payload _ _ _ ih =>
    simp only [rename,eval,ih agree]
  | pair _ _ _ ia ib =>
    rw [inputs] at agree
    simp only [rename,eval,ia (fun i h => agree i (by simp [h])),
      ib (fun i h => agree i (by simp [h]))]
  | choose _ _ _ _ ix ia ib =>
    rw [inputs] at agree
    simp only [rename,eval,ix (fun i h => agree i (by simp [h])),
      ia (fun i h => agree i (by simp [h])),ib (fun i h => agree i (by simp [h]))]

def Op.inputs : Op → List Nat
  | .send _ _ _ w | .ret _ w => w.inputs
  | _ => []

namespace Target

def reads : Op → Bool | .recv .. => true | _ => false

def registers (xs : List Op) := (xs.filter reads).length

/-- Walk backwards. A receive discharges the input that it defines. -/
def demand (n : Nat) : List Op → List Nat
  | [] => []
  | .recv _ _ _ :: xs => (demand (n+1) xs).filter (· < n)
  | a :: xs => (a.inputs ++ demand n xs).eraseDups

theorem demand_iff {i n : Nat} {xs : List Op} (earlier : i < n) :
    i ∈ demand n xs ↔ i ∈ xs.flatMap Op.inputs := by
  induction xs generalizing n with
  | nil => simp [demand]
  | cons a xs ih =>
    cases a <;> simp only [demand,List.flatMap_cons,List.mem_eraseDups,List.mem_append,
      List.mem_filter,decide_eq_true_eq]
    all_goals first | rw [ih earlier] | simp [Op.inputs,earlier,ih (Nat.lt_succ_of_lt earlier)]

def survivors (n : Nat) (xs : List Op) :=
  (demand (n+1) xs).filter (· < n)

def live (n : Nat) (xs : List Op) :=
  if n ∈ demand (n+1) xs then n :: survivors n xs else survivors n xs

theorem live_iff {i n : Nat} {xs : List Op} :
    i ∈ live n xs ↔ i ≤ n ∧ i ∈ xs.flatMap Op.inputs := by
  have old : i ∈ survivors n xs ↔ i < n ∧ i ∈ xs.flatMap Op.inputs := by
    simp only [survivors,List.mem_filter,decide_eq_true_eq]
    by_cases h : i < n
    · rw [demand_iff (Nat.lt_succ_of_lt h),and_comm]
    · simp [h]
  simp only [live,demand_iff (Nat.lt_succ_self n)]
  split <;> simp only [List.mem_cons,old] <;> grind

structure Layout where
  width : Nat
  cells : List Nat
  deriving Repr

namespace Layout

/-- A cell outside the bank means that the receive has no store. -/
def addr (l : Layout) (i : Nat) := l.cells[i]?.getD l.width

def fits (l : Layout) (indices : List Nat) : Bool :=
  let cells := indices.map l.addr
  cells.all (· < l.width) && decide cells.Nodup

def safe (l : Layout) (n : Nat) : List Op → Bool
  | [] => true
  | .recv _ _ _ :: xs =>
    l.fits (live n xs) && (decide (l.addr n < l.width) == decide (n ∈ demand (n+1) xs)) &&
      l.safe (n+1) xs
  | _ :: xs => l.safe n xs

def peak (n : Nat) : List Op → Nat
  | [] => 0
  | .recv _ _ _ :: xs => max (live n xs).length (peak (n+1) xs)
  | _ :: xs => peak n xs

def valid (l : Layout) (xs : List Op) : Bool :=
  l.safe 0 xs && l.width == peak 0 xs

private theorem fits_length {l : Layout} {indices : List Nat} (ok : l.fits indices) :
    indices.length ≤ l.width := by
  simp only [fits,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have sub : indices.map l.addr ⊆ List.range l.width :=
    fun _ i => List.mem_range.mpr (ok.1 _ i)
  simpa using ok.2.length_le_of_subset sub

/-- A competing assignment can relocate every rank after every receive. -/
def room (width n : Nat) : List Op → Prop
  | [] => True
  | .recv _ _ _ :: xs =>
    (∃ cells, (Layout.mk width cells).fits (live n xs)) ∧ room width (n+1) xs
  | _ :: xs => room width n xs

theorem enough {l : Layout} {xs : List Op} {n : Nat} (ok : l.safe n xs) :
    room l.width n xs := by
  induction xs generalizing n with
  | nil => trivial
  | cons a xs ih =>
    cases a <;> simp only [safe,room,Bool.and_eq_true] at ok ⊢
    all_goals try exact ih ok
    exact ⟨⟨l.cells,ok.1.1⟩,ih ok.2⟩

theorem lower_bound {width n : Nat} {xs : List Op} (ok : room width n xs) :
    peak n xs ≤ width := by
  induction xs generalizing n with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    cases a <;> simp only [room,peak] at ok ⊢
    all_goals try exact ih ok
    obtain ⟨⟨_,fits⟩,tail⟩ := ok
    exact Nat.max_le.mpr ⟨fits_length fits,ih tail⟩

/-- A fixed layout attains the lower bound even against relocation. -/
theorem optimal {l : Layout} {xs : List Op} {width : Nat} (ok : l.valid xs)
    (alt : room width 0 xs) : l.width ≤ width := by
  rw [eq_of_beq (Bool.and_eq_true_iff.mp ok).2]
  exact lower_bound alt

/-- The count n is a property of an address in the program. Only the bank
    and the position are stored by the generated machine. -/
structure Machine where
  rest : List Op
  n : Nat
  bank : List Nat

def initial (l : Layout) (p : Interface) : Machine :=
  ⟨p.code, 0, List.replicate l.width 0⟩

def store (l : Layout) (bank : List Nat) (n v : Nat) :=
  if l.addr n < l.width then bank.set (l.addr n) v else bank

def step (l : Layout) (m : Machine) (r : Reply) : Option Machine := do
  let a :: xs := m.rest | none
  guard (calls a = 1)
  if !r.1 then return m
  match a with
  | .recv _ size _ =>
    let some v := r.2 | none
    guard (v < size)
    return ⟨xs,m.n+1,l.store m.bank m.n v⟩
  | _ => return {m with rest := xs}

def play (l : Layout) : Machine → List Reply → Option Machine
  | m, [] => some m
  | m, r :: rs => (l.step m r).bind fun x => l.play x rs

structure Represents (l : Layout) (d : Direct) (m : Machine) : Prop where
  rest : m.rest = d.rest
  count : m.n = d.data.length
  size : m.bank.length = l.width
  safe : l.safe m.n m.rest
  agree : ∀ i, i < m.n → i ∈ m.rest.flatMap Op.inputs → m.bank[l.addr i]? = d.data[i]?

private theorem receive {l : Layout} {bank data : List Nat} {n : Nat} {xs : List Op}
    {schema size slot} (ok : l.safe n (.recv schema size slot :: xs))
    (count : n = data.length) (len : bank.length = l.width)
    (agree : ∀ i, i < n → i ∈ xs.flatMap Op.inputs → bank[l.addr i]? = data[i]?)
    (v : Nat) (i : Nat) (lt : i < n + 1) (need : i ∈ xs.flatMap Op.inputs) :
    (l.store bank n v)[l.addr i]? = (data ++ [v])[i]? := by
  simp only [safe, Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at ok
  by_cases h : n ∈ demand (n+1) xs
  · have inBank := ok.1.2.mpr h
    by_cases eq : n = i
    · subst i
      rw [store,ite_eq_left inBank,List.getElem?_set,
        List.getElem?_append_right (Nat.le_of_eq count.symm)]
      simp [len,inBank,Nat.sub_eq_zero_of_le (Nat.le_of_eq count)]
    · have older : i < n := by omega
      have mem : i ∈ survivors n xs :=
        List.mem_filter.mpr ⟨(demand_iff lt).mpr need,decide_eq_true older⟩
      have clean := ok.1.1
      simp only [fits, live, ite_eq_left h, List.map_cons, Bool.and_eq_true,
        decide_eq_true_eq,List.nodup_cons] at clean
      have distinct : l.addr n ≠ l.addr i := by
        intro e
        exact clean.2.1 (List.mem_map.mpr ⟨i,mem,e.symm⟩)
      rw [store, ite_eq_left inBank, List.getElem?_set_ne distinct,
        List.getElem?_append_left (by omega : i < data.length)]
      exact agree i older need
  · have older : i < n := by
      have : n ≠ i := by
        rintro rfl
        exact h ((demand_iff lt).mpr need)
      omega
    rw [store, ite_eq_right (mt ok.1.2.mp h),List.getElem?_append_left (by omega : i < data.length)]
    exact agree i older need

theorem step_exact {l : Layout} {d : Direct} {m : Machine} (rel : l.Represents d m)
    (r : Reply) : Option.Rel l.Represents (invoke d r) (l.step m r) := by
  obtain ⟨xs,data⟩ := d
  obtain ⟨ys,n,b⟩ := m
  obtain ⟨e,ct,len,ok,agree⟩ := rel
  dsimp only at e ct len ok agree
  subst xs
  cases ys with
  | nil => exact .none
  | cons a ys =>
    have tail : ∀ i, i < n → i ∈ ys.flatMap Op.inputs → b[l.addr i]? = data[i]? :=
      fun i hi h => agree i hi (List.mem_append_right _ h)
    obtain ⟨commit,v⟩ := r
    cases commit with
    | false =>
      by_cases h : calls a = 1
      · simp [invoke,step,guard,h]
        exact ⟨rfl,ct,len,ok,agree⟩
      · simp [invoke,step,guard,h]
        exact .none
    | true =>
      cases a <;> simp [invoke,step,guard,calls]
      case ret => exact .none
      case recv s size slot =>
        cases v with
        | none => exact .none
        | some v =>
          by_cases h : v < size
          · simp [h]
            refine ⟨rfl,by simp [ct],?_,(Bool.and_eq_true_iff.mp ok).2,
              receive ok ct len tail v⟩
            simp only [store]
            split <;> simp [len]
          · simp [h]
            exact .none
      all_goals exact ⟨rfl,ct,len,ok,tail⟩

theorem play_exact {l : Layout} {d : Direct} {m : Machine} (rel : l.Represents d m)
    (rs : List Reply) : Option.Rel l.Represents (execute d rs) (l.play m rs) := by
  induction rs generalizing d m with
  | nil => exact .some rel
  | cons r rs ih =>
    simp only [execute,play]
    have h := step_exact rel r
    generalize invoke d r = x, l.step m r = y at *
    cases h with
    | none => exact .none
    | some h => exact ih h

theorem replay {l : Layout} {p : Interface} {loans es d}
    (ok : l.valid p.code) (h : run loans (start p) es = some d) :
    ∃ m, l.play (l.initial p) (attempts es) = some m ∧ l.Represents (erase d) m := by
  have initial_rel : l.Represents (erase (start p)) (l.initial p) :=
    ⟨rfl,rfl,List.length_replicate,(Bool.and_eq_true_iff.mp ok).1,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have match_run := play_exact initial_rel (attempts es)
  rw [direct h] at match_run
  generalize l.play (l.initial p) (attempts es) = out at *
  cases match_run with
  | some h => exact ⟨_,rfl,h⟩

end Layout

/-- Count received operands by the static prefix. No counter for the
    number of original receives is needed at runtime. -/
theorem address {d e : Direct} {rs : List Reply} (h : execute d rs = some e) :
    ∃ before, d.rest = before ++ e.rest ∧ d.data.length + registers before = e.data.length := by
  induction rs generalizing d with
  | nil => cases h; exact ⟨[],rfl,Nat.add_zero _⟩
  | cons r rs ih =>
    simp only [execute,Option.bind_eq_some_iff] at h
    obtain ⟨next,one,more⟩ := h
    obtain ⟨before,rest,len⟩ := ih more
    obtain ⟨xs,data⟩ := d
    obtain ⟨commit,v⟩ := r
    cases xs with
    | nil => simp [invoke] at one
    | cons a xs =>
      cases commit with
      | false =>
        simp [invoke,bind,Option.bind_eq_some_iff] at one
        obtain ⟨_,rfl⟩ := one
        exact ⟨before,rest,len⟩
      | true =>
        refine ⟨a :: before,?_⟩
        cases a <;> cases v <;> simp [invoke,calls,bind,Option.bind_eq_some_iff] at one
        all_goals first | subst next | obtain ⟨_,rfl⟩ := one | obtain ⟨_,_,rfl⟩ := one
        all_goals
          refine ⟨congrArg (List.cons _) rest,?_⟩
          simp [registers,List.filter_cons,reads] at len ⊢
          omega

end Target
end Koto.Port
