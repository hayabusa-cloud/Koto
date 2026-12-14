import Proof.RoleGrowthLive
import Proof.Phase

/-! Exact message counts for live review. For a commuting schedule, the
    next period distinguishes any two phases with different futures.
    The sender only needs the reply count modulo the first return. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Growth
open Koto.OpenHandler.Discard Koto.OpenHandler.Discard.Recursive
open Cycle (requests Adequate)

def shift (u : List α) : Nat → List α
  | 0 => u
  | k+1 => shift (u.tail ++ u.take 1) k

theorem shift_add (u : List α) (i j : Nat) :
    shift u (i+j) = shift (shift u i) j := by
  induction i generalizing u with
  | zero => simp [shift]
  | succ i ih => simp only [Nat.succ_add,shift,ih]

private theorem turn (x y : List α) : shift (x++y) x.length = y++x := by
  induction x generalizing y with
  | nil => simp [shift]
  | cons a x ih =>
    simp only [List.cons_append,List.length_cons,shift,List.tail_cons,List.take_succ_cons,
      List.take_zero,List.append_assoc]
    rw [ih]
    simp

theorem lap (u : List α) : shift u u.length = u := by simpa using turn u []

theorem shift_length (u : List α) (k : Nat) : (shift u k).length = u.length := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => rw [shift,ih]; cases u <;> simp

def reads (u w : List α) := ∃ k, w <+: copies u k

private theorem carry (u v : List α) (k : Nat) :
    v ++ copies (u++v) k = copies (v++u) k ++ v := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies,copies,← List.append_assoc,ih]; simp [List.append_assoc]

private theorem resume_prefix (u v w : List α) :
    reads (u++v) (u++w) ↔ reads (v++u) w := by
  constructor
  · rintro ⟨k,h⟩
    have ext : u ++ w <+: copies (u++v) (k+1) := h.trans (List.prefix_append _ _)
    rw [copies_front,List.append_assoc,List.prefix_append_right_inj,carry] at ext
    exact ⟨k+1,ext.trans (by rw [copies,← List.append_assoc]; exact List.prefix_append _ _)⟩
  · rintro ⟨k,h⟩
    refine ⟨k+1,?_⟩
    rw [copies_front,List.append_assoc,List.prefix_append_right_inj,carry]
    exact h.trans (List.prefix_append _ _)

private theorem next (u : List α) (h : reads u (a::x)) : ∃ v, u = a::v := by
  obtain ⟨k,h⟩ := h
  have ext : a::x <+: copies u (k+1) := h.trans (List.prefix_append _ _)
  rw [copies_front] at ext
  cases u with
  | nil =>
    have no : copies ([] : List α) k = [] := by induction k <;> simp_all [copies]
    simp [no] at h
  | cons b v => exact ⟨v,by rw [(List.cons_prefix_cons.mp ext).1]⟩

theorem reads_after (u : List α) (h : reads u x) (w : List α) :
    reads u (x++w) ↔ reads (shift u x.length) w := by
  induction x generalizing u with
  | nil => simp [shift]
  | cons a x ih =>
    obtain ⟨v,rfl⟩ := next u h
    simp only [List.length_cons,shift,List.tail_cons,List.take_succ_cons,List.take_zero]
    exact (resume_prefix [a] v (x++w)).trans (ih _ ((resume_prefix [a] v x).mp h))

theorem whole (u : List α) : reads u u := ⟨1,by simp [copies]⟩

theorem reads_at (h : reads u w) (i : Nat) (hi : i < w.length) :
    w[i]? = (shift u i)[0]? := by
  induction w generalizing u i with
  | nil => simp at hi
  | cons a w ih =>
    obtain ⟨v,rfl⟩ := next u h
    cases i with
    | zero => rfl
    | succ i => exact ih ((resume_prefix [a] v w).mp h) i (Nat.lt_of_succ_lt_succ hi)

theorem identifies (h : reads u w) (eq : w.length = u.length) : w = u := by
  obtain ⟨k,p⟩ := h
  have ext : w <+: copies u (k+1) := p.trans (List.prefix_append _ _)
  rw [copies_front] at ext
  rcases List.prefix_or_prefix_of_prefix ext (List.prefix_append u _) with a|b
  · exact a.eq_of_length_le (by omega)
  · exact (b.eq_of_length_le (by omega)).symm

variable (g : Growth (Fin n)) (name : Fin n → α)
  (h : (g.map name).commutes)

include h in
theorem future (p : Residual n g.program) (w : List α) (b : Boundary) :
    (requests p.remaining name).cut w b ↔ b = .pending ∧
      reads (shift (g.map name).period p.word.length) w := by
  have ok := (g.live name p [] .pending).mp ⟨[],_,_,.stop,rfl,by simp⟩
  rw [List.append_nil] at ok
  rw [g.live,period_exact _ h]
  change (b = .pending ∧ reads (g.map name).period (p.word.map name ++ w)) ↔ _
  rw [reads_after _ ((period_exact _ h _).mp ok.2),List.length_map]

include h in
private theorem distinguish (p q : Residual n g.program) :
    requests p.remaining name = requests q.remaining name ↔
    shift (g.map name).period p.word.length = shift (g.map name).period q.word.length := by
  constructor
  · intro same
    have issued := (g.future name h p _ .pending).mpr ⟨rfl,whole _⟩
    rw [same,g.future name h] at issued
    exact identifies issued.2 (by rw [shift_length,shift_length])
  · intro eq
    suffices (requests p.remaining name).cut = (requests q.remaining name).cut from
      congrArg (Source.mk True) this
    funext w b
    apply propext
    rw [g.future name h,g.future name h,eq]

/-- Stop at the first positive rotation preserving the whole word. -/
private def seek [DecidableEq α] (u : List α) : Nat → Nat → Nat
  | 0, i => i
  | k+1, i => if u.drop i ++ u.take i = u then i else seek u k (i+1)

private theorem fast (u : List α) {i : Nat} (le : i ≤ u.length) :
    shift u i = u.drop i ++ u.take i := by
  have t := turn (u.take i) (u.drop i)
  rwa [List.take_append_drop,List.length_take,Nat.min_eq_left le] at t

variable [DecidableEq α]

/-- Number of distinct phases in the repetition of a single word.
    The silent word has one phase and needs no bits on the wire. -/
def width (u : List α) := seek u (u.length-1) 1

private theorem scan (u : List α) (k i : Nat) (bound : i + k = u.length) :
    i ≤ seek u k i ∧ seek u k i ≤ u.length ∧ shift u (seek u k i) = u ∧
    ∀ j, i ≤ j → shift u j = u → seek u k i ≤ j := by
  induction k generalizing i with
  | zero =>
    simp only [seek]
    exact ⟨Nat.le_refl _,by omega,by rw [show i = u.length by omega,lap],fun _ h _ => h⟩
  | succ k ih =>
    rw [seek,← fast u (show i ≤ u.length by omega)]
    split
    next yes => exact ⟨Nat.le_refl _,by omega,yes,fun _ h _ => h⟩
    next no =>
      obtain ⟨lo,hi,ok,least⟩ := ih (i+1) (by omega)
      refine ⟨by omega,hi,ok,?_⟩
      intro j ge good
      have ne : j ≠ i := fun eq => no (eq ▸ good)
      exact least j (by omega) good

theorem width_spec (u : List α) :
    0 < width u ∧ width u ≤ u.length+1 ∧ shift u (width u) = u ∧
    ∀ j, 0 < j → shift u j = u → width u ≤ j := by
  cases u with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,rfl,fun _ h _ => h⟩
  | cons a v =>
    have ⟨pos,hi,ok,least⟩ := scan (a::v) v.length 1 (by simp [Nat.add_comm])
    exact ⟨pos,Nat.le.step hi,ok,least⟩

private theorem move (u : List α) (k : Nat) : shift u (k % width u) = shift u k := by
  have ⟨_,_,same,_⟩ := width_spec u
  have repeatable (m : Nat) : shift u (width u * m) = u := by
    induction m with
    | zero => simp [shift]
    | succ m ih => rw [Nat.mul_succ,shift_add,ih,same]
  conv => rhs; rw [← Nat.mod_add_div k (width u),Nat.add_comm,shift_add,repeatable]

private theorem apart (u : List α) (i j : Fin (width u)) (lt : i < j)
    (eq : shift u i.val = shift u j.val) : False := by
  change i.val < j.val at lt
  have bound : i.val ≤ u.length := by have := (width_spec u).2.1; omega
  have same : shift u (j.val - i.val) = u := by
    have z := congrArg (fun r => shift r (u.length - i.val)) eq
    rw [← shift_add,← shift_add,Nat.add_sub_of_le bound,lap,
      show j.val + (u.length - i.val) = u.length + (j.val - i.val) by omega,
      shift_add,lap] at z
    exact z.symm
  have := (width_spec u).2.2.2 _ (by omega) same
  omega

theorem shift_iff (u : List α) (i j : Nat) :
    shift u i = shift u j ↔ i % width u = j % width u := by
  rw [← move u i,← move u j]
  let idx (k : Nat) : Fin (width u) := ⟨k % width u,Nat.mod_lt k (width_spec u).1⟩
  constructor
  · intro eq
    rcases Nat.lt_trichotomy (idx i).val (idx j).val with lt|same|gt
    · exact False.elim (apart u (idx _) (idx _) lt eq)
    · exact same
    · exact False.elim (apart u (idx _) (idx _) gt eq.symm)
  · intro eq
    rw [eq]

include h in
/-- For commuting words the least report is a phase. The equality
    characterizes all legal identifications of reached source states. -/
theorem phase_iff (p q : Residual n g.program) :
    requests p.remaining name = requests q.remaining name ↔
    p.word.length % width (g.map name).period = q.word.length % width (g.map name).period := by
  rw [g.distinguish name h,shift_iff]

/-- The schedule is indexed by reply count, with zero recording that
    no two ages can be identified. -/
def modulus (plan : Growth α) :=
  if plan.commutes then width plan.period else 0

private theorem divisor (p : Growth α) (k : Nat) :
    p.modulus ∣ k ↔ k = 0 ∨ (p.commutes ∧ shift p.period k = p.period) := by
  by_cases z : k = 0
  · simp [z]
  by_cases c : p.commutes
  · simp only [modulus,c,↓reduceIte,z,false_or,true_and]
    exact (Nat.dvd_iff_mod_eq_zero.trans (by rw [← Nat.zero_mod (width p.period),← shift_iff,shift]))
  · simp [modulus,c,z]

omit [DecidableEq α] in
private theorem mapped_shift (f : α → β) (u : List α) (i : Nat) :
    shift (u.map f) i = (shift u i).map f := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih => rw [shift,shift,←List.map_tail,←List.map_take,←List.map_append,ih]

omit [DecidableEq α] in
private theorem columns (xs ys : List (α × β)) :
    xs = ys ↔ xs.map Prod.fst = ys.map Prod.fst ∧ xs.map Prod.snd = ys.map Prod.snd := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq,Prod.ext_iff,ih]
      exact and_and_and_comm

/-- Observing the pair of labels at each request requires exactly the
    history needed for a later choice of either complete installation. -/
theorem paired_modulus [DecidableEq β] (p : Growth (α × β)) :
    p.modulus = Nat.lcm (p.map Prod.fst).modulus (p.map Prod.snd).modulus := by
  have eq (k : Nat) :
      p.modulus ∣ k ↔ (p.map Prod.fst).modulus ∣ k ∧ (p.map Prod.snd).modulus ∣ k := by
    rw [divisor,divisor,divisor]
    by_cases z : k = 0
    · simp [z]
    simp only [z,false_or,commutes,period,map,← List.map_append,mapped_shift]
    rw [columns (p.increment ++ p.finish),columns (shift _ _)]
    exact and_and_and_comm
  exact Nat.dvd_antisymm ((eq _).mpr ⟨Nat.dvd_lcm_left ..,Nat.dvd_lcm_right ..⟩)
    (Nat.lcm_dvd ((eq _).mp (Nat.dvd_refl _)).1 ((eq _).mp (Nat.dvd_refl _)).2)

def alphabet (k : Nat) : Option Nat := if k = 0 then none else some k

def reports (plan : Growth α) := alphabet plan.modulus

theorem silent (empty : g.period = []) : (g.map name).modulus = 1 := by
  obtain ⟨u,v⟩ := List.append_eq_nil_iff.mp empty
  simp [modulus,map,commutes,period,u,v]
  rfl

variable {R : α → Type}

/-- One criterion covers both finite phases and the exact count. -/
theorem required (reply : ∀ a, R a) (send : Residual n g.program → M) :
    Adequate name R send ↔ ∀ p q, send p = send q →
      p.word.length % (g.map name).modulus = q.word.length % (g.map name).modulus := by
  rw [report_iff reply]
  unfold modulus
  split
  next same => simp only [g.phase_iff name same]
  next ne =>
    have exactAge := g.age_exact name reply ne
    simp only [requests_iff reply] at exactAge
    simp only [exactAge,Nat.mod_zero]

/-- Lift the minimum supplement from ages to arbitrary encoders of
    reachable source residuals. A silent body has only its initial age. -/
theorem lift_budget (a b m : Nat) (silent : g.period = [] → b = 1) :
    (∃ msg : Residual n g.program → Fin m, ∀ p q,
      (p.word.length % a,msg p) = (q.word.length % a,msg q) →
        p.word.length % b = q.word.length % b) ↔
    (∃ k, alphabet (Phase.extra a b) = some k ∧ k ≤ m) := by
  have arith : (∃ send : Nat → Fin m, Phase.Sufficient a b send) ↔
      ∃ k, alphabet (Phase.extra a b) = some k ∧ k ≤ m := by
    rw [Phase.extra_iff]
    cases Phase.extra a b <;> simp [alphabet]
  rw [← arith]
  constructor
  · rintro ⟨msg,ok⟩
    by_cases empty : g.period = []
    · exact ⟨fun _ => msg (g.atRound 0),fun _ _ _ => by simp [silent empty,Nat.mod_one]⟩
    let cut i := Classical.choose (g.at_age empty i)
    have count (i) : (cut i).word.length = i := Classical.choose_spec (g.at_age empty i)
    refine ⟨fun i => msg (cut i),?_⟩
    intro i j same
    rw [← count i,← count j]
    apply ok
    rwa [count,count]
  · rintro ⟨send,ok⟩
    exact ⟨fun p => send p.word.length,fun p q => ok _ _⟩

theorem budget (b m : Nat) (silent : g.period = [] → b = 1) :
    (∃ msg : Residual n g.program → Fin m, ∀ p q,
      msg p = msg q → p.word.length % b = q.word.length % b) ↔
    ∃ k, alphabet b = some k ∧ k ≤ m := by
  simpa [Phase.extra,Nat.mod_one] using g.lift_budget 1 b m silent

def Fits (n : Nat) (e : Term) (name : Fin n → α) (R : α → Type) (m : Nat) : Prop :=
  ∃ send : Residual n e → Fin m, Adequate name R send

theorem fits_iff (reply : ∀ a, R a) (m : Nat) :
    Fits n g.program name R m ↔ ∃ d, (g.map name).reports = some d ∧ d ≤ m := by
  simp only [Fits,g.required name reply,reports]
  exact g.budget _ m (g.silent name)

/-- Keep an existing phase field and add a second field. The second
    encoder may inspect the entire source residual before compression. -/
def Supplements (n : Nat) (e : Term) (name : Fin n → α) (R : α → Type) (a m : Nat) :=
  ∃ send : Residual n e → Fin m, Adequate name R fun p => (p.word.length % a,send p)

theorem supplement_iff (reply : ∀ a, R a) (a m : Nat) :
    Supplements n g.program name R a m ↔
    ∃ k, alphabet (Phase.extra a (g.map name).modulus) = some k ∧ k ≤ m := by
  simp only [Supplements,g.required name reply]
  exact g.lift_budget a _ m (g.silent name)

/-- Once all other history is gone, exactly these switches can recover
    the target schedule at every source cut. -/
theorem convert_iff (reply : ∀ a, R a) (a : Nat) :
    (Adequate name R (fun p : Residual n g.program => p.word.length % a)) ↔
    (g.map name).modulus ∣ a := by
  rw [g.required name reply]
  constructor
  · intro ok
    by_cases silent : g.period = []
    · rw [g.silent name silent]; exact Nat.one_dvd _
    obtain ⟨p,hp⟩ := g.at_age silent a
    obtain ⟨q,hq⟩ := g.at_age silent 0
    have phase := ok p q (by rw [hp,hq,Nat.mod_self,Nat.zero_mod])
    rw [hp,hq,Nat.zero_mod] at phase
    exact Nat.dvd_of_mod_eq_zero phase
  · intro div p q eq
    simpa only [Nat.mod_mod_of_dvd _ div] using congrArg (· % (g.map name).modulus) eq

variable (old : Fin n → β) [DecidableEq β] {S : β → Type}

/-- The receiver can decide which binding and test to install after the
    single message was fixed. Each binding can have its own reply types. -/
theorem joint_required (prior : ∀ a, S a) (reply : ∀ a, R a)
    (send : Residual n g.program → M) :
    Adequate old S send ∧ Adequate name R send ↔
    ∀ p q, send p = send q → p.word.length % Nat.lcm (g.map old).modulus (g.map name).modulus =
      q.word.length % Nat.lcm (g.map old).modulus (g.map name).modulus := by
  simp only [g.required old prior,g.required name reply,Phase.joint]
  exact ⟨fun ⟨x,y⟩ p q eq => ⟨x p q eq,y p q eq⟩,
    fun ok => ⟨fun p q eq => (ok p q eq).1,fun p q eq => (ok p q eq).2⟩⟩

theorem joint_iff (prior : ∀ a, S a) (reply : ∀ a, R a) (m : Nat) :
    (∃ send : Residual n g.program → Fin m, Adequate old S send ∧ Adequate name R send) ↔
    ∃ k, alphabet (Nat.lcm (g.map old).modulus (g.map name).modulus) = some k ∧ k ≤ m := by
  simp only [g.joint_required name old prior reply]
  exact g.budget _ m fun silent => by rw [g.silent old silent,g.silent name silent,Nat.lcm_one_left]

end Koto.RecursiveFunctions.Usage.Roles.Growth
