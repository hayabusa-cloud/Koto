import Proof.Vane

/-! Independent claims on one-shot occurrences. A voter's interval may
contain tentative requests and lag the decisions of other owners. -/
namespace Koto.Tiller
open Vane (Set Sub)
variable {E S : Type}

structure Span (E : Type) where
  lo : Set E
  hi : Set E

def add (u : Set E) (i : E) : Set E := fun j => j = i ∨ u j
def request (w : Span E) (i : E) : Span E := ⟨w.lo, add w.hi i⟩
def pay (w : Span E) (i : E) : Span E := ⟨add w.lo i,w.hi⟩
def cancel (w : Span E) (i : E) : Span E := ⟨w.lo,fun j => j ≠ i ∧ w.hi j⟩
def Live (w : Span E) (i : E) := w.hi i ∧ ¬w.lo i

def Covers (scope : Set E) (c w : Span E) :=
  (∀ i, scope i → c.lo i → w.lo i) ∧ (∀ i, scope i → w.hi i → c.hi i)

structure Port (E : Type) where
  sees : Set E
  test : Span E → Prop
  narrow : ∀ c w, Covers sees c w → test c → test w

abbrev Plan (S E : Type) := S → Port E
abbrev Cache (S E : Type) := S → Span E

def Allows (p : Plan S E) (w : Span E) := ∀ s, (p s).test w
def Sound (p : Plan S E) (w : Span E) (c : Cache S E) :=
  Sub w.lo w.hi ∧ ∀ s, Covers (p s).sees (c s) w ∧ (p s).test (c s)

variable {w v t : Span E} {i : E} {p q : Plan S E} {c d : Cache S E}

theorem current (h : Sound p w c) : Allows p w :=
  fun s => (p s).narrow _ _ (h.2 s).1 (h.2 s).2

def ready (p : Plan S E) (c : Cache S E) (i : E) :=
  ∀ s, (p s).sees i → (c s).hi i

theorem claim (h : Sound p w c) (a : ready p c i) : Sound p (request w i) c := by
  refine ⟨fun j m => .inr (h.1 j m),fun s => ⟨⟨(h.2 s).1.1,?_⟩,(h.2 s).2⟩⟩
  rintro j z (rfl|m)
  · exact a s z
  exact (h.2 s).1.2 j z m

def Shrink (w v : Span E) := Sub w.lo v.lo ∧ Sub v.hi w.hi

theorem retained (h : Sound p w c) (a : Shrink w v) (k : Sub v.lo v.hi) :
    Sound p v c :=
  ⟨k,fun s => ⟨⟨fun j z m => a.1 j ((h.2 s).1.1 j z m),
    fun j z m => (h.2 s).1.2 j z (a.2 j m)⟩,(h.2 s).2⟩⟩

theorem discharge (h : Sound p w c) (m : Live w i) :
    Sound p (pay w i) c ∧ Sound p (cancel w i) c :=
  ⟨retained h ⟨fun _ => Or.inr,fun _ => id⟩
    (fun j a => a.elim (fun e => e.symm ▸ m.1) (h.1 j)),
   retained h ⟨fun _ => id,fun _ a => a.2⟩
    (fun j a => ⟨fun e => m.2 (e ▸ a),h.1 j a⟩)⟩

variable [DecidableEq S]

def write {A : Type} (f : S → A) (s : S) (a : A) (j : S) := if j = s then a else f j

/-- The logical owner of an active claim decides once. A concrete
carrier must fence stale votes and serialize each local slot update. -/
inductive Step : Plan S E → Span E → Cache S E → Plan S E → Span E → Cache S E → Prop
  | vote {p : Plan S E} {w : Span E} {c : Cache S E} {s : S} {i : E} : (p s).test (request (c s) i) →
      Step p w c p w (write c s (request (c s) i))
  | pin {p : Plan S E} {w : Span E} {c : Cache S E} {i : E} : ¬w.hi i → ready p c i → Step p w c p (request w i) c
  | commit {p : Plan S E} {w : Span E} {c : Cache S E} {i : E} : Live w i → Step p w c p (pay w i) c
  | drop {p : Plan S E} {w : Span E} {c : Cache S E} {i : E} : Live w i → Step p w c p (cancel w i) c
  | install {p : Plan S E} {w : Span E} {c : Cache S E} {s : S} (r : Port E) (t : Span E) :
      Covers r.sees t w → r.test t → Step p w c (write p s r) w (write c s t)

theorem step (h : Sound p w c) (e : Step p w c q v d) : Sound q v d := by
  cases e with
  | pin _ a => exact claim h a
  | commit m => exact (discharge h m).1
  | drop m => exact (discharge h m).2
  | @vote s i ok =>
    refine ⟨h.1,fun j => ?_⟩
    by_cases eq : j = s
    · subst j
      simp only [write,ite_true]
      exact ⟨⟨(h.2 s).1.1,fun i a b => .inr ((h.2 s).1.2 i a b)⟩,ok⟩
    simpa [write,eq] using h.2 j
  | @install s r t inc ok =>
    refine ⟨h.1,fun j => ?_⟩
    by_cases eq : j = s
    · subst j
      simpa [write] using And.intro inc ok
    simpa [write,eq] using h.2 j

inductive Run (p : Plan S E) (w : Span E) (c : Cache S E) :
    Plan S E → Span E → Cache S E → Prop
  | refl : Run p w c p w c
  | snoc {q v d r z b} : Run p w c q v d → Step q v d r z b → Run p w c r z b

theorem invariant (h : Sound p w c) (r : Run p w c q v d) : Sound q v d := by
  induction r with
  | refl => exact h
  | snoc _ e ih => exact step ih e

/-- Only private work. In particular this excludes secretly changing
the contract or dropping a competitor to make an admission succeed. -/
inductive Collect (p : Plan S E) (w : Span E) (c : Cache S E) : Cache S E → Prop
  | nil : Collect p w c c
  | next {b d} : Collect p w c b → Step p w b p w d → Collect p w c d

theorem collected (r : Collect p w c d) : Run p w c p w d := by
  induction r with
  | nil => exact .refl
  | next _ e ih => exact .snoc ih e

/-- Each voter may first learn exact local bounds from the current
owners. Tentative votes at other sites are left alone. -/
theorem gather (h : Sound p w c) (ok : Allows p (request w i)) (ss : List S) :
    ∃ d, Collect p w c d ∧ ∀ s ∈ ss, (d s).hi i := by
  induction ss with
  | nil => exact ⟨_,.nil,by simp⟩
  | cons s ss ih =>
    obtain ⟨b,r,y⟩ := ih
    have eq : write p s (p s) = p := by
      funext j
      by_cases e : j = s <;> simp [write,e]
    have ret := Step.install (p := p) (c := b) (w := w) (s := s) (p s) w
      ⟨fun _ _ => id,fun _ _ => id⟩ (current h s)
    rw [eq] at ret
    have vote : (p s).test (request (write b s w s) i) := by simpa [write] using ok s
    refine ⟨_,.next (.next r ret) (.vote (s := s) vote),?_⟩
    intro j m
    by_cases e : j = s
    · subst j
      simp [write,request,add]
    simpa [write,e] using y j ((List.mem_cons.mp m).resolve_left e)

/-- Exact availability under delivery of a finite request's local
refreshes. There can still be infinitely many unrelated sites. -/
theorem possible (h : Sound p w c) (ss : List S) (cover : ∀ s, (p s).sees i → s ∈ ss) :
    Allows p (request w i) ↔ ∃ d, Collect p w c d ∧ ready p d i := by
  constructor
  · intro ok
    obtain ⟨d,r,a⟩ := gather h ok ss
    exact ⟨_,r,fun s m => a s (cover s m)⟩
  rintro ⟨_,r,a⟩
  exact current (claim (invariant h (collected r)) a)

inductive Switch (p : Plan S E) (w : Span E) (c : Cache S E) : Plan S E → Cache S E → Prop
  | nil : Switch p w c p c
  | next {r b a d} : Switch p w c r b → Step r w b a w d → Switch p w c a d

theorem preserved (r : Switch p w c q d) : Run p w c q w d := by
  induction r with
  | nil => exact .refl
  | next _ e ih => exact .snoc ih e

/-- Only decisions and withdrawals may cross this snapshot without
further coordination. No new claims outside the saved upper bound. -/
theorem migrate (h : Sound p w c) (snap : Sound q t d) (cut : Shrink t w) (ss : List S) :
    ∃ r b, Switch p w c r b ∧ ∀ s, r s = if s ∈ ss then q s else p s := by
  have good := retained snap cut h.1
  induction ss with
  | nil => exact ⟨_,_,.nil,by simp⟩
  | cons s ss ih =>
    obtain ⟨r,b,run,y⟩ := ih
    refine ⟨_,_,.next run (.install (s := s) (q s) (d s) (good.2 s).1 (good.2 s).2),?_⟩
    intro j
    by_cases e : j = s
    · simp [write,e]
    simp [write,e,y]

theorem replacement (h : Sound p w c) (ss : List S) (all : ∀ s, s ∈ ss) :
    (∃ b, Switch p w c q b) ↔ Allows q w := by
  constructor
  · exact fun ⟨_,r⟩ => current (invariant h (preserved r))
  intro ok
  have snap : Sound q w (fun _ => w) :=
    ⟨h.1,fun s => ⟨⟨fun _ _ => id,fun _ _ => id⟩,ok s⟩⟩
  obtain ⟨r,b,run,y⟩ := migrate h snap ⟨fun _ => id,fun _ => id⟩ ss
  have eq : r = q := funext fun s => by simpa [all s] using y s
  exact ⟨_,eq ▸ run⟩

namespace Word
open Vane.Word (bits)
variable {n : Nat}

abbrev Bank (n : Nat) := BitVec n × BitVec n

def span (b : Bank n) : Span (Fin n) := ⟨bits b.1,bits b.2⟩

/-- A pending head needs an already present positive witness or a
negative witness that cannot yet be made present. -/
structure Rule (n : Nat) where
  heads : BitVec n
  yes : BitVec n
  no : BitVec n

def Clear (r : Rule n) (w : Span (Fin n)) :=
  ∀ i, bits r.heads i → Live w i → Vane.meet w.lo (bits r.yes) ∨ ¬Sub (bits r.no) w.hi

theorem shrinking {r : Rule n} {w v : Span (Fin n)} (a : Shrink w v) (ok : Clear r w) :
    Clear r v := by
  intro i head m
  rcases ok i head ⟨a.2 _ m.1,fun h => m.2 (a.1 _ h)⟩ with ⟨j,b,y⟩|no
  · exact .inl ⟨_,a.1 _ b,y⟩
  exact .inr fun t => no fun j y => a.2 j (t j y)

def pending (b : Bank n) := b.2 &&& ~~~b.1
def test (b : Bank n) (r : Rule n) :=
  (pending b &&& r.heads == 0) || (b.1 &&& r.yes != 0) || (b.2 &&& r.no != r.no)

theorem intersects (x y : BitVec n) :
    (x &&& y != 0) = true ↔ Vane.meet (bits x) (bits y) := by
  rw [bne_iff_ne]
  constructor
  · intro ne
    apply Classical.byContradiction
    intro no
    apply ne
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have h : ¬(x[i] = true ∧ y[i] = true) := fun m => no ⟨⟨i,hi⟩,m⟩
    cases a : x[i] <;> cases b : y[i] <;> simp_all
  rintro ⟨i,a,b⟩ eq
  have h := congrArg (fun t : BitVec n => t[i.val]) eq
  simp only [bits] at a b
  simp [a,b] at h

theorem contains (x y : BitVec n) : x &&& y = y ↔ Sub (bits y) (bits x) := by
  constructor
  · intro h i m
    have a := congrArg (fun t : BitVec n => t[i.val]) h
    simp only [bits] at *
    simpa [m] using a
  intro h
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have a := h ⟨i,hi⟩
  simp only [bits] at a
  cases eq : y[i] <;> simp_all

theorem clear (b : Bank n) (r : Rule n) :
    test b r = true ↔ Clear r (span b) := by
  have key (i : Fin n) : bits (pending b) i ↔ Live (span b) i := by
    simp [bits,pending,Live,span]
  have lack : (pending b &&& r.heads == 0) = true ↔
      ¬Vane.meet (bits (pending b)) (bits r.heads) := by
    rw [← intersects]
    simp
  rw [test,Bool.or_eq_true,Bool.or_eq_true,lack,intersects,bne_iff_ne,Ne,contains]
  constructor
  · rintro ((none|yes)|no) i hd live
    · exact (none ⟨_,(key i).mpr live,hd⟩).elim
    · exact .inl yes
    exact .inr no
  intro ok
  by_cases a : Vane.meet (bits (pending b)) (bits r.heads)
  · obtain ⟨i,h,d⟩ := a
    exact (ok i d ((key i).mp h)).imp Or.inr id
  exact .inl (.inl a)

inductive Cmd (n : Nat)
  | offer (i : Fin n)
  | commit (i : Fin n)
  | drop (i : Fin n)

def bit (i : Fin n) := BitVec.twoPow n i.val
def widen (b : Bank n) (i : Fin n) : Bank n := (b.1,b.2 ||| bit i)
def settle (b : Bank n) (i : Fin n) : Bank n := (b.1 ||| bit i,b.2)
def retract (b : Bank n) (i : Fin n) : Bank n := (b.1,b.2 &&& ~~~bit i)

theorem transitions (b : Bank n) (i : Fin n) :
    span (widen b i) = request (span b) i ∧
    span (settle b i) = pay (span b) i ∧ span (retract b i) = cancel (span b) i := by
  have up (x : BitVec n) : bits (x ||| bit i) = add (bits x) i := by
    funext j
    simp [bit,bits,add,Fin.ext_iff,or_comm]
  have down : bits (b.2 &&& ~~~bit i) = fun j => j ≠ i ∧ bits b.2 j := by
    funext j
    simp [bit,bits,Fin.ext_iff,and_comm]
  simp only [span,widen,settle,retract,up,down,request,pay,cancel,and_self]

/-- The trace records just the tested immediates, in evaluation order.
Each constructor is one mask operation with its comparison. -/
inductive Probe (n : Nat)
  | dormant (m : BitVec n)
  | present (m : BitVec n)
  | absent (m : BitVec n)
  deriving DecidableEq

abbrev Program (n : Nat) := List (BitVec n × BitVec n × BitVec n)

def emit (rs : List (Rule n)) : Program n := rs.map fun r => (r.heads,r.yes,r.no)

def run (b : Bank n) (held : BitVec n) : Program n → Bool × List (Probe n)
  | [] => (true,[])
  | (h,y,z)::ps =>
    if held &&& h == 0 then
      let t := run b held ps
      (t.1,.dormant h :: t.2)
    else if b.1 &&& y != 0 then
      let t := run b held ps
      (t.1,.dormant h :: .present y :: t.2)
    else if b.2 &&& z != z then
      let t := run b held ps
      (t.1,.dormant h :: .present y :: .absent z :: t.2)
    else (false,[.dormant h,.present y,.absent z])

def direct (b : Bank n) : List (Rule n) → List (Probe n)
  | [] => []
  | r::rs => .dormant r.heads ::
      (if pending b &&& r.heads == 0 then [] else
       .present r.yes :: (if b.1 &&& r.yes != 0 then [] else [.absent r.no])) ++
      (if test b r then direct b rs else [])

theorem specialize (b : Bank n) (rs : List (Rule n)) :
    run b (pending b) (emit rs) = (rs.all (test b),direct b rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [show emit (r::rs) = (r.heads,r.yes,r.no)::emit rs from rfl,run,direct,List.all_cons]
    simp only [test,ih]
    by_cases h : pending b &&& r.heads = 0 <;>
      by_cases x : b.1 &&& r.yes = 0 <;> by_cases y : b.2 &&& r.no = r.no <;>
        simp_all

/-- A command is tagged by the already decoded control operation.
The issuer proves freshness or retirement. -/
def execute (ps : Program n) (b : Bank n) : Cmd n → Bank n × Nat
  | .offer i =>
    let t := widen b i
    let a := run t (pending t) ps
    (if a.1 then t else b, 3 + 2*a.2.length)
  | .commit i => (settle b i,1)
  | .drop i => (retract b i,2)

theorem offer (rs : List (Rule n)) (b : Bank n) (i : Fin n) :
    let ok := ∀ r ∈ rs, Clear r (request (span b) i)
    let out := execute (emit rs) b (.offer i)
    (ok → span out.1 = request (span b) i) ∧ (¬ok → out.1 = b) ∧
    out.2 = 3 + 2 * (direct (widen b i) rs).length := by
  have spec : (run (widen b i) (pending (widen b i)) (emit rs)).1 = true ↔
      ∀ r ∈ rs, Clear r (request (span b) i) := by
    rw [specialize]
    simp only [List.all_eq_true,clear,(transitions b i).1]
  dsimp only
  refine ⟨fun ok => ?_,fun no => ?_,?_⟩
  · simp only [execute,ite_eq_left (spec.mpr ok)]
    exact (transitions b i).1
  · simp only [execute,ite_eq_right (mt spec.mp no)]
  simp only [execute,specialize]

theorem retirement (ps : Program n) (b : Bank n) (i : Fin n) :
    (span (execute ps b (.commit i)).1 = pay (span b) i ∧ (execute ps b (.commit i)).2 = 1) ∧
    (span (execute ps b (.drop i)).1 = cancel (span b) i ∧ (execute ps b (.drop i)).2 = 2) :=
  ⟨⟨(transitions b i).2.1,rfl⟩,⟨(transitions b i).2.2,rfl⟩⟩

end Word

end Koto.Tiller
