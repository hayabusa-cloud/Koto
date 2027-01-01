import MovingScan

/-! Products preserve both observations. A unary map may drop one,
so admitting maps requires a separate sensitivity argument. -/
namespace Koto.MovingTerm
open MovingNeeds MovingScan
variable {A V W : Type}

inductive Term (A V : Type) : Type → Type 1 where
  | const {Z : Type} (v : Z) : Term A V Z
  | get (x : A) : Term A V V
  | both {X Y : Type} (x : Term A V X) (y : Term A V Y) : Term A V (X × Y)

def eval {W : Type} : Term A V W → (A → V) → W
  | .const v, _ => v
  | .get i, u => u i
  | .both x y, u => (eval x u,eval y u)

def inputs {W : Type} : Term A V W → List A
  | .const _ => []
  | .get i => [i]
  | .both x y => inputs x ++ inputs y

theorem supported (t : Term A V W) : Reads (eval t) (· ∈ inputs t) := by
  induction t with
  | const => exact fun _ _ _ => rfl
  | get i => exact fun _ _ h => h i (by simp [inputs])
  | both x y left right =>
    intro u v h
    exact Prod.ext (left u v fun i e => h i (List.mem_append_left _ e))
      (right u v fun i e => h i (List.mem_append_right _ e))

theorem sharp {v w : V} (ne : v ≠ w) (t : Term A V W) (a : A) :
    a ∈ inputs t ↔ Need (eval t) a := by
  classical
  induction t with
  | const x => exact ⟨fun e => (by cases e),necessary (supported _) a⟩
  | get i =>
    refine ⟨?_,necessary (supported _) a⟩
    intro e
    have eq : a = i := by simpa [inputs] using e
    subst i
    exact ⟨fun _ => v,fun j => if j = a then w else v,
      fun j diff => (ite_eq_right diff).symm,by simpa [eval] using ne⟩
  | both x y left right =>
    simp only [inputs,List.mem_append,left,right]
    exact (pair (eval x) (eval y) a).symm

theorem derive [DecidableEq A] {v w : V} (ne : v ≠ w)
    (t : A → Term A V W) (x : A) (xs pre : List A) :
    (∃ code, Realizes (fun a => eval (t a)) (sites x xs) pre code) ↔
      request (fun a => inputs (t a)) (sites x xs) ⊆ pre := by
  rw [(synthesize (fun a => eval (t a)) v
    (fun a => ⟨inputs (t a),supported (t a)⟩) x xs pre).1]
  have e := exactRequests (fun a => eval (t a)) (fun a => inputs (t a))
    (fun i => sharp ne (t i)) (sites x xs)
  exact ⟨fun h _ m => h _ ((e _).mp m),fun h a m => h ((e a).mpr m)⟩

/-! Hidden routes. A client may combine any number of local outputs
but all must use the same choice. The offers already contain the
permitted previews and the observations at each output. -/
variable {B : Type}
abbrev Menu (A B : Type) := (B → Grant A) → Prop

def permits (r : B → Grant A) (g : B → (A → V) → W) :=
  ∀ b, Reads (g b) (r b)

def admits (m : Menu A B) (g : B → (A → V) → W) :=
  ∃ r, m r ∧ permits r g

def covers (m n : Menu A B) :=
  ∀ r, m r → ∃ s, n s ∧ ∀ b a, r b a → s b a

def link (m : Menu A B) (g : B → (A → V) → W) : Menu A B :=
  fun r => m r ∧ permits r g

theorem extend {r s : B → Grant A} {g : B → (A → V) → W}
    (larger : ∀ b a, r b a → s b a) (h : permits r g) : permits s g :=
  fun b u v e => h b u v fun a m => e a (larger b a m)

theorem replacement {m n : Menu A B} (h : covers m n) (g : B → (A → V) → W) :
    admits m g → admits n g := by
  rintro ⟨r,ok,can⟩
  obtain ⟨s,good,more⟩ := h r ok
  exact ⟨s,good,extend more can⟩

theorem congruence {m n : Menu A B} (h : covers m n) (g : B → (A → V) → W) :
    covers (link m g) (link n g) := by
  rintro r ⟨ok,can⟩
  obtain ⟨s,good,more⟩ := h r ok
  exact ⟨s,⟨good,extend more can⟩,more⟩

theorem shared {Z : Type} (m : Menu A B) (g : B → (A → V) → W) (k : B → (A → V) → Z) :
    link (link m g) k = link m (fun b u => (g b u,k b u)) := by
  funext r
  apply propext
  constructor
  · rintro ⟨⟨ok,left⟩,right⟩
    exact ⟨ok,fun b u v e => Prod.ext (left b u v e) (right b u v e)⟩
  rintro ⟨ok,both⟩
  exact ⟨⟨ok,fun b u v e => congrArg Prod.fst (both b u v e)⟩,
    fun b u v e => congrArg Prod.snd (both b u v e)⟩

/-- One finite observation per output can force a *single* alternative
route to cover every grant together. No finiteness of the menus,
participants, world or value space is required. -/
theorem contextual {v w : V} (ne : v ≠ w) (m n : Menu A B)
    (finite : ∀ r, m r → ∀ b, ∃ xs : List A, ∀ i, i ∈ xs ↔ r b i) :
    covers m n ↔
      ∀ g : B → (A → V) → List V, (∀ b, Local (g b)) → admits m g → admits n g := by
  classical
  refine ⟨fun h g _ => replacement h g,?_⟩
  intro all r ok
  let xs := fun b => (finite r ok b).choose
  have atField (b i) : i ∈ xs b ↔ r b i := (finite r ok b).choose_spec i
  let see : B → (A → V) → List V := fun b u => (xs b).map u
  have small (b) : Reads (see b) (· ∈ xs b) :=
    fun _ _ eq => List.map_eq_map_iff.mpr eq
  have can : permits r see :=
    fun b u z eq => small b u z fun i h => eq i ((atField b i).mp h)
  obtain ⟨s,h,canSee⟩ := all see (fun b => ⟨_,small b⟩) ⟨r,ok,can⟩
  refine ⟨s,h,?_⟩
  intro b a has
  apply Classical.byContradiction
  intro miss
  have same := canSee b (fun _ => v) (fun i => if i = a then w else v)
    (fun i hi => (ite_eq_right (show i ≠ a from fun e => miss (e ▸ hi))).symm)
  have diff := List.map_eq_map_iff.mp same a ((atField b a).mpr has)
  exact ne (by simpa using diff)

def FiniteView (r : B → Grant A) :=
  ∀ b, ∃ xs : List A, ∀ i, i ∈ xs ↔ r b i

def approximates (m n : Menu A B) :=
  ∀ r, m r → ∀ q, FiniteView q → (∀ b a, q b a → r b a) →
    ∃ s, n s ∧ ∀ b a, q b a → s b a

theorem localReplacement {m n : Menu A B} (h : approximates m n)
    (g : B → (A → V) → W) (loc : ∀ b, Local (g b)) :
    admits m g → admits n g := by
  classical
  rintro ⟨r,ok,can⟩
  let q := fun b => Need (g b)
  have fin : FiniteView q := by
    intro b
    obtain ⟨xs,read⟩ := loc b
    refine ⟨xs.filter (fun i => decide (q b i)),?_⟩
    intro i
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun need => ⟨necessary read i need,need⟩⟩
  obtain ⟨s,good,more⟩ := h r ok q fin (fun b => necessary (can b))
  exact ⟨s,good,fun b => (principal (loc b) _).mpr (more b)⟩

/-- Finite local clients of every result type induce the same
preorder as local Boolean tests. Grants and menus may be infinite. -/
theorem oneBit {v w : V} (ne : v ≠ w) (m n : Menu A B) :
    approximates m n ↔
      ∀ g : B → (A → V) → Bool, (∀ b, Local (g b)) → admits m g → admits n g := by
  classical
  refine ⟨fun h => localReplacement h,?_⟩
  intro all r ok q fin sub
  let test : B → (A → V) → Bool := fun b u => decide (∀ i, q b i → u i = v)
  have read (b) : Reads (test b) (q b) := by
    intro u z h
    have same : (∀ i, q b i → u i = v) ↔ ∀ i, q b i → z i = v :=
      ⟨fun e i m => (h i m).symm.trans (e i m),fun e i m => (h i m).trans (e i m)⟩
    simp only [test,decide_eq_decide]
    exact same
  have small (b) : Local (test b) := by
    obtain ⟨xs,h⟩ := fin b
    exact ⟨xs,fun _ _ e => read b _ _ fun i m => e i ((h i).mpr m)⟩
  obtain ⟨s,h,see⟩ := all test small ⟨r,ok,extend sub read⟩
  refine ⟨s,h,?_⟩
  intro b a has
  apply Classical.byContradiction
  intro miss
  have same := see b (fun _ => v) (fun i => if i = a then w else v)
    (fun i hi => (ite_eq_right (show i ≠ a from fun e => miss (e ▸ hi))).symm)
  have bad : ∀ i, q b i → (if i = a then w else v) = v := by
    apply of_decide_eq_true
    exact same.symm.trans (by simp [test])
  exact ne.symm (by simpa using bad a has)

theorem separate (r : B → Grant A) (alts : List (B → Grant A))
    (bad : ∀ s ∈ alts, ¬ ∀ b a, r b a → s b a) :
    ∃ xs : List (B × A), xs.length ≤ alts.length ∧
      (∀ z ∈ xs, r z.1 z.2) ∧ ∀ s ∈ alts, ∃ z ∈ xs, ¬ s z.1 z.2 := by
  classical
  induction alts with
  | nil => exact ⟨[],by simp⟩
  | cons s ss ih =>
    obtain ⟨xs,n,inR,apart⟩ := ih (fun t m => bad t (.tail _ m))
    have gap := bad s (.head _)
    simp only [Classical.not_forall] at gap
    obtain ⟨b,a,yes,no⟩ := gap
    refine ⟨(b,a)::xs,Nat.succ_le_succ n,?_,?_⟩
    · intro z h
      rcases List.mem_cons.mp h with rfl|m
      · exact yes
      exact inR z m
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,.head _,no⟩
    obtain ⟨z,h,d⟩ := apart t m
    exact ⟨z,.tail _ h,d⟩

theorem finiteAlternatives (m n : Menu A B) (alts : List (B → Grant A))
    (exactMenu : ∀ s, s ∈ alts ↔ n s) :
    approximates m n ↔ covers m n := by
  classical
  constructor
  · intro app r ok
    apply Classical.byContradiction
    intro no
    obtain ⟨xs,_,inR,apart⟩ := separate r alts fun s h more =>
      no ⟨s,(exactMenu s).mp h,more⟩
    let q (b : B) (a : A) := (b,a) ∈ xs
    have fin : FiniteView q := by
      intro b
      refine ⟨(xs.map Prod.snd).filter fun a => decide (q b a),?_⟩
      intro i
      simp only [List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun h => ⟨List.mem_map.mpr ⟨(b,i),h,rfl⟩,h⟩⟩
    obtain ⟨s,mem,more⟩ := app r ok q fin (fun b a h => inR (b,a) h)
    obtain ⟨z,h,d⟩ := apart s ((exactMenu s).mpr mem)
    exact d (more z.1 z.2 h)
  intro h r ok q _ sub
  obtain ⟨s,mem,more⟩ := h r ok
  exact ⟨s,mem,fun b a e => more b a (sub b a e)⟩

theorem strict (b : B) (inf : ∀ xs : List A, ∃ a, a ∉ xs) :
    let m : Menu A B := fun _ => True
    let n : Menu A B := FiniteView
    approximates m n ∧ ¬ covers m n := by
  refine ⟨fun _ _ q fin _ => ⟨q,fin,fun _ _ h => h⟩,?_⟩
  intro h
  obtain ⟨s,fin,all⟩ := h (fun _ _ => True) trivial
  obtain ⟨xs,e⟩ := fin b
  obtain ⟨a,miss⟩ := inf xs
  exact miss ((e a).mpr (all b a trivial))

end Koto.MovingTerm
