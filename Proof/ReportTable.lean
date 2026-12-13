import Proof.ReportKernel

/-! Two independent publishers. A request can be selected after the reports
have been sent. Only the installer learns which decision to make. -/
namespace Koto.ReportTable
open ReportKernel

variable {C X : Type} (f : C → X → X → Bool)

def task : Task Bool X (C × X × X) C Bool :=
  ⟨fun w i => if i then w.2.2 else w.2.1, Prod.fst, fun w d => d = f w.1 w.2.1 w.2.2⟩

def empty : Kernel Bool X := fun _ _ _ => True

def response (right : Bool) (x : X) (c : C) (y : X) :=
  if right then f c y x else f c x y

/-- A universal quantifier over the other input is essential. -/
theorem principal : Least (task f) empty (ker (response f)) := by
  refine ⟨valid_ker _, fun _ _ _ _ => trivial, ?_, ?_⟩
  · rintro ⟨c,x,y⟩
    refine ⟨f c x y,?_⟩
    rintro ⟨d,u,v⟩ eq same
    change c = d at eq
    subst d
    exact (congrFun (congrFun (same false) c) y).trans (congrFun (congrFun (same true) c) u)
  · intro s valid _ works i a b ab
    have equal (c x y u v) (l : s false x u) (r : s true y v) : f c x y = f c u v := by
      obtain ⟨d,hd⟩ := works (c,x,y)
      exact (hd (c,x,y) rfl (fun j => (valid j).refl _)).symm.trans
        (hd (c,u,v) rfl (by rintro (_|_) <;> assumption))
    funext c z
    cases i
    · exact equal c a z b z ab ((valid true).refl _)
    · exact equal c z a z b ((valid false).refl _) ab

variable (cs : List C) (xs : List X)

abbrev Row := List (List Bool)

def row (i : Bool) (x : X) : Row :=
  cs.map fun c => xs.map (response f i x c)

def classes (i : Bool) := (xs.map (row f cs xs i)).eraseDups

def label (i : Bool) (x : X) : Nat :=
  (classes f cs xs i).idxOf (row f cs xs i x)

private theorem at_label (i : Bool) {x} (hx : x ∈ xs) :
    (classes f cs xs i)[label f cs xs i x]? = some (row f cs xs i x) := by
  have mem : row f cs xs i x ∈ classes f cs xs i :=
    List.mem_eraseDups.mpr (List.mem_map_of_mem hx)
  have h := List.idxOf_lt_length_of_mem mem
  exact (List.getElem?_eq_getElem h).trans (congrArg some (List.getElem_idxOf h))

private theorem same_row {i a b} (eq : row f cs xs i a = row f cs xs i b)
    {c x} (hc : c ∈ cs) (hx : x ∈ xs) : response f i a c x = response f i b c x :=
  List.map_inj_left.mp (List.map_inj_left.mp eq c hc) x hx

/-- Every correct pair of independent encoders distinguishes all distinct
emitted labels, even if it uses different alphabets or numbering. -/
theorem least (hc : ∀ c, c ∈ cs) (hx : ∀ x, x ∈ xs) :
    Least (task f) empty (ker (label f cs xs)) := by
  have eq : ker (label f cs xs) = ker (response f) := by
    funext i a b
    apply propext
    constructor
    · intro h
      have left := at_label f cs xs i (hx a)
      unfold ker at h
      rw [h, at_label f cs xs i (hx b)] at left
      funext c z
      exact same_row f cs xs (Option.some.inj left.symm) (hc c) (hx z)
    · intro h
      unfold ker at *
      unfold label row
      rw [h]
  rw [eq]
  exact principal f

/-- Moving both publishers independently requires enough history to use
either with every new counterpart. The two conditions quantify over fresh
partners, not just the other party in the saved room. -/
def Reusable {Y : Type} (saved : X → X → Y) : Prop :=
  ∀ a b x y, saved a b = saved x y → ∀ c z, f c a z = f c x z ∧ f c z b = f c z y

theorem split_iff {Y : Type} (saved : X → X → Y) (hc : ∀ c, c ∈ cs) (hx : ∀ x, x ∈ xs) :
    (∃ move : Y → Nat × Nat, ∀ a b,
      move (saved a b) = (label f cs xs false a, label f cs xs true b)) ↔ Reusable f saved := by
  classical
  let pair := fun a b => (label f cs xs false a, label f cs xs true b)
  constructor
  · rintro ⟨move,h⟩ a b x y eq c z
    have labels : pair a b = pair x y := (h a b).symm.trans ((congrArg move eq).trans (h x y))
    have refines := (principal f).2.2.2 _ (valid_ker _) (fun _ _ _ _ => trivial)
      (least f cs xs hc hx).2.2.1
    exact ⟨congrFun (congrFun (refines false a x (congrArg Prod.fst labels)) c) z,
      congrFun (congrFun (refines true b y (congrArg Prod.snd labels)) c) z⟩
  · intro reuse
    have constant (a b x y) (eq : saved a b = saved x y) : pair a b = pair x y := by
      have refines := (least f cs xs hc hx).2.2.2 _ (valid_ker _) (fun _ _ _ _ => trivial)
        (principal f).2.2.1
      exact Prod.ext (refines false a x (by funext c z; exact (reuse a b x y eq c z).1))
        (refines true b y (by funext c z; exact (reuse a b x y eq c z).2))
    let pre := fun t => ∃ p : X × X, saved p.1 p.2 = t
    refine ⟨fun t => if h : pre t then pair h.choose.1 h.choose.2 else (0,0), fun a b => ?_⟩
    have here : pre (saved a b) := ⟨(a,b),rfl⟩
    exact (dite_eq_left here).trans (constant _ _ _ _ here.choose_spec)

variable [Inhabited X]

private def representative (i : Bool) (r : Row) :=
  (xs.find? fun x => row f cs xs i x == r).getD default

private theorem represents (i : Bool) {x} (hx : x ∈ xs) :
    let y := representative f cs xs i (row f cs xs i x)
    y ∈ xs ∧ row f cs xs i y = row f cs xs i x := by
  dsimp only
  unfold representative
  cases found : xs.find? (fun y => row f cs xs i y == row f cs xs i x) with
  | none => exact False.elim (List.find?_eq_none.mp found x hx (beq_self_eq_true _))
  | some y =>
    have h := List.find?_some found
    exact ⟨List.mem_of_find?_eq_some found,eq_of_beq h⟩

/-- The emitted artifact contains no predicates, endpoint programs or
histories. The decision array is indexed by request, left and right. -/
structure Code where
  left : Array Nat
  right : Array Nat
  answers : Array (Array (Array Bool))

def lower : Code where
  left := (xs.map (label f cs xs false)).toArray
  right := (xs.map (label f cs xs true)).toArray
  answers := (cs.map fun c => ((classes f cs xs false).map fun l =>
    ((classes f cs xs true).map fun r =>
      f c (representative f cs xs false l) (representative f cs xs true r)).toArray).toArray).toArray

/-- One local indexed read per site and a three-index decision lookup.
Only the two labels cross publisher boundaries. The indices record the
direct table accesses without requiring a runtime trace. -/
structure Runs (code : Code) (c a b i j : Nat) (d : Bool) : Prop where
  left : code.left[a]? = some i
  right : code.right[b]? = some j
  decision : (do
    let mode ← code.answers[c]?
    let line ← mode[i]?
    line[j]?) = some d

theorem zero_overhead {c a b k x y} (request : cs[k]? = some c)
    (left : xs[a]? = some x) (right : xs[b]? = some y) :
    Runs (lower f cs xs) k a b (label f cs xs false x) (label f cs xs true y) (f c x y) := by
  have hx := List.mem_of_getElem? left
  have hy := List.mem_of_getElem? right
  have hc := List.mem_of_getElem? request
  have eq : f c (representative f cs xs false (row f cs xs false x))
      (representative f cs xs true (row f cs xs true y)) = f c x y := by
    have l := represents f cs xs false hx
    have r := represents f cs xs true hy
    exact (same_row f cs xs l.2 hc r.1).trans (same_row f cs xs r.2 hc hx)
  constructor
  · simp [lower,left]
  · simp [lower,right]
  · simp [lower,request,at_label f cs xs false hx,at_label f cs xs true hy,eq]

end Koto.ReportTable
