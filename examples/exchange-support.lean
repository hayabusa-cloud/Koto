import Proof.Audit

/-! A set of legal rosters may correlate positions. A cut used without
a guard must preserve legality for any two partners. Under that test
the response rows need only range over partners that can occur. -/
namespace Koto.ExchangeSupport
open ReportExchange ReportKernel
variable {I X Y R : Type} {p : List (Mask I)} {W : (I → X) → Prop}

def Closed (W : (I → X) → Prop) (m : Mask I) :=
  ∀ x y, W x → W y → W (mix m x y)

def Legal (W : (I → X) → Prop) (p : List (Mask I)) :=
  ∀ m ∈ p, Closed W m

private def equal [DecidableEq X] (sites : Domain I) : DecidableEq (I → X) :=
  fun x y =>
    if e : sites.elems.map x = sites.elems.map y then
      isTrue (funext fun i => List.map_inj_left.mp e i (sites.covers i))
    else
      isFalse fun h => e (by rw [h])

/-- Keep precisely the unconditional cuts among the supplied candidates. -/
def choose [DecidableEq X] (sites : Domain I) (worlds : List (I → X)) (cuts : List (Mask I)) :=
  letI : DecidableEq (I → X) := equal sites
  cuts.filter fun m => worlds.all fun x => worlds.all fun y => decide (mix m x y ∈ worlds)

theorem choose_iff [DecidableEq X] (sites : Domain I) (worlds : List (I → X)) (m : Mask I) :
    m ∈ choose sites worlds p ↔ m ∈ p ∧ Closed (fun x => x ∈ worlds) m := by
  simp only [choose,List.mem_filter,List.all_eq_true,decide_eq_true_eq,Closed]
  grind

def Valid (W : (I → X) → Prop) : Test p X → Prop
  | .hole => True
  | .left _ _ z t | .right _ _ z t => W z ∧ Valid W t

private theorem stays (hp : Legal W p) (t : Test p X) (ok : Valid W t)
    {x} (hx : W x) : W (t.run x) := by
  induction t with
  | hole => exact hx
  | left m h z t ih => exact hp m h _ _ (ih ok.2) ok.1
  | right m h z t ih => exact hp m h _ _ ok.1 (ih ok.2)

private theorem allowed (i : I) {z} (hz : W z) (ms : List (Mask I)) (sub : ms ⊆ p) :
    Valid W (isolate i z ms sub) := by
  induction ms with
  | nil => exact True.intro
  | cons m ms ih =>
    simp only [isolate]
    split <;> exact ⟨hz,ih _⟩

theorem whole_cell (hp : Legal W p) (i : I) : Closed W (cell p i) := by
  intro x y hx hy
  have h := stays hp _ (allowed i hy p (List.Subset.refl _)) hx
  rwa [isolate_run] at h

private theorem inside (p : List (Mask I)) (i : I) : cell p i i = true :=
  (cell_iff i i).mpr (fun _ _ => rfl)

/-- Compare legal coordinates jointly within each cell. -/
def Matches (W : (I → X) → Prop) (p : List (Mask I)) (x : I → X) :=
  ∀ i, ∃ y, W y ∧ ∀ j, cell p i j = true → x j = y j

theorem product_iff (sites : Domain I) (inh : ∃ x, W x) :
    Legal W p ↔ ∀ x, Matches W p x → W x := by
  constructor
  · intro hp x h
    have build (l : List I) : ∃ y, W y ∧ ∀ j ∈ l, x j = y j := by
      induction l with
      | nil =>
        obtain ⟨y,hy⟩ := inh
        exact ⟨y,hy,by simp⟩
      | cons i l ih =>
        obtain ⟨y,hy,e⟩ := ih
        obtain ⟨z,hz,f⟩ := h i
        refine ⟨_,whole_cell hp i _ _ hz hy,?_⟩
        intro j hj
        by_cases hit : cell p i j = true
        · simpa [mix,hit] using f j hit
        · have mem := (List.mem_cons.mp hj).resolve_left (by rintro rfl; exact hit (inside p _))
          simpa [mix,hit] using e j mem
    obtain ⟨y,hy,e⟩ := build sites.elems
    rwa [show x = y from funext fun i => e i (sites.covers i)]
  · intro cover m hm x y hx hy
    apply cover
    intro i
    refine ⟨if m i then x else y,by split <;> assumption,?_⟩
    intro j hj
    have same := (cell_iff i j).mp hj m hm
    cases e : m i <;> simp [mix,← same,e]

private theorem same_cell {i j : I} (e : cell p i j = true) : cell p i = cell p j := by
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [cell_iff,cell_iff]
  exact ⟨fun h m hm => ((cell_iff i j).mp e m hm).symm.trans (h m hm),
         fun h m hm => ((cell_iff i j).mp e m hm).trans (h m hm)⟩

/-- A proof device. Give all members of one cell a common donor. -/
private noncomputable def rep (p : List (Mask I)) (i : I) : I :=
  Classical.choose (show ∃ j, cell p i j = true from ⟨i,inside p i⟩)

private theorem shared {i j : I} (e : cell p i j = true) : rep p i = rep p j := by
  unfold rep
  have h := same_cell e
  congr 1
  rw [h]

private theorem rep_mem (p : List (Mask I)) (i : I) : cell p i (rep p i) = true :=
  Classical.choose_spec (show ∃ j, cell p i j = true from ⟨i,inside p i⟩)

private noncomputable def assemble (p : List (Mask I)) (g : I → Subtype W) : I → X :=
  fun j => (g (rep p j)).val j

private theorem assembly (sites : Domain I) (hp : Legal W p) (inh : ∃ x, W x)
    (g : I → Subtype W) : W (assemble p g) := by
  apply (product_iff sites inh).mp hp
  intro i
  exact ⟨_,(g (rep p i)).property,fun j hj => by simp [assemble,shared hj]⟩

private theorem patch (i : I) (g : I → Subtype W) (x : Subtype W) :
    assemble p (mix (cell p i) (fun _ => x) g) = mix (cell p i) x.val (assemble p g) := by
  funext j
  have e : cell p i j = cell p i (rep p j) := by
    apply Bool.eq_iff_iff.mpr
    rw [cell_iff,cell_iff]
    exact ⟨fun h m hm => (h m hm).trans ((cell_iff j _).mp (rep_mem p j) m hm),
      fun h m hm => (h m hm).trans ((cell_iff j _).mp (rep_mem p j) m hm).symm⟩
  cases hj : cell p i (rep p j) <;> simp [assemble,mix,e,hj]

variable (f : (I → X) → Y)

def Agree (W : (I → X) → Prop) (p : List (Mask I)) (x y : I → X) :=
  ∀ i z, W z → profile f p x i z = profile f p y i z

private theorem current (sites : Domain I) (hp : Legal W p) {x y} (hx : W x) (hy : W y)
    (e : Agree f W p x y) : f x = f y := by
  let lifted (g : I → Subtype W) := f (assemble p g)
  let a : I → Subtype W := fun _ => ⟨x,hx⟩
  let b : I → Subtype W := fun _ => ⟨y,hy⟩
  have agree : profile lifted p a = profile lifted p b := by
    funext i g
    unfold profile lifted a b
    rw [patch,patch]
    exact e i _ (assembly sites hp ⟨x,hx⟩ g)
  exact determines lifted agree

theorem rows_iff (sites : Domain I) (hp : Legal W p) {x y} (hx : W x) (hy : W y) :
    Agree f W p x y ↔ ∀ t : Test p X, Valid W t → f (t.run x) = f (t.run y) := by
  constructor
  · intro e t ok
    apply current f sites hp (stays hp t ok hx) (stays hp t ok hy)
    induction t with
    | hole => exact e
    | left m h z t ih | right m h z t ih =>
      intro i r hr
      have prev := ih ok.2 i r hr
      cases ht : m i <;> simp [Test.run,ReportExchange.select f h,mix,ht,prev]
  · intro h i z hz
    have e := h _ (allowed i hz p (List.Subset.refl _))
    rwa [isolate_run,isolate_run] at e

theorem bounded (sites : Domain I) (hp : Legal W p) {x y} (hx : W x) (hy : W y) :
    (∀ t : Test p X, Valid W t → f (t.run x) = f (t.run y)) ↔
      ∀ t : Test p X, Valid W t → t.depth ≤ p.length → f (t.run x) = f (t.run y) := by
  refine ⟨fun h t ok _ => h t ok,fun h => (rows_iff f sites hp hx hy).mp ?_⟩
  intro i z hz
  have e := h _ (allowed i hz p (List.Subset.refl _)) (by simp [isolate_depth])
  rwa [isolate_run,isolate_run] at e

/-- Check a proposed report using just the supplied legal inputs.
Check legality separately, once per proposed cut. -/
def check [DecidableEq Y] [DecidableEq R] (sites : Domain I) (worlds : List (I → X))
    (p : List (Mask I)) (save : (I → X) → R) : Bool :=
  worlds.all fun x => worlds.all fun y => decide (save x = save y) == false ||
    sites.elems.all fun i => worlds.all fun z => decide (profile f p x i z = profile f p y i z)

theorem check_iff [DecidableEq Y] [DecidableEq R] (sites : Domain I)
    (worlds : List (I → X)) (hp : Legal (fun x => x ∈ worlds) p) (save : (I → X) → R) :
    check f sites worlds p save = true ↔ ∀ x ∈ worlds, ∀ y ∈ worlds, save x = save y →
      ∀ t : Test p X, Valid (fun z => z ∈ worlds) t → f (t.run x) = f (t.run y) := by
  simp only [check,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_false_iff_not,decide_eq_true_eq]
  constructor
  · intro h x hx y hy eq
    exact (rows_iff f sites hp hx hy).mp fun i => (h x hx y hy).resolve_left (fun k => k eq) i (sites.covers i)
  · intro h x hx y hy
    by_cases eq : save x = save y
    · exact .inr fun i _ => (rows_iff f sites hp hx hy).mpr (h x hx y hy eq) i
    · exact .inl eq

/- A row can have any representation that identifies equality on the
legal domain. The implementation sees only the stored labels. -/
variable {K : Type}

def Names (W : (I → X) → Prop) (p : List (Mask I)) (label : (I → X) → I → R) :=
  ∀ x y i, W x → W y →
    (label x i = label y i ↔ ∀ z, W z → profile f p x i z = profile f p y i z)

theorem rows_name (worlds : List (I → X)) :
    Names f (fun x => x ∈ worlds) p (fun x i => worlds.map (profile f p x i)) := by
  intro x y i _ _
  exact List.map_inj_left

private theorem run_legal (hp : Legal W p) (tree : Plan p K) (rooms : K → I → X)
    (ok : ∀ k, W (rooms k)) : W (tree.eval rooms) := by
  induction tree with
  | leaf k => exact ok k
  | exchange m h _ _ l r => exact hp m h _ _ l r

def compile (tree : Plan p K) (outputs : List I) :=
  outputs.map fun i => (tree.origin i,i)

def load (store : K → I → R) : List (K × I) → List R × Nat
  | [] => ([],0)
  | (k,i) :: rest =>
    let (values,cost) := load store rest
    (store k i :: values,cost+1)

/-- Each requested label is read once. No intermediate roster is constructed. -/
theorem direct_reads (hp : Legal W p) (tree : Plan p K) (rooms : K → I → X)
    (ok : ∀ k, W (rooms k)) {label : (I → X) → I → R} (code : Names f W p label)
    (outputs : List I) :
    load (fun k => label (rooms k)) (compile tree outputs) =
      (outputs.map (label (tree.eval rooms)),outputs.length) := by
  have origin (i : I) : label (tree.eval rooms) i = label (rooms (tree.origin i)) i := by
    apply (code _ _ _ (run_legal hp tree rooms ok) (ok _)).mpr
    intro z _
    induction tree with
    | leaf => rfl
    | exchange m h _ _ l r =>
      cases e : m i <;> simp [Plan.eval,ReportExchange.select f h,Plan.origin,mix,e,l,r]
  induction outputs with
  | nil => rfl
  | cons i rest ih =>
    simp only [compile,List.map_cons,load] at *
    rw [ih,origin,List.length_cons]

/- The first two positions describe the same exclusive reservation.
Exactly one may be true. The third is a separate ready signal. -/
namespace Ticket

def positions : Domain (Fin 3) := ⟨[0,1,2],by decide⟩

def room (left ready : Bool) : Fin 3 → Bool :=
  fun i => if i = 0 then left else if i = 1 then !left else ready

def rooms := [room false false,room false true,room true false,room true true]

def pair : Mask (Fin 3) := fun i => decide (i ≠ 2)
def splitOne : Mask (Fin 3) := fun i => decide (i = 0)
def play (x : Fin 3 → Bool) := x 0 && x 2

theorem conflict :
    (mix splitOne (room true false) (room false true)) 0 = true ∧
    (mix splitOne (room true false) (room false true)) 1 = true ∧
    (choose positions rooms [splitOne,pair]).map (fun m => positions.elems.map m) = [[true,true,false]] := by
  decide

theorem distinguish :
    check play positions rooms [pair] play = false ∧
    check play positions rooms [pair] (fun x => (x 0,x 2)) = true := by decide

end Ticket

#koto_audit direct_reads
#koto_audit rows_name
#koto_audit Ticket.conflict
#koto_audit Ticket.distinguish
#koto_audit check_iff
#koto_audit choose_iff
#koto_audit whole_cell
#koto_audit product_iff
#koto_audit rows_iff
#koto_audit bounded

end Koto.ExchangeSupport
