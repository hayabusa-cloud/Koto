import Proof.Berth

/-! Persistent local permissions. A label tells each destination
which prior position supplies its new occupant. No finite alphabet,
state enumeration, reachability oracle or decidable permission relation
is needed for the language results. -/
namespace Koto.Roam

abbrev Rules (A : Type) := A → A → Prop
abbrev Source (A M : Type) := M → A → A

variable {A M N H : Type} {δ : Source A M} {P Q : Rules A}
  {u v : List M} {m : M} {x y : A}

def Home (P : Rules A) := ∀ i, P i i

def shift (P : Rules A) (f : A → A) : Rules A := fun i => P (f i)

/-- Read a resulting position back to its original occupant. -/
def origin (δ : Source A M) : List M → A → A
  | [] => id
  | m::ms => δ m ∘ origin δ ms

def residual (δ : Source A M) (P : Rules A) (u : List M) := shift P (origin δ u)

/-- Check the initial and every subsequent shared placement. -/
def Can (δ : Source A M) (P : Rules A) (u : List M) :=
  ∀ l t, u = l ++ t → Home (residual δ P l)

/-- An original occupant x can reach position y after some legal history. -/
def View (δ : Source A M) (P : Rules A) : Rules A :=
  fun x y => ∃ u, Can δ P u ∧ origin δ u y = x

def Sub (P Q : Rules A) := ∀ x y, P x y → Q x y

theorem concat (δ : Source A M) (u v : List M) :
    origin δ (u ++ v) = origin δ u ∘ origin δ v := by
  induction u with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append,origin,ih]; rfl

theorem derivative (δ : Source A M) (P : Rules A) (u v : List M) :
    residual δ P (u ++ v) = residual δ (residual δ P u) v := by
  rw [residual,concat];rfl

theorem earlier (ok : Can δ P (u ++ v)) : Can δ P u := by
  intro l t eq
  exact ok l (t ++ v) (by rw [eq,List.append_assoc])

theorem first (ok : Can δ P u) : Home P := ok [] u rfl

theorem last (ok : Can δ P u) : Home (residual δ P u) :=
  ok u [] (List.append_nil _).symm

theorem empty : Can δ P [] ↔ Home P := by
  refine ⟨first,?_⟩
  intro h l t eq
  rw [(List.append_eq_nil_iff.mp eq.symm).1]
  exact h

theorem more : Can δ P (u ++ v) ↔ Can δ P u ∧ Can δ (residual δ P u) v := by
  constructor
  · intro ok
    refine ⟨earlier ok,?_⟩
    intro l t eq
    rw [← derivative]
    exact ok (u ++ l) t (by rw [eq,List.append_assoc])
  rintro ⟨a,b⟩ l t eq
  rcases List.append_eq_append_iff.mp eq with ⟨z,e,d⟩|⟨z,e,_⟩
  · rw [e,derivative]
    exact b z t d
  exact a l z e

theorem cons : Can δ P (m::v) ↔ Home P ∧ Can δ (shift P (δ m)) v := by
  constructor
  · intro h
    exact ⟨first h,(more (u := [m])).mp h |>.2⟩
  rintro ⟨home,tail⟩ l t eq
  cases l with
  | nil => exact home
  | cons a l =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    exact tail l t rfl

theorem test : Can δ P [m] ↔ Home P ∧ Home (shift P (δ m)) := by
  rw [cons,empty]

theorem bound (hit : View δ P x y) : P x y := by
  obtain ⟨u,ok,rfl⟩ := hit
  exact last ok y

theorem original (home : Home P) : Home (View δ P) :=
  fun _ => ⟨[],empty.mpr home,rfl⟩

theorem coverage :
    (∀ u, Can δ P u → Can δ Q u) ↔ Sub (View δ P) Q := by
  constructor
  · rintro h x y ⟨u,ok,rfl⟩
    exact last (h u ok) y
  intro sub u ok l t eq i
  subst u
  exact sub _ i ⟨l,earlier ok,rfl⟩

theorem inclusion :
    (∀ u, Can δ P u → Can δ Q u) ↔ Sub (View δ P) (View δ Q) := by
  constructor
  · rintro h x y ⟨u,ok,e⟩
    exact ⟨u,h u ok,e⟩
  exact fun sub => coverage.mpr (fun i j e => bound (sub i j e))

theorem languages :
    View δ P = View δ Q ↔ ∀ u, Can δ P u ↔ Can δ Q u := by
  constructor
  · intro eq u
    exact ⟨inclusion.mpr (by rw [eq];exact fun _ _ h => h) u,
      inclusion.mpr (by rw [eq];exact fun _ _ h => h) u⟩
  intro same
  funext i j
  exact propext ⟨inclusion.mp (fun u => (same u).mp) i j,
    inclusion.mp (fun u => (same u).mpr) i j⟩

theorem normalize : Can δ (View δ P) u ↔ Can δ P u := by
  refine ⟨?_,coverage.mpr (fun _ _ e => e) u⟩
  intro h l t e i
  exact bound (x := origin δ l i) (P := P) (δ := δ) (h l t e i)

theorem idem : View δ (View δ P) = View δ P :=
  languages.mpr (fun _ => normalize)

def meet (P Q : Rules A) : Rules A := fun i j => P i j ∧ Q i j

theorem both : Can δ (meet P Q) u ↔ Can δ P u ∧ Can δ Q u :=
  ⟨fun h => ⟨fun l t e i => (h l t e i).1,fun l t e i => (h l t e i).2⟩,
    fun h l t e i => ⟨h.1 l t e i,h.2 l t e i⟩⟩

theorem link (δ : Source A M) (P Q : Rules A) :
    View δ (meet (View δ P) (View δ Q)) = View δ (meet P Q) := by
  apply languages.mpr
  intro u
  rw [both,both,normalize,normalize]

theorem restricted (δ : Source A M) (P : Rules A) (label : N → M) :
    View (δ ∘ label) (View δ P) = View (δ ∘ label) P := by
  have changeLabel : ∀ (w : List N) (R : Rules A),
      Can (δ ∘ label) R w ↔ Can δ R (w.map label) := by
    intro w
    induction w with
    | nil => intro R;rw [List.map_nil,empty,empty]
    | cons a w ih => intro R;rw [List.map_cons,cons,cons,ih];rfl
  apply languages.mpr
  intro w
  rw [changeLabel,changeLabel,normalize]

def Reversible (δ : Source A M) :=
  ∀ m, ∃ a, (∀ i, δ m (δ a i) = i) ∧ ∀ i, δ a (δ m i) = i

theorem forward (ok : Can δ P u) :
    Sub (View δ (residual δ P u)) (residual δ (View δ P) u) := by
  rintro i j ⟨v,h,rfl⟩
  exact ⟨u ++ v,more.mpr ⟨ok,h⟩,by rw [concat];rfl⟩

/-- Undoing a label is legal because the previous placement satisfied
its occupants. No new search is needed to update an exact summary. -/
theorem transport (rev : Reversible δ) (ok : Can δ P u) :
    View δ (residual δ P u) = residual δ (View δ P) u := by
  induction u generalizing P with
  | nil => rfl
  | cons m u ih =>
    obtain ⟨home,tail⟩ := cons.mp ok
    have one : View δ (shift P (δ m)) = shift (View δ P) (δ m) := by
      funext i j
      apply propext
      refine ⟨forward (δ := δ) (u := [m]) (test.mpr ⟨home,first tail⟩) i j,?_⟩
      obtain ⟨a,left,right⟩ := rev m
      have back : shift (shift P (δ m)) (δ a) = P := by
        funext k;simp [shift,left]
      rintro ⟨v,h,e⟩
      refine ⟨a::v,cons.mpr ⟨first tail,by rw [back];exact h⟩,?_⟩
      change δ a (origin δ v j) = i
      rw [e,right]
    change View δ (residual δ (shift P (δ m)) u) =
      residual δ (shift (View δ P) (δ m)) u
    rw [ih tail,one]

theorem future (rev : Reversible δ) (ok : Can δ P u) (moreOK : Can δ Q v) :
    residual δ (View δ P) u = residual δ (View δ Q) v ↔
      ∀ w, Can δ P (u ++ w) ↔ Can δ Q (v ++ w) := by
  rw [← transport rev ok,← transport rev moreOK,languages]
  simp only [more,ok,moreOK,true_and]

/-- A sufficient deterministic summary must distinguish all unequal
residual views. This also applies to messages at a private handoff. -/
theorem minimal (rev : Reversible δ) (encode : List M → H)
    (answer : H → List M → Prop)
    (exactAt : ∀ u, Can δ P u → ∀ w, answer (encode u) w ↔ Can δ P (u ++ w))
    (a : Can δ P u) (b : Can δ P v) (same : encode u = encode v) :
    residual δ (View δ P) u = residual δ (View δ P) v := by
  apply (future rev a b).mpr
  intro w
  rw [← exactAt u a w,← exactAt v b w,same]

/-- A receiver can already know some facts about a history. Code
equality need only separate distinguishable futures inside that fiber. -/
theorem handoff {B : Type} (rev : Reversible δ) (side : List M → B)
    (encode : List M → H) :
    (∃ answer : B → H → List M → Prop, ∀ u, Can δ P u → ∀ w,
      answer (side u) (encode u) w ↔ Can δ P (u ++ w)) ↔
    ∀ u v, Can δ P u → Can δ P v → side u = side v → encode u = encode v →
      residual δ (View δ P) u = residual δ (View δ P) v := by
  constructor
  · rintro ⟨answer,h⟩ u v a b s e
    apply (future rev a b).mpr
    intro w
    rw [← h u a w,← h v b w,s,e]
  intro sep
  refine ⟨fun b k w => ∃ v, Can δ P v ∧ side v = b ∧ encode v = k ∧ Can δ P (v ++ w),?_⟩
  intro u a w
  constructor
  · rintro ⟨v,b,s,e,ok⟩
    exact ((future rev b a).mp (sep v u b a s e) w).mp ok
  exact fun ok => ⟨u,a,rfl,rfl,ok⟩

/-- Under an unknown history the greatest uniformly admissible
continuation language uses intersection, before computing support. -/
def common {I : Type} (ps : I → Rules A) : Rules A := fun i j => ∀ k, ps k i j

theorem shared {I : Type} (ps : I → Rules A) :
    Can δ (common ps) v ↔ ∀ k, Can δ (ps k) v :=
  ⟨fun h k l t e i => h l t e i k,fun h l t e i k => h k l t e i⟩

theorem uncertain {I : Type} (rev : Reversible δ) (hist : I → List M)
    (all : ∀ k, Can δ P (hist k)) (v : List M) :
    Can δ (common (fun k => residual δ (View δ P) (hist k))) v ↔
      ∀ k, Can δ P (hist k ++ v) := by
  rw [shared]
  apply forall_congr'
  intro k
  rw [← transport rev (all k),normalize,more,and_iff_right (all k)]

/-- Updating the normalized view costs only the relabeling. -/
theorem authorize (ok : Can δ P u) (m : M) :
    Home (shift (residual δ (View δ P) u) (δ m)) ↔ Can δ P (u ++ [m]) := by
  have h := normalize.mpr ok
  have next : Can δ P (u ++ [m]) ↔ Can δ (View δ P) (u ++ [m]) := normalize.symm
  rw [next,more,test,and_iff_right h,and_iff_right (last h)]

/-! Future components can impose new placement constraints, keyed
by a public class of the original occupant. An observer of this kind
may veto the current placement, even with no further requests. -/
variable {C : Type}

/-- The conditional masks are indexed by the future prefix. They
may change arbitrarily, always subject to the initial permissions. -/
def Revised (δ : Source A M) (P : Rules A) (tag : A → C) (u : List M)
    (filter : List M → C → A → Prop) (w : List M) :=
  Can δ P (u ++ w) ∧ ∀ l t, w = l ++ t → ∀ i,
    filter l (tag (origin δ (u ++ l) i)) i

def memory (δ : Source A M) (P : Rules A) (tag : A → C) (u : List M) :=
  (residual δ (View δ P) u, tag ∘ origin δ u)

theorem revise (rev : Reversible δ) (ok : Can δ P u) (tag : A → C)
    (filter : List M → C → A → Prop) (w : List M) :
    Revised δ P tag u filter w ↔
      Can δ (memory δ P tag u).1 w ∧ ∀ l t, w = l ++ t → ∀ i,
        filter l ((memory δ P tag u).2 (origin δ l i)) i := by
  simp only [Revised,memory,more,ok,true_and,← transport rev ok,normalize,concat,Function.comp_apply]

/-- Exact contextual equivalence, allowing different initial contracts
and different class assignments at the two deployments. -/
theorem contextual (rev : Reversible δ) (a : Can δ P u) (b : Can δ Q v)
    (f g : A → C) :
    memory δ P f u = memory δ Q g v ↔
    ∀ filter w, Revised δ P f u filter w ↔ Revised δ Q g v filter w := by
  constructor
  · intro eq filter w
    rw [revise rev a,revise rev b,eq]
  intro same
  apply Prod.ext
  · apply (future rev a b).mpr
    intro w
    simpa [Revised] using same (fun _ _ _ => True) w
  funext i
  let matchRight := fun (_ : List M) c j => c = g (origin δ v j)
  have yes : Revised δ Q g v matchRight [] := by
    refine ⟨by simpa using b,?_⟩
    intro l t e j
    rw [(List.append_eq_nil_iff.mp e.symm).1,List.append_nil]
  have hit := ((same matchRight []).mpr yes).2 [] [] rfl i
  rw [List.append_nil] at hit
  exact hit

theorem revisedHandoff {B : Type} (rev : Reversible δ) (tag : A → C)
    (side : List M → B) (encode : List M → H) :
    (∃ answer : B → H → (List M → C → A → Prop) → List M → Prop,
      ∀ u, Can δ P u → ∀ filter w,
        answer (side u) (encode u) filter w ↔ Revised δ P tag u filter w) ↔
    ∀ u v, Can δ P u → Can δ P v → side u = side v → encode u = encode v →
      memory δ P tag u = memory δ P tag v := by
  constructor
  · rintro ⟨answer,h⟩ u v a b s e
    apply (contextual rev a b tag tag).mpr
    intro filter w
    rw [← h u a filter w,← h v b filter w,s,e]
  intro sep
  refine ⟨fun b k filter w => ∃ v, Can δ P v ∧ side v = b ∧ encode v = k ∧
    Revised δ P tag v filter w,?_⟩
  intro u a filter w
  constructor
  · rintro ⟨v,b,s,e,ok⟩
    exact ((contextual rev b a tag tag).mp (sep v u b a s e) filter w).mp ok
  exact fun ok => ⟨u,a,rfl,rfl,ok⟩

variable [DecidableEq A]

def swapAt (e : A × A) (i : A) : A :=
  if i = e.1 then e.2 else if i = e.2 then e.1 else i

theorem involution (e : A × A) (i : A) : swapAt e (swapAt e i) = i := by
  by_cases h : e.1 = e.2
  · by_cases k : i = e.2 <;> simp [swapAt,h,k]
  by_cases a : i = e.1
  · subst i;simp [swapAt,Ne.symm h]
  by_cases b : i = e.2
  · subst i;simp [swapAt,Ne.symm h]
  simp [swapAt,a,b]

theorem reversible : Reversible (swapAt (A := A)) :=
  fun e => ⟨e,involution e,involution e⟩

theorem swapTest (home : Home P) (e : A × A) :
    Home (shift P (swapAt e)) ↔ P e.1 e.2 ∧ P e.2 e.1 := by
  have a : swapAt e e.1 = e.2 := by simp [swapAt]
  have b : swapAt e e.2 = e.1 := by
    by_cases h : e.2 = e.1 <;> simp [swapAt,h]
  constructor
  · intro ok
    exact ⟨by simpa only [shift,b] using ok e.2,by simpa only [shift,a] using ok e.1⟩
  intro h i
  by_cases l : i = e.1
  · subst i;simpa only [shift,a] using h.2
  by_cases r : i = e.2
  · subst i;simpa only [shift,b] using h.1
  simpa [shift,swapAt,l,r] using home i

def Symmetric (P : Rules A) := ∀ i j, P i j → P j i

/-- Effective initial compilation for reciprocal local consent.
No transitivity is assumed. -/
theorem direct (home : Home P) (sym : Symmetric P) : View swapAt P = P := by
  funext i j
  apply propext
  refine ⟨bound,fun bit => ⟨[(i,j)],test.mpr ⟨home,
    (swapTest home _).mpr ⟨bit,sym _ _ bit⟩⟩,?_⟩⟩
  by_cases h : j = i <;> simp [origin,swapAt,h]

/-- Tests apply to physical endpoints, permissions to their current
residents. The monitor can reject a formerly possible label and
enable a label previously impossible at the same addresses. -/
theorem online {t : List (A × A)} (ok : Can swapAt P t) (e : A × A) :
    Can swapAt P (t ++ [e]) ↔
      P (origin swapAt t e.1) e.2 ∧ P (origin swapAt t e.2) e.1 := by
  rw [more,and_iff_right ok,test,and_iff_right (last ok),swapTest (last ok)]
  rfl

theorem exactMemory {u v : List (A × A)} (sym : Symmetric P)
    (a : Can swapAt P u) (b : Can swapAt P v) :
    residual swapAt P u = residual swapAt P v ↔
      ∀ w, Can swapAt P (u ++ w) ↔ Can swapAt P (v ++ w) := by
  simpa only [direct (first a) sym] using future reversible a b

/-- The exact obstruction for a monitor with one state. -/
theorem stateless (home : Home P) (sym : Symmetric P) :
    (∀ u, Can swapAt P u → ∀ w, Can swapAt P (u ++ w) ↔ Can swapAt P w) ↔
      Equivalence P := by
  have root : Can swapAt P [] := empty.mpr home
  have retain : (∀ u, Can swapAt P u → ∀ w, Can swapAt P (u ++ w) ↔ Can swapAt P w) ↔
      ∀ u, Can swapAt P u → residual swapAt P u = P := by
    apply forall_congr'
    intro u
    apply forall_congr'
    intro h
    exact (exactMemory sym h root).symm
  rw [retain]
  constructor
  · intro h
    refine ⟨home,fun {i j} => sym i j,?_⟩
    intro i j k a b
    have e := h [(i,j)] (test.mpr ⟨home,(swapTest home _).mpr ⟨a,sym i j a⟩⟩)
    have bit : residual swapAt P [(i,j)] i k := by simpa [residual,shift,origin,swapAt] using b
    exact (congrFun (congrFun e i) k) ▸ bit
  intro eq u ok
  funext i j
  have bit : P (origin swapAt u i) i := last ok i
  exact propext ⟨eq.trans (eq.symm bit),eq.trans bit⟩

/-- Old one-change summaries can serve unchanged as the permanent
client probes for all statefully checked swaps, at any cap ≥ 3. -/
theorem reuse (home : Home P) (sym : Symmetric P) {b : Nat} (le : 3 ≤ b) :
    View swapAt P = Berth.Core P b := by
  rw [direct home sym]
  funext i j
  apply propext
  constructor
  · exact fun e => .inr ⟨e,_,.step (sym _ _ e) .stop,le⟩
  rintro (rfl|⟨e,_⟩)
  · exact home _
  exact e

/-- A two-label experiment exposes every failure of transitivity.
Both requests are individually possible. The second becomes unsafe
when the original occupant of the first position has already moved. -/
theorem conflict (home : Home P) (sym : Symmetric P) {z : A}
    (a : P x y) (b : P y z) (c : ¬P x z) :
    Can swapAt P [(x,y)] ∧ Can swapAt P [(y,z)] ∧ ¬Can swapAt P [(x,y),(y,z)] := by
  have one : Can swapAt P [(x,y)] :=
    test.mpr ⟨home,(swapTest home _).mpr ⟨a,sym _ _ a⟩⟩
  refine ⟨one,test.mpr ⟨home,(swapTest home _).mpr ⟨b,sym _ _ b⟩⟩,?_⟩
  intro ok
  have bit := ((online one (y,z)).mp ok).1
  apply c
  by_cases e : y = x <;> simpa [origin,swapAt,e] using bit

/-- The extra class field can be dropped precisely when no reachable
pair of equal views disagrees on a current class. In the reciprocal
swap fragment even a single exchange of equal rows is a complete test. -/
theorem omitClasses (home : Home P) (sym : Symmetric P) (tag : A → C) :
    (∀ u v, Can swapAt P u → Can swapAt P v →
      residual swapAt P u = residual swapAt P v →
      memory swapAt P tag u = memory swapAt P tag v) ↔
    ∀ i j, P i = P j → tag i = tag j := by
  constructor
  · intro h i j rows
    have legal : Can swapAt P [(i,j)] := by
      apply test.mpr
      exact ⟨home,(swapTest home _).mpr ⟨by rw [rows];exact home _,by rw [← rows];exact home _⟩⟩
    have unchanged : residual swapAt P [(i,j)] = residual swapAt P [] := by
      funext k
      change P (swapAt (i,j) k) = P k
      by_cases x : k = i
      · subst k;simpa [swapAt] using rows.symm
      by_cases y : k = j
      · subst k;simpa [swapAt,x] using rows
      simp [swapAt,x,y]
    have eq := congrFun (congrArg Prod.snd (h _ _ legal (empty.mpr home) unchanged)) i
    simpa [memory,origin,swapAt] using eq.symm
  intro h u v _ _ eq
  apply Prod.ext
  · simpa only [memory,direct home sym] using eq
  funext i
  exact h _ _ (congrFun eq i)

end Koto.Roam
