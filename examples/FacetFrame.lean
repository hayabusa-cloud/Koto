import FacetReach

namespace Koto.Facet.Reach
open Braid

/-! Search jointly over all bits. A frame lists possible observations
at a receiver. The predicate selecting legal batches may depend on
the context. No code table or witness assignment is an input. -/

abbrev Row (u t : Nat) := Fin u → Fin (2^t)

structure Frame (u t : Nat) (C X V : Type) where
  contexts : Cover C
  legal : C → Row u t → Bool
  old : Row u t → X
  act : C → Row u t → V

variable {C X V U : Type} {u t cap : Nat} {H : Fin u → Type}
  {bus : Bus H cap} {p : Fin t → Fin cap} {d : Frame u t C X V}

def rowAt (q : Row u t) := contextBatch (indices t) (layout t) q

def supports (bus : Bus H cap) (p : Fin t → Fin cap) :=
  fun i h k => bus.unpack (p k) ⟨i,h⟩

def transmit (bus : Bus H cap) (p : Fin t → Fin cap) : Code (Fin u) (Fin t) H :=
  fun i => status (groups (supports bus p i))

def slot (bus : Bus H cap) (p : Fin t → Fin cap) (q : Row u t) :=
  address (indices t) bus (supports bus p) (fun i => (layout t).unpack (q i))

theorem slotIff {a b : Row u t} :
    slot bus p a = slot bus p b ↔
    words (transmit bus p) (rowAt a) = words (transmit bus p) (rowAt b) := by
  constructor
  · intro e
    unfold slot at e
    exact equalAddress e
  intro e
  unfold slot address
  apply congrArg bus.pack
  funext j
  apply Bool.eq_iff_iff.mpr
  have same := congrFun e j.1
  change status _ (meaning ((layout t).unpack (a j.1))) =
    status _ (meaning ((layout t).unpack (b j.1))) at same
  rw [← collected (ct:=indices t),← collected (ct:=indices t)] at same
  exact iff_of_eq (congrFun same j.2)

theorem allSupports (bus : Bus H cap) (w : Marks (Fin u) (Fin t) H) :
    ∃ p, transmit bus p = realize w := by
  let key := fun k (j : Sigma H) => ∃ x, w j.1 j.2 k x
  let p := fun k => Classical.choose (express bus (key k))
  refine ⟨p,?_⟩
  funext i
  apply congrArg status
  funext h k
  exact congrFun (Classical.choose_spec (express bus (key k))) ⟨i,h⟩

variable [BEq X] [LawfulBEq X] [BEq V] [LawfulBEq V]

def accepts (d : Frame u t C X V) (bus : Bus H cap) (p : Fin t → Fin cap) :=
  let rows := assignments (indices (2^t)) u
  d.contexts.items.all fun c => rows.items.all fun a => rows.items.all fun b =>
    if d.legal c a && d.legal c b && d.old a == d.old b && slot bus p a == slot bus p b then
      d.act c a == d.act c b
    else true

def compile (d : Frame u t C X V) (bus : Bus H cap) :=
  (assignments (indices cap) t).items.find? (accepts d bus)

theorem acceptsIff :
    accepts d bus p = true ↔ ∀ c a b, d.legal c a = true → d.legal c b = true →
      d.old a = d.old b → slot bus p a = slot bus p b → d.act c a = d.act c b := by
  simp only [accepts,every,ite_eq_right_iff,Bool.and_eq_true,beq_iff_eq,and_imp]

variable {legal : C → Inputs (Fin u) (Fin t) → Prop} {old : Inputs (Fin u) (Fin t) → X}
  {view : C → Inputs (Fin u) (Fin t) → V}

structure Models (d : Frame u t C X V) (legal : C → Inputs (Fin u) (Fin t) → Prop)
    (old : Inputs (Fin u) (Fin t) → X) (view : C → Inputs (Fin u) (Fin t) → V) : Prop where
  admitted : ∀ c a, d.legal c a = true ↔ legal c (rowAt a)
  previous : ∀ a, d.old a = old (rowAt a)
  answer : ∀ c a, d.legal c a = true → d.act c a = view c (rowAt a)

theorem reflects (m : Models d legal old view) :
    accepts d bus p = true ↔ Decodes legal old view (transmit bus p) := by
  rw [acceptsIff,pairs]
  constructor
  · rintro check x y ⟨eq,c,l,r,h⟩ same
    obtain ⟨a,rfl⟩ := allContexts (indices t) (layout t) x
    obtain ⟨b,rfl⟩ := allContexts (indices t) (layout t) y
    have ha := (m.admitted c a).mpr l
    have hb := (m.admitted c b).mpr r
    apply h
    change view c (rowAt a) = view c (rowAt b)
    rw [← m.answer c a ha,← m.answer c b hb]
    exact check c a b ha hb (by rw [m.previous,m.previous]; exact eq) (slotIff.mpr same)
  intro s c a b ha hb oldEq codeEq
  rw [m.answer c a ha,m.answer c b hb]
  rw [m.previous,m.previous] at oldEq
  exact Classical.byContradiction (fun diff =>
    s _ _ ⟨oldEq,c,(m.admitted _ _).mp ha,(m.admitted _ _).mp hb,diff⟩ (slotIff.mp codeEq))

theorem complete (m : Models d legal old view) :
    (compile d bus).isSome = true ↔
      ∃ send : Code (Fin u) (Fin t) H, (∀ i, Merges (send i)) ∧ Decodes legal old view send := by
  constructor
  · intro yes
    obtain ⟨p,k⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨transmit bus p,fun _ _ _ => report,(reflects m).mp (List.find?_some k)⟩
  intro offered
  obtain ⟨w,k,r⟩ := allocation.mp offered
  obtain ⟨p,eq⟩ := allSupports bus w
  have yes : accepts d bus p = true := by
    rw [reflects m,eq,pairs]
    exact sound k r
  cases h : compile d bus with
  | some _ => rfl
  | none =>
    have no := List.find?_eq_none.mp h p ((assignments (indices cap) t).full p)
    simp [yes] at no

theorem placement (m : Models d legal old view) (offers : Cover U) (fee : U → Nat)
    (bits : U → Fin u → Type) (size : U → Nat) (buses : ∀ z, Bus (bits z) (size z)) :
    Optimal (fun z => ∃ send : Code (Fin u) (Fin t) (bits z),
        (∀ i, Merges (send i)) ∧ Decodes legal old view send) fee
      (pick offers (fun z => (compile d (buses z)).isSome) fee) :=
  optimal offers fee fun _ => complete m

/-- Stage only legal inputs in the page for this receiver context
and old message. Some addresses may have no legal representative. -/
def image (d : Frame u t C X V) (bus : Bus H cap) (p : Fin t → Fin cap) (c : C) (x : X) :=
  let rows := (assignments (indices (2^t)) u).items.filter fun a => d.legal c a && d.old a == x
  bake rows (slot bus p) (d.act c)

theorem execute (k : compile d bus = some p) (c : C) (a : Row u t) (l : d.legal c a = true) :
    read (image d bus p c (d.old a)) (slot bus p a) = (some (d.act c a),1) := by
  have yes : accepts d bus p = true := List.find?_some k
  have lookup (f : Fin cap → Option V) : read (Vector.ofFn f) (slot bus p a) =
      (f (slot bus p a),1) := by
    simp [Braid.read,Vector.get,Vector.ofFn]
    rfl
  let rows := (assignments (indices (2^t)) u).items.filter fun b => d.legal c b && d.old b == d.old a
  have mem (b) : b ∈ rows ↔ d.legal c b = true ∧ d.old b = d.old a := by
    simp only [rows,List.mem_filter,Cover.full,Bool.and_eq_true,beq_iff_eq,true_and]
  change read (bake rows _ _) _ = _
  rw [bake,lookup]
  cases h : rows.find? (fun i => slot bus p i == slot bus p a) with
  | none =>
    have no := List.find?_eq_none.mp h a ((mem _).mpr ⟨l,rfl⟩)
    simp at no
  | some b =>
    obtain ⟨lb,e⟩ := (mem b).mp (List.mem_of_find?_eq_some h)
    have same := List.find?_some h
    rw [Option.map_some,acceptsIff.mp yes c b a lb l e (beq_iff_eq.mp same)]

section Source
variable {Q E S A R : Type}
  [BEq Q] [LawfulBEq Q] [BEq S] [LawfulBEq S]
  {M : World S A V} {g : Network Q E} {s : S} {P : Labels E A V}
  {row : Q → S} {seen : Q → R → Bool} {cr : Cover R} {cs : Cover S} {ca : Cover A}
  {interpret : (Fin u → Bag (Fin t)) → Bag R} {make : (Fin u → Fin t → Bool) → R → Bool}
  {op : C → A} {reply : C → V} {later : C → R → Bool}
  {cc : Cover C} {ok : C → Row u t → Bool} {prev : Row u t → X}

def source (cc : Cover C) (ok : C → Row u t → Bool) (prev : Row u t → X)
    (M : World S A V) (g : Network Q E) (P : Labels E A V) (row : Q → S)
    (seen : Q → R → Bool) (cr : Cover R) (cs : Cover S) (ca : Cover A)
    (op : C → A) (reply : C → V) (make : (Fin u → Fin t → Bool) → R → Bool)
    (later : C → R → Bool) : Frame u t C X Bool :=
  ⟨cc,ok,prev,fun c a =>
    trial M g P row seen cr cs ca op reply make
      (fun i => (layout t).unpack (a i)) c (later c)⟩

noncomputable def contractBit (M : World S A V) (s : S) (g : Network Q E)
    (P : Labels E A V) (seen : Q → R → Bool) (interpret : (Fin u → Bag (Fin t)) → Bag R)
    (op : C → A) (reply : C → V) (later : C → R → Bool)
    (c : C) (x : Inputs (Fin u) (Fin t)) : Bool := by
  classical
  exact decide (requests M s (graph g) P (groups seen) interpret op reply
    (fun i => (x i).val) c (meaning (later c)))

omit [BEq X] [LawfulBEq X] in
theorem sourceModels (model : Model M s (graph g) P row)
    (grows : Grows (graph g) (groups seen))
    (meaningful : ∀ x, meaning (make x) = interpret (groups x))
    (possible : ∀ c a, ok c a = true ↔ legal c (rowAt a))
    (prior : ∀ a, prev a = old (rowAt a)) :
    Models (source cc ok prev M g P row seen cr cs ca op reply make later) legal old
      (contractBit M s g P seen interpret op reply later) := by
  classical
  refine ⟨possible,prior,fun c a _ => ?_⟩
  apply Bool.eq_iff_iff.mpr
  unfold contractBit
  rw [decide_eq_true_iff]
  exact trialIff model grows meaningful op reply _ c _

theorem issued (model : Model M s (graph g) P row)
    (grows : Grows (graph g) (groups seen))
    (meaningful : ∀ x, meaning (make x) = interpret (groups x))
    (k : compile (source cc ok prev M g P row seen cr cs ca op reply make later) bus = some p)
    (c : C) (a : Row u t) (l : ok c a = true) :
    let d := source cc ok prev M g P row seen cr cs ca op reply make later
    let r := read (image d bus p c (prev a)) (slot bus p a)
    r.1 ≠ none ∧ r.2 = 1 ∧ (r.1 = some true ↔
      Contract M s (insert (graph g) (waitFor (groups seen)
        (add (interpret (fun i => (rowAt a i).val)) (meaning (later c)))))
        (attach P (op c) (reply c))) := by
  have e := execute k c a l
  dsimp only
  rw [show prev a = (source cc ok prev M g P row seen cr cs ca op reply make later).old a from rfl,e]
  refine ⟨by simp,rfl,?_⟩
  rw [Option.some.injEq]
  exact trialIff model grows meaningful op reply _ c _

end Source
end Koto.Facet.Reach
