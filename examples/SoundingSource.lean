import SoundingReports

namespace Koto.Sounding
open Facet Braid
variable {A B E C S X Q R : Type}

/-- Synchronize on the entire event. A private event has a self
loop at every uninvolved component. Erasure of the trace comes last. -/
def link (a : Network A E) (b : Network B E) : Network (A × B) E where
  root := (a.root,b.root)
  nodes := cross a.nodes b.nodes
  events := a.events
  edge x e y := a.edge x.1 e y.1 && b.edge x.2 e y.2

def follows (d : Network A E) : List E → A → A → Prop
  | [], x, y => x = y
  | e :: w, x, z => ∃ y, d.edge x e y = true ∧ follows d w y z

variable {a : Network A E} {b : Network B E} {x y z : A} {w v : List E}

theorem concat (h : follows a w x y) (k : follows a v y z) :
    follows a (w ++ v) x z := by
  induction w generalizing x with
  | nil => change x = y at h; exact h.symm ▸ k
  | cons e w ih =>
    obtain ⟨p,l,r⟩ := h
    exact ⟨p,l,ih r⟩

theorem history : Walk (graph a) x w y ↔ follows a w x y := by
  constructor
  · intro h
    induction h with
    | nil => exact rfl
    | step _ e ih => exact concat ih ⟨_,e,rfl⟩
  induction w generalizing x with
  | nil => intro h; change x = y at h; subst y; exact .nil
  | cons e w ih =>
    rintro ⟨p,l,r⟩
    have t : Walk (graph a) x [e] p := .step .nil l
    exact t.chain (ih r)

theorem together {p r : A × B} :
    follows (link a b) w p r ↔ follows a w p.1 r.1 ∧ follows b w p.2 r.2 := by
  induction w generalizing p with
  | nil => exact ⟨fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩,
      fun ⟨l,h⟩ => Prod.ext l h⟩
  | cons e w ih =>
    constructor
    · rintro ⟨s,h,t⟩
      obtain ⟨l,k⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨d,f⟩ := ih.mp t
      exact ⟨⟨s.1,l,d⟩,s.2,k,f⟩
    rintro ⟨⟨u,l,d⟩,v,k,f⟩
    exact ⟨(u,v),Bool.and_eq_true_iff.mpr ⟨l,k⟩,ih.mpr ⟨d,f⟩⟩

theorem joint {p : A × B} :
    Live (graph (link a b)) p ↔
      ∃ w, follows a w a.root p.1 ∧ follows b w b.root p.2 := by
  unfold Live
  exact exists_congr fun _ => history.trans together

structure Entry (C S X : Type) where
  context : C
  localView : S
  active : X

def relation (d : Network A E) (cut : A → Option (Entry C S X)) : Cut C S X :=
  fun c s x => ∃ a, Live (graph d) a ∧ cut a = some ⟨c,s,x⟩

def tableCut (xs : List (Entry C S X)) : Cut C S X :=
  fun c s x => ⟨c,s,x⟩ ∈ xs

def enumerate [BEq A] (d : Network A E) (cut : A → Option (Entry C S X)) :=
  (search d.nodes (adj d) d.root).filterMap cut

theorem computed [BEq A] [LawfulBEq A] (d : Network A E) (cut : A → Option (Entry C S X)) :
    tableCut (enumerate d cut) = relation d cut := by
  funext c s x
  exact propext (by simp only [tableCut,enumerate,List.mem_filterMap,visited,relation])

theorem localCut [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B]
    {cut : A × B → Option (Entry C S X)} {c s x} :
    tableCut (enumerate (link a b) cut) c s x ↔
      ∃ p w, follows a w a.root p.1 ∧ follows b w b.root p.2 ∧ cut p = some ⟨c,s,x⟩ := by
  rw [computed]
  constructor
  · rintro ⟨p,l,k⟩
    obtain ⟨w,r,t⟩ := joint.mp l
    exact ⟨p,w,r,t,k⟩
  rintro ⟨p,w,r,t,k⟩
  exact ⟨p,joint.mpr ⟨w,r,t⟩,k⟩

/-- A cut takes a snapshot of the Boolean owed by an operation.
Future questions may change every other part of the environment. -/
def freeze (next : X → Q → R → X → Prop) (total : ∀ x q, ∃ r y, next x q r y) :
    Game (Bool × X) Q R where
  due := Prod.fst
  step x q r y := x.1 = y.1 ∧ next x.2 q r y.2
  total x q := by
    obtain ⟨r,y,e⟩ := total x.2 q
    exact ⟨r,(x.1,y),rfl,e⟩
  keep e := e.1.symm

end Koto.Sounding
