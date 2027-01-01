import MastFront

/-! A relation may leave spurious combinations of local observations
unconstrained. Every implementation gives one simultaneous completion.
Filling holes separately at each cut need not be sound. -/
namespace Koto.MastLaw
open MastCut MastTree MastFront

variable {X Y E O U D : Type} (t : Tree X Y U D) (u : X → U)
  (P : X → E → Y → O → Prop)

def Satisfies :=
  ∃ (read : X → D → Y) (answer : U → E → D) (external : U → E → O),
    Built t u read ∧ ∀ x e, P x e (read x (answer (u x) e)) (external (u x) e)

/-- The grouping of the quantifiers matters. One completion witnesses
all branches, all links and all private-context combinations. -/
theorem complete (x₀ : X) (e₀ : E) :
    Satisfies t u P ↔ ∃ f : Task X E Y O,
      (∀ x e, P x e (f.here x e) (f.away x e)) ∧ Budget t f u := by
  constructor
  · rintro ⟨read,d,out,b,h⟩
    let f : Task X E Y O := ⟨fun x => out (u x),fun x e => read x (d (u x) e)⟩
    exact ⟨f,h,sound ⟨read,b,fun _ _ eq => congrArg out eq,d,fun _ _ => rfl⟩⟩
  rintro ⟨f,h,budget⟩
  obtain ⟨read,b,k,d,ok⟩ := MastJoin.complete budget x₀ e₀
  obtain ⟨out,law⟩ := (principal f u x₀).mp k
  refine ⟨read,d,out,b,?_⟩
  intro x e
  rw [ok,law]
  exact h x e

/-- An index sent before a late lookup punctures the query space.
Only the requested coordinates on this fiber must be returned. -/
theorem lookup_fiber {B : Type} (a : U) (d : U → (X → B) → D) (x₀ : B)
    (ok : In (lookup X B) u d) :
    ∃ enc : ({x // u x = a} → B) → D, Function.Injective enc := by
  classical
  let extend (v : {x // u x = a} → B) (x : X) :=
    if h : u x = a then v ⟨x,h⟩ else x₀
  refine ⟨fun v => d a (extend v),?_⟩
  intro v w eq
  funext x
  have e := ok x.val (extend v) (extend w) (by rw [x.property]; exact eq)
  simpa only [lookup,extend,dite_eq_left x.property] using e

theorem lookup_exact {B : Type} (b₀ : B) :
    Capacity (lookup X B) u D ↔
    ∀ a, ∃ enc : ({x // u x = a} → B) → D, Function.Injective enc := by
  constructor
  · intro h a
    obtain ⟨d,ok⟩ := (synth _ _).mp h
    exact lookup_fiber u a d b₀ ok
  intro h a
  obtain ⟨g,k⟩ := h a
  exact ⟨fun p => g p.val,fun _ _ e => Subtype.ext (k e)⟩

def label {I : Type} (i : I) : Task Unit Unit I Unit :=
  ⟨fun _ _ => (),fun _ _ => i⟩

/-- If the installing party announces the policy, no return information
is needed for this family. An unknown change needs the entire index. -/
theorem announced {I : Type} (i : I) :
    Install (t:=.tip Unit I Unit Unit) (.tip id) (label i) :=
  ⟨fun _ _ => i,.tip _ _,fun _ _ _ => rfl,fun _ _ => (),fun _ _ => rfl⟩

theorem secret {I : Type} (i₀ : I) :
    Install (t:=.tip Unit I Unit D) (.tip id) (menu (@label I)) ↔
      ∃ name : I → D, Function.Injective name := by
  constructor
  · rintro ⟨read,_,_,d,ok⟩
    refine ⟨fun i => d () (i,()),?_⟩
    intro i j eq
    have same : read () (d () (i,())) = read () (d () (j,())) := congrArg _ eq
    exact (ok () (i,())).symm.trans (same.trans (ok () (j,())))
  rintro ⟨name,inj⟩
  obtain ⟨decode,g⟩ := factor name id i₀ (fun _ _ e => inj e)
  exact ⟨fun _ => decode,.tip _ _,fun _ _ _ => rfl,fun _ e => name e.1,fun _ e => g e.1⟩

end Koto.MastLaw
