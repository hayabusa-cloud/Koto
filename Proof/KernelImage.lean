import Proof.KernelUniform

/-! A uniform change of representation is a projection of the joint
    judgment. Even a partial representation suffices on matched runs. -/
namespace Koto.Kernel.Image
open Relational
variable {V U W : Type} (L : Image V U) {I : Interface V} {g : Gate V W} {f : Gate U W}

theorem valid (covers : ∀ y, ∃ x, L.relates x y) (gates : Gates L.relates g f)
    (law : g.Valid I ambient) : f.Valid (L.signature I) ambient := by
  constructor
  · rw [← gates.world]
    exact law.extend
  · intro w o b y now input pass
    obtain ⟨a,ha,ab⟩ := (L.mem _ _).mp input
    obtain ⟨x,xy⟩ := covers y
    rw [← gates.answer w o a b x y ab xy] at pass
    exact (L.mem _ _).mpr ⟨x,law.answer w o a x now ha pass,xy⟩

private theorem sort_eq (A : SortOf V) : Joint.snd.sort ((Joint.graph L.relates).sort A) = L.sort A := by
  funext y
  exact propext (L.mem A y).symm

private theorem ctx_eq (Γ : Context V) : (Γ.map (Joint.graph L.relates).sort).map Joint.snd.sort = Γ.map L.sort := by
  rw [List.map_map,show Joint.snd.sort ∘ (Joint.graph L.relates).sort = L.sort from funext L.sort_eq]

private theorem port_eq (Z : Port V) : Joint.snd.port ((Joint.graph L.relates).port Z) = L.port Z := by
  simp [port,L.sort_eq]

private theorem signature_eq (I : Interface V) :
    (Joint.uniform L.relates I).second = L.signature I := by
  simp [Joint.Signature.second,Joint.uniform,signature,L.port_eq,L.sort_eq]

theorem has (h : Has Γ a A) (rel : Atoms L.relates a b) :
    Has (Γ.map L.sort) b (L.sort A) := by
  simpa only [L.ctx_eq,L.sort_eq] using (Joint.uniform_atoms h rel).project.2

theorem operands (h : Arguments.Fits Γ xs Δ) (rel : Operands L.relates xs ys) :
    Arguments.Fits (Γ.map L.sort) ys Δ := by
  simpa only [L.ctx_eq] using (Joint.uniform_args h rel).project.2

theorem typed (h : Typed I Γ d s p A t) (rel : Terms L.relates p q) :
    Typed (L.signature I) (Γ.map L.sort) d s q (L.sort A) t := by
  simpa only [L.signature_eq,L.ctx_eq,L.sort_eq] using (Joint.uniform_terms h rel).project.2

theorem arm (h : Arm I A cut Z B Γ s c) (rel : Arms L.relates c e) :
    Arm (L.signature I) (L.sort A) cut (L.port Z) (L.port B) (Γ.map L.sort) s e := by
  simpa only [L.signature_eq,L.ctx_eq,L.port_eq,L.sort_eq] using
    (Joint.uniform_arms h rel).project.2

theorem guarded {P : Program V} (h : Guarded word I P) (env : Programs L.relates P Q) :
    Guarded word (L.signature I) Q := by
  constructor
  · intro i y hy
    obtain ⟨x,hx,xy⟩ := (L.mem _ _).mp hy
    obtain ⟨u,entry,body⟩ := h.code i x hx
    have rel := (env.code i).sub (single_env xy)
    exact ⟨u,L.entry entry rel,L.typed body rel⟩
  · intro i
    have k := h.handler i
    refine ⟨L.typed k.returns (env.returns i),?_,?_⟩
    · intro o s d missing
      have r := env.cuts i o
      rw [missing] at r
      generalize eq : (P.handler i).lookup o = arm at r
      cases r
      exact k.forward o s d eq
    · intro o s m c d found
      have r := env.cuts i o
      rw [found] at r
      generalize eq : (P.handler i).lookup o = arm at r
      cases r with
      | some rel =>
        obtain ⟨sub,body⟩ := k.cuts o s m _ d eq
        exact ⟨sub,by cases m <;> exact L.arm body rel⟩
  · intro v τ val ok
    exact (L.mem _ _).mpr ⟨_,h.pureValue v τ val ok,env.pureValue v⟩
  · intro a b
    exact (L.mem _ _).mpr ⟨_,h.reply a b,env.reply a b⟩

/-- The source is checked once. Only arguments supplied by the related
    schedules need a witness. Unused target values may have none. -/
theorem sound {B : Type} {P : Program V} {Q : Program U} {out : V → B} {showU : U → B}
    (env : Programs L.relates P Q)
    (gates : Gates L.relates g f) (readout : ∀ x y, L.relates x y → out x = showU y)
    (check : Guarded word I P) (law : g.Valid I world)
    (ok : Safe I world slots loans initial Z ⟨.active p,t,h⟩)
    (rel : Terms L.relates p q) (events : History L.relates ls rs) :
    let x : Node V W := ⟨.active p,t,h⟩
    let y : Node U W := ⟨.active q,t,h⟩
    (execute P g loans x ls = none ∧ execute Q f loans y rs = none) ∨
    ∃ u v, Run P g loans x ls u ∧ Run Q f loans y rs v ∧
      Safe I world slots loans initial Z u ∧
      Safe (L.signature I) world slots loans initial (L.port Z) v ∧
      Frontier P g loans Z u ∧ Frontier Q f loans (L.port Z) v ∧
      read P out u = read Q showU v := by
  obtain ⟨w,s,phys,body⟩ := ok
  have cut : Joint.Cut (Joint.uniform L.relates I) world slots loans initial ((Joint.graph L.relates).port Z)
      ⟨.active p,t,h⟩ ⟨.active q,t,h⟩ :=
    .atCut w phys (.active (Joint.uniform_terms (Γ := []) (A := Z.result) body rel))
  have defs := Joint.uniform_definitions check env
  rcases Joint.soundness defs (Joint.uniform_gates law gates) cut events with
    rejected | ⟨u,v,_,_,l,r,next,_,_⟩
  · exact .inl rejected
  have safe := l.preserves_guarded check law (I := I) (Z := Z) (ambient := world)
    (slots := slots) (initial := initial) ⟨w,s,phys,body⟩
  have other := next.project.2
  rw [L.signature_eq,L.port_eq] at other
  exact .inr ⟨u,v,l,r,safe,other,safe.frontier,other.frontier,
    next.read_eq defs ⟨fun _ _ a => readout _ _ a.2,fun _ _ _ _ _ a => readout _ _ a.2⟩⟩

end Koto.Kernel.Image
