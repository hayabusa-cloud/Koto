import Proof.KernelFundamental

/-! The older uniform representation law and ordinary typing are
    specializations. An arbitrary intermediate sort A becomes
    A(x) ∧ R(x,y), so a target value carries its source witness. -/
namespace Koto.Kernel.Joint
variable {V U W : Type} {R : V → U → Prop} {I : Interface V}

def graph (R : V → U → Prop) : Image V (V × U) where
  relates x p := x = p.1 ∧ R p.1 p.2
  sort A p := A p.1 ∧ R p.1 p.2
  mem A p := by
    constructor
    · exact fun ⟨h,r⟩ => ⟨_,h,rfl,r⟩
    · rintro ⟨x,h,rfl,r⟩
      exact ⟨h,r⟩

def uniform (R : V → U → Prop) (I : Interface V) : Signature V U :=
  ⟨(graph R).signature I,id,id⟩

theorem uniform_atoms (h : Has Γ a A) (rel : Relational.Atoms R a b) :
    Atoms (Γ.map (graph R).sort) a b ((graph R).sort A) := by
  induction h generalizing b with
  | var h => cases rel; exact .var (by simp [h])
  | lit h => cases rel with | lit r => exact .lit ⟨h,r⟩
  | map _ f ih =>
    cases rel with
    | map law r => exact .map (ih r) fun x y ⟨a,b⟩ => ⟨f x a,law x y b⟩
  | pair _ _ f ih jh =>
    cases rel with
    | pair law r t => exact .pair (ih r) (jh t) fun x y u v ⟨a,b⟩ ⟨c,e⟩ =>
        ⟨f x u a c,law x y u v b e⟩

theorem uniform_args (h : Arguments.Fits Γ xs Δ) (rel : Relational.Operands R xs ys) :
    Args (Γ.map (graph R).sort) xs ys Δ := by
  induction h generalizing ys with
  | nil => cases rel; exact .nil
  | cons a f _ ih =>
    cases rel with
    | cons r law rest =>
      exact .cons (uniform_atoms a r) (fun x y ⟨a,b⟩ => ⟨law x y b,f x a⟩) (ih rest)

theorem uniform_terms (h : Typed I Γ d s p A t) (rel : Relational.Terms R p q) :
    Terms (uniform R I) (Γ.map (graph R).sort) d s p q ((graph R).sort A) t := by
  induction h generalizing q with
  | ret h => cases rel with | ret r => exact .ret (uniform_atoms h r)
  | bind _ _ ih jh => cases rel with | bind a b => exact .bind (ih a) (jh b)
  | branch h _ _ ih jh =>
    cases rel with
    | branch test r a b =>
      exact .branch (uniform_atoms h r) (fun _ _ h => test _ _ h.2) (ih a) (jh b)
  | perform h k => cases rel with | perform r => exact .perform (uniform_atoms h r) k
  | handle _ sub ih => cases rel with | handle r => exact .handle (ih r) sub
  | call h spec =>
    cases rel with
    | call addr r =>
      refine .call (uniform_atoms h r) ?_
      rintro x y ⟨hx,xy⟩
      obtain ⟨a,b,c,e,t⟩ := spec x hx
      exact ⟨addr _ _ xy,⟨a,xy⟩,b,c,congrArg (graph R).sort e,t⟩
  | runPure h args => cases rel with | runPure r => exact .runPure h (uniform_args args r)
  | action h => cases rel; exact .action h

theorem uniform_arms (h : Arm I A cut Z B Γ s c) (rel : Relational.Arms R c e) :
    Arms (uniform R I) ((graph R).sort A) cut ((graph R).port Z) ((graph R).port B) (Γ.map (graph R).sort) s c e := by
  induction h generalizing e with
  | stop cut h => cases rel with | stop r => exact .stop cut (uniform_terms h r)
  | resume h k =>
    cases rel with | resume r t => exact .resume (uniform_atoms h r) (uniform_terms k t)
  | bind h _ ih => cases rel with | bind r t => exact .bind (uniform_terms h r) (ih t)
  | branch h _ _ ih jh =>
    cases rel with
    | branch test r a b =>
      exact .branch (uniform_atoms h r) (fun _ _ h => test _ _ h.2) (ih a) (jh b)

theorem uniform_definitions {P : Program V} {Q : Program U}
    (h : Guarded word I P) (env : Relational.Programs R P Q) :
    Definitions word (uniform R I) P Q := by
  constructor
  · intro i j addr x y arg
    change i = j at addr
    subst j
    obtain ⟨u,entry,body⟩ := h.code i x arg.1
    have rel := (env.code i).sub (Relational.single_env arg.2)
    exact ⟨u,entry,(Image.direct R).entry entry rel,uniform_terms body rel⟩
  · exact fun i => uniform_terms (h.handler i).returns (env.returns i)
  · intro i o s row
    have choices := env.cuts i o
    generalize e : (P.handler i).lookup o = a, (Q.handler i).lookup o = b at *
    cases choices with
    | none => exact .forward ((h.handler i).forward _ _ row e)
    | @some _ _ m r =>
      obtain ⟨pass,arm⟩ := (h.handler i).cuts _ _ _ _ row e
      apply Lookup.cut pass
      cases m <;> exact uniform_arms arm r
  · exact fun z _ v ty => ⟨h.pureValue _ _ v ty,env.pureValue z⟩
  · exact fun a b => ⟨h.reply a b,env.reply a b⟩

theorem uniform_gates {g : Gate V W} {f : Gate U W}
    (law : g.Valid I ambient) (gates : Relational.Gates R g f) :
    Gates (uniform R I) ambient R g f := by
  refine ⟨fun _ _ _ => by rw [gates.world],law.extend,?_,?_⟩
  · exact fun _ _ _ _ _ _ _ arg raw => gates.answer _ _ _ _ _ _ arg.2 raw
  · exact fun _ _ _ _ _ _ w arg raw pass => ⟨law.answer _ _ _ _ w arg.1 pass,raw⟩

theorem recover_sort (B : SortOf V) : fst.sort ((graph Eq).sort B) = B := by
  funext x
  simp [fst,graph]

theorem recover_interface (I : Interface V) : (uniform Eq I).first = I := by
  cases I
  simp [Signature.first,uniform,Image.signature,Image.port,recover_sort]

/-- Ordinary typing is exactly self-comparison at equality, including
    the intermediate sorts chosen by a bind and by dynamic dispatch. -/
theorem diagonal_iff :
    Terms (uniform Eq I) (Γ.map (graph Eq).sort) d s p p ((graph Eq).sort A) t ↔
      Typed I Γ d s p A t := by
  refine ⟨fun h => ?_,fun h => uniform_terms h (Relational.diagonal p)⟩
  have ident : fst.sort ∘ (graph Eq).sort = (id : SortOf V → _) := funext recover_sort
  simpa only [recover_interface,List.map_map,ident,List.map_id,recover_sort] using h.project.1

end Koto.Kernel.Joint
