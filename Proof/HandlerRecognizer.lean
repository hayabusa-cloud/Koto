import Proof.CallbackCuts

/-! A compositional finite encoding for the pending and returning words observed by a fixed installation. -/

namespace Koto.OpenHandler.Discard.Recursive
open SavedStack (Stack OpenFrame)

/-- A finite, inhabited set with effective equality and exhaustive enumeration.
    Enumeration is delayed so running an observer on a word never constructs its domain. -/
structure Domain (A : Type) where
  seed : A
  enumerate : Unit → List A
  mem : ∀ a, a ∈ enumerate ()
  equal : DecidableEq A

namespace Domain
def unit : Domain Unit := ⟨(), fun _ => [()], by intro a; cases a; simp, inferInstance⟩
def bool : Domain Bool := ⟨false, fun _ => [false,true], by intro a; cases a <;> simp, inferInstance⟩
def boundary : Domain Boundary :=
  ⟨.pending, fun _ => [.pending,.returned], by intro a; cases a <;> simp, inferInstance⟩

def pair (a : Domain A) (b : Domain B) : Domain (A × B) where
  seed := (a.seed, b.seed)
  enumerate _ := (a.enumerate ()).flatMap fun x => (b.enumerate ()).map (x, ·)
  mem := by rintro ⟨x,y⟩; exact List.mem_flatMap.mpr ⟨x,a.mem x,List.mem_map.mpr ⟨y,b.mem y,rfl⟩⟩
  equal := by letI := a.equal; letI := b.equal; infer_instance

private def tables [DecidableEq A] (b : Domain B) : List A → List (A → B)
  | [] => [fun _ => b.seed]
  | a::xs => (tables b xs).flatMap fun g => (b.enumerate ()).map fun y x => if x = a then y else g x

private theorem represents [DecidableEq A] (b : Domain B) (xs : List A) (f : A → B) :
    ∃ g ∈ tables b xs, ∀ x ∈ xs, g x = f x := by
  induction xs with
  | nil => exact ⟨_, List.mem_singleton_self _, by simp⟩
  | cons a xs ih =>
    obtain ⟨g,hg,agree⟩ := ih
    refine ⟨fun x => if x = a then f a else g x,
      List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨f a,b.mem _,rfl⟩⟩,?_⟩
    intro x hx
    by_cases eq : x = a
    · simp [eq]
    · simpa [eq] using agree x (by simpa [eq] using hx)

def arrow (a : Domain A) (b : Domain B) : Domain (A → B) := by
  letI := a.equal
  letI := b.equal
  refine ⟨fun _ => b.seed, fun _ => tables b (a.enumerate ()), ?_, ?_⟩
  · intro f
    obtain ⟨g,hg,h⟩ := represents b (a.enumerate ()) f
    exact (funext (fun x => h x (a.mem x))) ▸ hg
  · intro f g
    if h : ∀ x ∈ a.enumerate (), f x = g x then
      exact isTrue (funext fun x => h x (a.mem x))
    else
      exact isFalse (fun eq => h (fun x _ => congrFun eq x))

/-- Enumeration order for functions. For every assignment to the tail,
    vary the value of the head through the codomain in order. -/
theorem enumerate_arrow (a : Domain A) (b : Domain B) :
    letI := a.equal
    (a.arrow b).enumerate () = (a.enumerate ()).foldr
      (fun i rest => rest.flatMap fun g =>
        (b.enumerate ()).map fun v j => if j = i then v else g j)
      [fun _ => b.seed] := by
  letI := a.equal
  change tables b (a.enumerate ()) = _
  induction a.enumerate () with
  | nil => rfl
  | cons i is ih => simp only [tables,ih,List.foldr_cons]

end Domain

variable {Op : Type} {R : Op → Type}

/-- A finite compositional encoding of words, shared by both kinds of boundary. -/
structure Encoding (Op : Type) where
  Carrier : Type
  domain : Domain Carrier
  word : List Op → Carrier
  join : Carrier → Carrier → Carrier
  append : ∀ u v, word (u ++ v) = join (word u) (word v)

private abbrev Query (M : Type) := M → Boundary → Bool
private abbrev State (M : Type) := M × Boundary × (Query M → Bool)

private def initial (c : Encoding Op) (h : Handler Op R X Y Z) (b : Boundary) : State c.Carrier :=
  (c.word [], b, fun k => match b with
    | .pending => k (c.word []) .pending
    | .returned => test h.onReturn fun w => k (c.word w) .returned)

private def step (c : Encoding Op) (deep : Bool) (h : Handler Op R X Y Z)
    (a : Op) (s : State c.Carrier) : State c.Carrier :=
  let raw := s.1
  let b := s.2.1
  let under := s.2.2
  let saved := fun t => if deep then under t else t raw b
  (c.join (c.word [a]) raw, b, fun k =>
    match h.clause a with
    | none => under fun v e => k (c.join (c.word [a]) v) e
    | some (.stop _) => saved (fun _ _ => true) && k (c.word []) .returned
    | some (.resume _ q) => saved fun u e => match e with
      | .pending => k u .pending
      | .returned => test q fun v => k (c.join u (c.word v)) .returned)

private theorem fold_exact (c : Encoding Op) (d : Bool) (h : Handler Op R X Y Z)
    (w : List Op) (b : Boundary) :
    w.foldr (step c d h) (initial c h b) =
      (c.word w, b, fun k => handleCut d h w (fun v e => k (c.word v) e) b) := by
  induction w with
  | nil => cases b <;> rfl
  | cons a w ih =>
    simp only [List.foldr_cons, ih, step, Prod.mk.injEq, true_and]
    constructor
    · exact (c.append [a] w).symm
    · funext k
      cases hit : h.clause a with
      | none =>
        simp only [hit, handleCut]
        exact congrArg (fun t => handleCut d h w t b) (funext fun u => funext fun e =>
          congrArg (fun x => k x e) (c.append [a] u).symm)
      | some choice =>
        cases choice with
        | stop => simp only [handleCut, hit]
        | resume a q =>
          have eq : (fun (u : List Op) (e : Boundary) => match e with
                  | .pending => k (c.word u) .pending
                  | .returned => test q fun v => k (c.join (c.word u) (c.word v)) .returned)
              = follow q (fun v e => k (c.word v) e) := by
            funext u e
            cases e <;> simp [follow,c.append]
          cases d <;> simp only [handleCut, hit, ite_true, Bool.false_eq_true, ite_false, eq]
          exact congrFun (congrFun eq w) b

private def underneath (c : Encoding Op) (d : Bool) (h : Handler Op R X Y Z) : Encoding Op where
  Carrier := State c.Carrier → State c.Carrier
  domain :=
    let query := c.domain.arrow (Domain.boundary.arrow Domain.bool)
    let state := c.domain.pair (Domain.boundary.pair (query.arrow Domain.bool))
    state.arrow state
  word w := fun init => w.foldr (step c d h) init
  join f g := f ∘ g
  append u v := funext fun z => List.foldr_append (f := step c d h) (b := z) (l := u) (l' := v)

structure Recognizer (Op : Type) extends Encoding Op where
  answer : Carrier → Boundary → Bool

def Recognizer.run (r : Recognizer Op) (w : List Op) (b : Boundary) : Bool := r.answer (r.word w) b

private def pushBind (r : Recognizer Op) (q : Frames Op R X Y) : Recognizer Op :=
  { r with answer := fun x b => match b with
      | .pending => r.answer x .pending
      | .returned => test q fun v => r.answer (r.join x (r.word v)) .returned }

private def pushHandler (r : Recognizer Op) (d : Bool) (h : Handler Op R X Y Z) : Recognizer Op :=
  { underneath r.toEncoding d h with answer := fun f b => (f (initial r.toEncoding h b)).2.2 r.answer }

/-- Every individual typed finite installation recognizes its safety test on arbitrarily long
    pending and returning words. Enumerating the full function spaces can be expensive. -/
def compile : Stack (OpenFrame Op R) X Y → Recognizer Op
  | .done => ⟨⟨Unit, Domain.unit, fun _ => (), fun _ _ => (), by intros; rfl⟩, fun _ _ => true⟩
  | .push (.bind q) s => pushBind (compile s) q
  | .push (.delimiter m h) s => pushHandler (compile s) (reinstalls m) h

theorem compile_correct (s : Stack (OpenFrame Op R) X Y) (w : List Op) (b : Boundary) :
    (compile s).run w b = install s (fun _ _ => true) w b := by
  induction s generalizing w b with
  | done => rfl
  | push f s ih =>
    simp only [Recognizer.run] at ih
    cases f with
    | bind q =>
      cases b with
      | pending => exact ih w .pending
      | returned =>
        change (test q fun v => (compile s).answer ((compile s).join ((compile s).word w) ((compile s).word v)) .returned) = _
        simp only [← (compile s).append, ih, install, follow]
    | delimiter m h =>
      change ((w.foldr (step _ _ _) (initial _ _ _)).2.2 _) = _
      rw [fold_exact]
      simp only [ih, install]

end Koto.OpenHandler.Discard.Recursive
