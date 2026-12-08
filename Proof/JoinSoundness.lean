import Proof.JoinSelection

/-! Correspondence to the two-edge source semantics for every nested,
    named join in the finite endpoint language. -/
namespace Koto.JoinSoundness

open JoinArguments (Scope Source advance)
open OwnedSurface (programAt)
open Surface (EnvModels specialize)

structure Same (s : Scope) (x y : Surface.Program) : Prop where
  residual : ∀ env, EnvModels env s.values → specialize x env = specialize y env
  contract : ∀ forbidden state, Surface.infer forbidden x s.values state = Surface.infer forbidden y s.values state

/-- Both source forms must resolve in exactly the same lexical environments.
    Where they do, they determine the same residual for every typed valuation. -/
def Equivalent (s : Scope) (p q : OwnedSurface.Source) : Prop :=
  ∀ lex, Option.Rel (Same s) (programAt lex p) (programAt lex q)

private theorem map_rel {R : α → β → Prop} {S : γ → δ → Prop} (f : α → γ) (g : β → δ)
    (rel : Option.Rel R x y) (next : ∀ {p q}, R p q → S (f p) (g q)) :
    Option.Rel S (x.map f) (y.map g) := by
  cases rel with
  | none => exact .none
  | some h => exact .some (next h)

private theorem equivalence_trans (left : Equivalent s p q) (right : Equivalent s q r) :
    Equivalent s p r := by
  intro lex
  have hl := left lex
  have hr := right lex
  generalize programAt lex p = a at *
  generalize programAt lex q = b at *
  generalize programAt lex r = c at *
  cases hl with
  | none => cases hr; exact .none
  | some h => cases hr with
    | some h' => exact .some ⟨fun env m => (h.residual env m).trans (h'.residual env m),
      fun forbid state => (h.contract forbid state).trans (h'.contract forbid state)⟩

private theorem frame_congr (typed : advance s l = some inner)
    (opened : OwnedSurface.openLine lex l = some f) (tail : Same inner p q) :
    Same s (f.surface p) (f.surface q) := by
  constructor
  · intro env model
    have shape := OwnedSurface.openLine_surface opened
    cases l with
    | move dst src =>
      cases h : s.owners.lookup src <;> simp [advance,h] at typed
      subst inner
      rw [shape]; exact tail.residual env model
    | define n e =>
      cases h : e.infer s.values with
      | none => simp [advance,h] at typed
      | some ty =>
        simp [advance,h] at typed
        subst inner
        obtain ⟨v,ev,vt⟩ := Surface.Expr.eval_typed h model
        subst ty
        rw [shape]
        simpa [specialize,ev] using tail.residual _ (model.extend n v)
    | recv ty binder =>
      cases binder with
      | none =>
        cases Option.some.inj typed
        rw [shape]
        simp only [specialize,tail.residual env model]
      | some n =>
        cases Option.some.inj typed
        rw [shape]
        cases ty with
        | unit => simp only [specialize,tail.residual _ (model.extend n .unit)]
        | bool => simp only [specialize,tail.residual _ (model.extend n (.bool true)),tail.residual _ (model.extend n (.bool false))]
    | release =>
      cases Option.some.inj typed
      obtain ⟨r,eq⟩ := shape
      rw [eq]; simp only [specialize,tail.residual env model]
    | send | close =>
      cases Option.some.inj typed
      rw [shape]; simp only [specialize,tail.residual env model]
  · intro forbidden state
    have shape := OwnedSurface.openLine_surface opened
    cases l with
    | move dst src =>
      cases h : s.owners.lookup src <;> simp [advance,h] at typed
      subst inner
      rw [shape]; exact tail.contract forbidden state
    | define n e =>
      cases h : e.infer s.values with
      | none => simp [advance,h] at typed
      | some ty =>
        simp [advance,h] at typed
        subst inner
        rw [shape]
        have eq : Surface.infer forbidden p ((n,ty)::s.values) state =
            Surface.infer forbidden q ((n,ty)::s.values) state := tail.contract forbidden state
        simp only [Surface.infer,h,Option.bind_some,eq]
    | recv ty binder =>
      cases binder with
      | none =>
        cases Option.some.inj typed
        rw [shape]; simp only [Surface.infer,funext (tail.contract forbidden)]
      | some n =>
        cases Option.some.inj typed
        have eq : Surface.infer forbidden p ((n,ty)::s.values) =
            Surface.infer forbidden q ((n,ty)::s.values) := funext (tail.contract forbidden)
        rw [shape]; simp only [Surface.infer,eq]
    | release =>
      cases Option.some.inj typed
      obtain ⟨r,eq⟩ := shape
      rw [eq]; simp only [Surface.infer,funext (tail.contract forbidden)]
    | send | close =>
      cases Option.some.inj typed
      rw [shape]; simp only [Surface.infer,funext (tail.contract forbidden)]

private theorem seq_congr (typed : advance s l = some inner) (tail : Equivalent inner p q) :
    Equivalent s (.seq l p) (.seq l q) := by
  intro lex
  rw [OwnedSurface.program_seq,OwnedSurface.program_seq]
  cases hf : OwnedSurface.openLine lex l with
  | none => exact .none
  | some f => exact map_rel f.surface f.surface (tail f.env) (fun h => frame_congr typed hf h)

private theorem branch_congr (yes : Equivalent s a b) (no : Equivalent s c d) :
    Equivalent s (.branch t a c) (.branch t b d) := by
  intro lex
  rw [OwnedSurface.program_branch,OwnedSurface.program_branch]
  apply JoinArguments.bind_rel (yes lex)
  intro x y h
  apply JoinArguments.bind_rel (no lex)
  intro u v k
  apply Option.Rel.some
  constructor
  · intro env model
    cases he : t.eval env with
    | none => simp [specialize,he]
    | some val =>
      cases val with
      | unit => simp [specialize,he]
      | bool bit => cases bit <;> simp [specialize,he,h.residual env model,k.residual env model]
  · intro forbid state
    simp only [Surface.infer,h.contract forbid state,k.contract forbid state]

private theorem prefix_congr {ls : List OwnedSurface.Line} (progress : ls.foldlM advance s = some inner) (tail : Equivalent inner p q) :
    Equivalent s (ls.foldr .seq p) (ls.foldr .seq q) := by
  induction ls generalizing s with
  | nil => cases Option.some.inj progress; exact tail
  | cons l ls ih =>
    obtain ⟨next,step,rest⟩ := Option.bind_eq_some_iff.mp progress
    exact seq_congr step (ih rest)

private theorem same_body (test : t.infer s.values = some .bool)
    (names : JoinArguments.extend s ps = some inner) (ys : JoinArguments.arguments s ps y = some left)
    (ns : JoinArguments.arguments s ps n = some right) (body : OwnedSurface.Source) :
    Equivalent s (JoinArguments.separate t ps left right body) (JoinSelection.build t ps left right body) := by
  intro lex
  have existsEq := JoinSelection.resolves_build (t:=t) (ps:=ps) (ys:=left) (ns:=right) lex body
  cases ref : programAt lex (JoinArguments.separate t ps left right body) <;>
    cases compact : programAt lex (JoinSelection.build t ps left right body) <;> simp_all
  constructor
  · intro env model
    simpa [ref,compact] using (JoinSelection.specializes_build test names ys ns model lex body).symm
  · intro forbid state
    simpa [ref,compact] using (JoinSelection.infers_build test names ys ns forbid state lex body).symm

/-- A compositional statement for arbitrary subprograms, including failures
    of lexical resolution and arbitrary pending or completed host replies. -/
theorem expansion (p : Source) (s : Scope) :
    Option.Rel (Equivalent s) (JoinArguments.expand s p) (JoinSelection.compact s p) := by
  induction p generalizing s with
  | ret e => exact .some (fun _ => .some ⟨fun _ _ => rfl,fun _ _ => rfl⟩)
  | seq l p ih =>
    cases hs : advance s l with
    | none => simp only [JoinArguments.expand,JoinSelection.compact,JoinArguments.expandWith,hs]; exact .none
    | some inner =>
      simp only [JoinArguments.expand,JoinSelection.compact,JoinArguments.expandWith,hs]
      exact JoinArguments.bind_rel (f:=fun x => some (OwnedSurface.Source.seq l x))
        (g:=fun y => some (OwnedSurface.Source.seq l y)) (ih inner) (fun rel => .some (seq_congr hs rel))
  | branch t y n iy ino =>
    exact JoinArguments.bind_rel (iy s) (fun hy => JoinArguments.bind_rel (ino s)
      (fun hn => .some (branch_congr hy hn)))
  | join t ps ys ns p ih =>
    by_cases typed : t.infer s.values = some .bool
    · simp only [JoinArguments.expand,JoinSelection.compact,JoinArguments.expandWith,typed,ite_true]
      cases hi : JoinArguments.extend s ps with
      | none => exact .none
      | some inner =>
        cases hl : JoinArguments.arguments s ps ys with
        | none => exact .none
        | some left =>
          cases hr : JoinArguments.arguments s ps ns with
          | none => exact .none
          | some right =>
            apply JoinArguments.bind_rel (f:=fun x => some (JoinArguments.separate t ps left right x))
              (g:=fun y => some (JoinSelection.build t ps left right y)) (ih inner)
            intro x y rel
            exact .some (equivalence_trans
              (branch_congr (prefix_congr (JoinArguments.argument_scope hi hl) rel)
                (prefix_congr (JoinArguments.argument_scope hi hr) rel)) (same_body typed hi hl hr y))
    · simp only [JoinArguments.expand,JoinSelection.compact,JoinArguments.expandWith,typed,ite_false]; exact .none


private theorem program_of_elaboration (ok : OwnedSurface.elaborate ds x = some a) :
    programAt (OwnedSurface.inputEnv ds) x = some a := by
  obtain ⟨_,resolved,_⟩ := OwnedSurface.elaborated_paths ok
  simp [programAt,resolved]

private theorem transfer_words (words : JoinSelection.SameWords p q)
    (ok : OwnedSurface.elaborate ds p = some x) (target : programAt (OwnedSurface.inputEnv ds) q = some y) :
    OwnedSurface.elaborate ds q = some y := by
  apply OwnedSurface.elaborate_of_words (OwnedSurface.inputs_nodup ok) target
  intro path w member
  obtain ⟨route,hr⟩ := (words w).mpr ⟨path,member⟩
  exact OwnedSurface.accepted_word ok hr

private theorem owned_congr (words : JoinSelection.SameWords p q) (eq : Equivalent ⟨[],ds⟩ p q) :
    Option.Rel (Same ⟨[],ds⟩) (OwnedSurface.elaborate ds p) (OwnedSurface.elaborate ds q) := by
  have resolved := eq (OwnedSurface.inputEnv ds)
  cases left : OwnedSurface.elaborate ds p with
  | none =>
    cases right : OwnedSurface.elaborate ds q with
    | none => exact .none
    | some y =>
      rw [program_of_elaboration right] at resolved
      cases hp : programAt (OwnedSurface.inputEnv ds) p with
      | none => rw [hp] at resolved; cases resolved
      | some x =>
        have applied := transfer_words (fun w => (words w).symm) right hp
        simp [left] at applied
  | some x =>
    rw [program_of_elaboration left] at resolved
    cases hq : programAt (OwnedSurface.inputEnv ds) q with
    | none => rw [hq] at resolved; cases resolved
    | some y =>
      rw [hq] at resolved
      rw [transfer_words words left hq]
      exact resolved

/-- The two ownership elaborators have exactly the same admission domain.
    Their ordinary endpoints give the same all-arm judgment and closed residual. -/
theorem elaboration (ds : OwnedSurface.Inputs) (p : Source) :
    Option.Rel (Same ⟨[],ds⟩) (JoinArguments.elaborate ds p) (JoinSelection.elaborate ds p) := by
  let s : Scope := ⟨[],ds⟩
  have words := JoinSelection.original_words p s
  have eq := expansion p s
  unfold JoinArguments.elaborate JoinSelection.elaborate
  change Option.Rel _ ((JoinArguments.expand s p).bind _) ((JoinSelection.compact s p).bind _)
  generalize JoinArguments.expand s p = a at *
  generalize JoinSelection.compact s p = b at *
  cases eq with
  | none => exact .none
  | some rel =>
    cases words with
    | some paths => exact owned_congr paths rel

/-- Read the complete reference contract directly from a compact certificate. -/
theorem original_contract (ok : JoinSelection.elaborate ds p = some core) :
    ∃ ordinary, JoinArguments.elaborate ds p = some ordinary ∧
      specialize ordinary [] = specialize core [] ∧
      ∀ forbidden state, Surface.check ordinary forbidden state = Surface.check core forbidden state := by
  have rel := elaboration ds p
  rw [ok] at rel
  cases he : JoinArguments.elaborate ds p with
  | none => rw [he] at rel; cases rel
  | some ordinary =>
    rw [he] at rel
    cases rel with
    | some eq =>
      exact ⟨ordinary,rfl,eq.residual [] Surface.EnvModels.empty,
        fun forbidden state => by simp only [Surface.check,eq.contract forbidden state]⟩

end Koto.JoinSoundness
