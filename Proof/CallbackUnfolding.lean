import Proof.CallbackGraphSearch

/-! Operational correspondence between graph checking and finite unfoldings of a recurring callback. -/

namespace Koto.OpenHandler.Discard.Recursive.Graph
variable {Op Q : Type} {R : Op → Type}

private def atState (g : Graph Op Q) (q : Q) : Tree Op :=
  if g.returns q then .fork .hole .ret else .hole

private def alternatives (g : Graph Op Q) (q : Q) (child : Q → Tree Op) (labels : List Op) : Tree Op :=
  labels.foldr (fun a rest => match g.next q a with
    | none => rest
    | some q' => .fork (.ask a (child q')) rest) (atState g q)

def unfold (g : Graph Op Q) (alphabet : Enumeration Op) : Nat → Q → Tree Op
  | 0, q => atState g q
  | n+1, q => alternatives g q (unfold g alphabet n) alphabet.values

private theorem at_state_check (g : Graph Op Q) (q : Q) (k : Observer Op) :
    (atState g q).check k = true ↔ ∀ b, g.visible (some q) b = true → k [] b = true := by
  cases r : g.returns q <;> simp [atState,r,Tree.check]
  · exact ⟨fun h b => by cases b <;> simp_all [visible],fun h => h .pending rfl⟩
  · exact ⟨fun h b => by cases b <;> simp_all [visible],fun h => ⟨h .pending rfl,h .returned r⟩⟩

private theorem alternatives_check (g : Graph Op Q) (q : Q) (child : Q → Tree Op) (ls : List Op) (k : Observer Op) :
    (alternatives g q child ls).check k = true ↔ (atState g q).check k = true ∧
      ∀ a ∈ ls, ∀ q', g.next q a = some q' → (child q').check (fun w b => k (a::w) b) = true := by
  induction ls with
  | nil => simp [alternatives]
  | cons a ls ih =>
    cases hit : g.next q a with
    | none => simpa [alternatives,hit] using ih
    | some x =>
      simp only [alternatives, List.foldr_cons, hit]
      change (Tree.fork (.ask a (child x)) (alternatives g q child ls)).check k = true ↔ _
      simp [Tree.check,ih,hit,and_left_comm]

/-- Source-generated finite approximations include a pending cut at each state
    and a returning leaf precisely where the callback can return. -/
theorem unfold_exact (g : Graph Op Q) (alphabet : Enumeration Op) (n : Nat) (q : Q) (k : Observer Op) :
    (unfold g alphabet n q).check k = true ↔ ∀ (w : List Op) b, w.length ≤ n →
      g.visible (w.foldl g.step (some q)) b = true → k w b = true := by
  induction n generalizing q k with
  | zero =>
    rw [unfold,at_state_check]
    constructor
    · intro pass w b bound
      have empty : w = [] := by simpa using bound
      subst w; exact pass b
    · exact fun pass b => pass [] b (by simp)
  | succ n ih =>
    rw [unfold,alternatives_check,at_state_check]
    constructor
    · rintro ⟨here,edges⟩ w b bound visible
      cases w with
      | nil => exact here b visible
      | cons a w =>
        have enough : w.length ≤ n := by simpa using bound
        cases hit : g.next q a with
        | none =>
          simp only [List.foldl_cons,step,Option.bind_some,hit,dead] at visible
          cases b <;> contradiction
        | some x =>
          exact (ih x _).mp (edges a (alphabet.covers a) x hit) w b enough
            (by simpa [step,hit] using visible)
    · intro pass
      refine ⟨fun b => pass [] b (by simp),?_⟩
      intro a _ x hit
      apply (ih x _).mpr
      intro w b bound visible
      exact pass (a::w) b (by simpa using bound) (by simpa [step,hit] using visible)

/-- The graph test has the same answer as executing the installed stack on
    every finite unfolding of the possibly nonreturning source. -/
theorem all_unfoldings (g : Graph Op Q) (alphabet : Enumeration Op)
    (s : SavedStack.Stack (SavedStack.OpenFrame Op R) X Y) :
    Accepts g.source s ↔ ∀ n, (Tree.plug s (g.unfold alphabet n g.initial)).check (fun _ _ => true) = true := by
  simp only [Accepts,source,reached,true_and,Tree.check_plug,unfold_exact]
  exact ⟨fun h _ w b _ => h w b,fun h w b => h w.length w b (Nat.le_refl _)⟩

end Koto.OpenHandler.Discard.Recursive.Graph
