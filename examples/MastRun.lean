import MastLower

/-! The masks at both ends of a link are derived from the very word
transmitted on the forward pass. The return list contains only sends. -/
namespace Koto.MastRun
open MastFold MastLower MastGate
variable {A W : Type} [DecidableEq A] (c : A → Option W)

def put (b : A → Bool) (e : A × A) (i : A) :=
  if i = e.1 then b e.2 else b i

def replies (t : Shape A) :=
  (edges t).reverse.filter fun e => (c e.1).isSome

def deliver (t : Shape A) (b : A → Bool) := (replies c t).foldl put b

theorem split (l r : Shape A) (b : A → Bool) :
    deliver c (.pair l r) b =
      deliver c l (deliver c r (if (c (host r)).isSome then put b (host r,host l) else b)) := by
  cases h : (c (host r)).isSome <;> simp [deliver,replies,edges,h]

theorem localOnly (t : Shape A) (b : A → Bool) (i) (no : ¬ part i t) :
    deliver c t b i = b i := by
  induction t generalizing b with
  | leaf => rfl
  | pair l r il ir =>
    have n : i ≠ host r := fun e => no (.inr (e.symm ▸ inside _))
    rw [split,il _ (fun a => no (.inl a)),ir _ (fun a => no (.inr a))]
    split <;> simp [put,n]

theorem propagate (t : Shape A) (u : Unique t) (b : A → Bool) (v : Bool)
    (a : b (host t) = v) (init : ∀ i, part i t → i ≠ host t → b i = false)
    (live : v → ∀ i j, (i,j) ∈ edges t → (c i).isSome) :
    ∀ i, part i t → deliver c t b i = v := by
  induction t generalizing b with
  | leaf i =>
    intro j h
    rw [show j = i from h]
    exact a
  | pair l r il ir =>
    obtain ⟨ul,ur,sep⟩ := u
    have n : host r ≠ host l := fun e => sep _ (inside l) (e ▸ inside r)
    let k := if (c (host r)).isSome then put b (host r,host l) else b
    have right : k (host r) = v := by
      unfold k
      split
      · simpa only [put,ite_true,host] using a
      next no =>
        have fv : v = false := Bool.eq_false_iff.mpr fun h =>
          no (live h _ (host l) (by simp [edges]))
        exact (init _ (.inr (inside _)) n).trans fv.symm
    have keep (i) (m : part i l) : deliver c r k i = b i := by
      rw [localOnly c r k i (sep i m)]
      have ne : i ≠ host r := fun e => sep i m (e.symm ▸ inside _)
      unfold k
      split <;> simp [put,ne]
    intro i m
    rw [split]
    cases m with
    | inl p =>
      exact il ul _ ((keep _ (inside l)).trans a)
        (fun j h ne => (keep j h).trans (init j (.inl h) ne))
        (fun h i j e => live h i j (by simp [edges,e])) i p
    | inr p =>
      rw [localOnly c l _ i (fun h => sep i h p)]
      refine ir ur k right ?_ (fun h i j e => live h i j (by simp [edges,e])) i p
      intro j h ne
      have f := init j (.inr h) (fun e => sep _ (inside l) (e ▸ h))
      unfold k
      split <;> simp [put,ne,f]

variable [DecidableEq W] (want : W → Bool) (x : A → W) (t : Shape A)

def cache := gather t (fun i => tag want (x i))

def vote := (cache want x t (host t)).isSome

def output := deliver (cache want x t) t (fun i => decide (i = host t) && vote want x t)

theorem execute (u : Unique t) (i) (m : part i t) :
    output want x t i = true ↔ ∃ w, want w ∧ ∀ j, part j t → x j = w := by
  have eq : cache want x t (host t) = key want t x :=
    parent want x t u _ (fun _ _ => rfl)
  have iff : vote want x t ↔ ∃ w, want w ∧ ∀ j, part j t → x j = w := by
    simp only [vote,eq,Option.isSome_iff_exists,uniform]
  refine Iff.trans (iff_of_eq (congrArg (· = true)
    (propagate (cache want x t) t u _ (vote want x t) (by simp)
      (fun j _ n => by simp [n]) ?_ i m))) iff
  intro h j k e
  obtain ⟨w,ok,all⟩ := iff.mp h
  obtain ⟨s,_,_,sub,reg⟩ := saved want x t u _ (fun _ _ => rfl) j k e
  exact Option.isSome_iff_exists.mpr ⟨w,reg.trans ((uniform _ _ _ _).mpr
    ⟨ok,fun a ma => all a (sub a ma)⟩)⟩

end Koto.MastRun
