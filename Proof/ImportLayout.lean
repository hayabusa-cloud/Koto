import Proof.Phase

/-! One scan of the call indices. Sharing a slot is possible at every
    rotation of a schedule only if its period divides every reuse distance. -/
namespace Koto.UtilityBinding

structure Layout where
  calls : Nat
  gaps : Nat
  first : Array (Option Nat)

namespace Layout

def add (s : Layout) (slot : Nat) : Layout :=
  match s.first[slot]?.join with
  | some i => ⟨s.calls + 1, Nat.gcd s.gaps (s.calls - i), s.first⟩
  | none => ⟨s.calls + 1, s.gaps, s.first.setIfInBounds slot (some s.calls)⟩

def scan (n : Nat) (js : List Nat) : Layout :=
  js.foldl add ⟨0,0,Array.replicate n none⟩

def divisor (s : Layout) := Nat.gcd s.calls s.gaps

def Aligned (js : List Nat) (d : Nat) :=
  ∀ i j a : Nat, js[i]? = some a → js[j]? = some a → i % d = j % d

private theorem old {js : List Nat} {i a : Nat} (h : js[i]? = some a) (b : Nat) :
    (js ++ [b])[i]? = some a := by
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]

private theorem cases_last {js : List Nat} {i a b : Nat} (h : (js ++ [b])[i]? = some a) :
    js[i]? = some a ∨ i = js.length ∧ b = a := by
  by_cases hi : i < js.length
  · exact Or.inl (by rwa [List.getElem?_append_left hi] at h)
  · rw [List.getElem?_append_right (by omega),List.getElem?_singleton] at h
    split at h
    · exact Or.inr ⟨by omega,Option.some.inj h⟩
    · contradiction

private theorem aligned_last (js : List Nat) (b d : Nat) :
    Aligned (js ++ [b]) d ↔ Aligned js d ∧
      ∀ i, js[i]? = some b → i % d = js.length % d := by
  constructor
  · intro h
    exact ⟨fun i j a l r => h i j a (old l b) (old r b),
      fun i l => h i js.length b (old l b) (by simp)⟩
  · rintro ⟨prev,last⟩ i j a l r
    rcases cases_last l with p | ⟨rfl,rfl⟩ <;> rcases cases_last r with q | ⟨rfl,eq⟩
    · exact prev i j a p q
    · exact last i (eq.symm ▸ p)
    · exact (last j q).symm
    · rfl

structure Correct (s : Layout) (n : Nat) (js : List Nat) : Prop where
  count : s.calls = js.length
  size : s.first.size = n
  sound : ∀ a i : Nat, s.first[a]?.join = some i → js[i]? = some a
  covers : ∀ i a : Nat, js[i]? = some a → ∃ j, s.first[a]?.join = some j
  distances (d : Nat) : d ∣ s.gaps ↔ Aligned js d

private theorem extend {js : List Nat} {s : Layout} (h : Correct s n js) (lt : a < n) :
    Correct (s.add a) n (js ++ [a]) := by
  unfold add
  cases e : s.first[a]?.join with
  | none =>
    have inside : a < s.first.size := h.size.symm ▸ lt
    refine ⟨by simp [h.count],by simp [h.size],?_,?_,?_⟩
    · intro b i found
      by_cases eq : a = b
      · subst b
        simp [inside,h.count] at found
        rw [← found]
        simp
      · exact old (h.sound b i (by simpa [Array.getElem?_setIfInBounds_ne eq] using found)) a
    · intro i b hit
      by_cases eq : a = b
      · subst b
        exact ⟨s.calls,by simp [inside]⟩
      · rcases cases_last hit with prev | ⟨_,same⟩
        · simpa [Array.getElem?_setIfInBounds_ne eq] using h.covers _ _ prev
        · contradiction
    · intro d
      rw [aligned_last]
      refine ⟨fun ok => ⟨(h.distances d).mp ok,?_⟩,fun ok => (h.distances d).mpr ok.1⟩
      intro i hit
      obtain ⟨_,eq⟩ := h.covers _ _ hit
      simp [e] at eq
  | some j =>
    have atJ := h.sound a j e
    have ltJ := (List.getElem?_eq_some_iff.mp atJ).choose
    refine ⟨by simp [h.count],h.size,fun b i known => old (h.sound b i known) a,?_,?_⟩
    · intro i b hit
      rcases cases_last hit with prev | ⟨_,rfl⟩
      · exact h.covers _ _ prev
      · exact ⟨j,e⟩
    · intro d
      simp only [h.count,Nat.dvd_gcd_iff,h.distances,aligned_last]
      constructor
      · rintro ⟨prev,k,hk⟩
        have eq : j % d = js.length % d :=
          Nat.mod_eq_mod_iff.mpr ⟨k,0,by rw [Nat.mul_comm,← hk]; omega⟩
        exact ⟨prev,fun i found => (prev i j a found atJ).trans eq⟩
      · exact fun ⟨prev,last⟩ => ⟨prev,Phase.dvd_sub (last j atJ).symm⟩

theorem correct {js : List Nat} (bounds : ∀ a ∈ js, a < n) :
    Correct (scan n js) n js := by
  suffices ∀ xs : List Nat, (∀ a ∈ xs, a < n) → Correct (scan n xs.reverse) n xs.reverse by
    simpa using this js.reverse (by simpa using bounds)
  intro xs
  induction xs with
  | nil =>
    intro _
    refine ⟨rfl,by simp [scan],?_,?_,?_⟩
    · intro a i
      by_cases lt : a < n <;> simp [scan,lt]
    · simp
    · simp [scan,Aligned]
  | cons b xs ih =>
    intro bound
    have prev := ih (fun a h => bound a (by simp [h]))
    simpa only [List.reverse_cons,scan,List.foldl_append,List.foldl_cons,List.foldl_nil]
      using extend prev (bound b (by simp))

theorem divides {js : List Nat} (bounds : ∀ a ∈ js, a < n) (d : Nat) :
    d ∣ (scan n js).divisor ↔ d ∣ js.length ∧ Aligned js d := by
  rw [divisor,Nat.dvd_gcd_iff,(correct bounds).count,(correct bounds).distances]

end Layout
end Koto.UtilityBinding
