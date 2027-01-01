import ConvoyOrder

/-! Any executable closed block can be permanently scheduled first.
Deleting those fields from an arbitrary witness preserves all the
remaining deposits. A failed suffix never forces another block choice. -/
namespace Koto.ConvoyLink
open ConvoyOrder
variable {A : Type} (needs : A → List A)

def Works (p : List A) : List A → Prop
  | [] => True
  | x::xs => needs x ⊆ xs.take 1 ++ x::p ∧ Works (x::p) xs

theorem fits (p : List A) (x : A) (xs : List A) :
    Works needs p (x::xs) ↔ Fits needs (x::p) x xs := by
  induction xs generalizing x p with
  | nil => simp [Works,Fits]
  | cons y ys ih =>
    rw [Works,Fits,ih]
    rfl

theorem project (keep : A → Bool) {p q xs : List A} (more : p ⊆ q)
    (paid : ∀ i, keep i = false → i ∈ q) (good : Works needs p xs) :
    Works needs q (xs.filter keep) := by
  induction xs generalizing p q with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := good
    rw [List.filter_cons]
    split
    · apply And.intro
      · intro a h
        rcases List.mem_append.mp (head h) with m|m
        · cases xs with
          | nil => cases m
          | cons y ys =>
            have e : a = y := List.mem_singleton.mp m
            subst a
            cases eq : keep y with
            | false => exact List.mem_append_right _ (.tail _ (paid y eq))
            | true => simp [eq]
        · exact List.mem_append_right _ (by
            rcases List.mem_cons.mp m with rfl|r
            · exact .head _
            exact .tail _ (more r))
      exact ih (fun i h => by
        rcases List.mem_cons.mp h with rfl|m
        · exact .head _
        exact .tail _ (more m)) (fun i h => .tail _ (paid i h)) tail
    next gone =>
      exact ih (fun i h => by
        rcases List.mem_cons.mp h with rfl|m
        · exact paid _ (by simpa using gone)
        exact more m) paid tail

theorem glue {xs p ys : List A} (left : Works needs p xs)
    (right : Works needs (xs ++ p) ys) : Works needs p (xs ++ ys) := by
  induction xs generalizing p with
  | nil => exact right
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := left
    apply And.intro
    · intro i mem
      rcases List.mem_append.mp (head mem) with m|m
      · apply List.mem_append_left
        cases xs with
        | nil => cases m
        | cons y zs => exact m
      exact List.mem_append_right _ m
    apply ih tail
    have fixed : ys.filter (fun _ => true) = ys := List.filter_eq_self.mpr (by simp)
    simpa only [fixed] using project needs (fun _ => true)
      (show x::(xs ++ p) ⊆ xs ++ x::p from List.perm_middle.symm.subset)
      (by simp) right

variable [DecidableEq A]
def rest (g block : List A) := g.filter fun a => decide (a ∉ block)

def Feasible (p g : List A) := ∃ xs, xs.Perm g ∧ Works needs p xs

theorem split {g block : List A} (clean : g.Nodup) (once : block.Nodup)
    (inG : block ⊆ g) : (block ++ rest g block).Perm g := by
  have good : (rest g block).Nodup := clean.sublist List.filter_sublist
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨once,good,?_⟩) clean).mpr
  · intro i
    simp only [List.mem_append,rest,List.mem_filter,decide_eq_true_eq]
    by_cases h : i ∈ block
    · simp [h,inG h]
    simp [h]
  intro i m j r e
  subst j
  exact (of_decide_eq_true (List.mem_filter.mp r).2) m

theorem commit {p g block : List A} (clean : g.Nodup) (once : block.Nodup)
    (inG : block ⊆ g) (ready : Works needs p block) :
    Feasible needs p g ↔ Feasible needs (block ++ p) (rest g block) := by
  constructor
  · rintro ⟨xs,perm,good⟩
    exact ⟨rest xs block,perm.filter _,project needs _
      (fun _ m => List.mem_append_right _ m)
      (by intro a h; exact List.mem_append_left _ (by simpa using h)) good⟩
  rintro ⟨xs,perm,good⟩
  exact ⟨block ++ xs,(perm.append_left block).trans (split clean once inG),
    glue needs ready good⟩

def walk (p : List A) (x : A) : Nat → Option (List A)
  | 0 => none
  | n+1 => match next needs (x::p) x with
    | none => some [x]
    | some y => do
      if (needs x).all (fun i => decide (i ∈ y::x::p)) then
        return x :: (← walk (x::p) y n)
      else none

theorem walked (n : Nat) (p : List A) (x : A) {xs : List A}
    (h : walk needs p x n = some xs) : ∃ ys, xs = x::ys ∧ Works needs p xs := by
  induction n generalizing x p xs with
  | zero => cases h
  | succ n ih =>
    rw [walk] at h
    cases e : next needs (x::p) x with
    | none =>
      simp [e] at h
      subst xs
      exact ⟨[],rfl,⟨(exhausted _ _ _).mp e,trivial⟩⟩
    | some y =>
      simp [e] at h
      obtain ⟨check,h⟩ := h
      obtain ⟨tail,w,eq⟩ := Option.bind_eq_some_iff.mp h
      simp at eq
      obtain ⟨zs,rfl,good⟩ := ih _ _ w
      subst xs
      exact ⟨_,rfl,⟨fun i m => by simpa using check i m,good⟩⟩

theorem initial (x : A) (xs p : List A) (ok : Works needs p (x::xs))
    (n : Nat) (fuel : xs.length < n) :
    ∃ ys, walk needs p x n = some ys ∧ ys.IsPrefix (x::xs) := by
  induction xs generalizing x p n with
  | nil =>
    cases n with
    | zero => omega
    | succ n =>
      have h := (exhausted needs (x::p) x).mpr (show needs x ⊆ x::p from ok.1)
      exact ⟨[x],by simp [walk,h],List.prefix_refl _⟩
  | cons y ys ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨front,good⟩ := ok
      have step : needs x ⊆ y::x::p := front
      cases e : next needs (x::p) x with
      | none => exact ⟨[x],by simp [walk,e],⟨y::ys,rfl⟩⟩
      | some z =>
        have m := List.mem_of_find?_eq_some e
        have ne : z ∉ x::p := by unfold next at e; simpa using List.find?_some e
        have eq := (List.mem_cons.mp (step m)).resolve_right ne
        subst z
        obtain ⟨ts,path,rest',cut⟩ := ih y _ good n (by simp at fuel; exact fuel)
        have check : (needs x).all (fun i => decide (i ∈ y::x::p)) = true :=
          List.all_eq_true.mpr (fun i h => decide_eq_true (step h))
        refine ⟨x::ts,?_,⟨rest',by rw [List.cons_append,cut]⟩⟩
        rw [walk,e]
        simp only [check,↓reduceIte,path]
        rfl

def start (p g : List A) (x : A) : Option (List A) := do
  let xs ← walk needs p x g.length
  if xs.Nodup ∧ xs ⊆ g then some xs else none

def select (p g : List A) := g.findSome? (start needs p g)

theorem selected {p g xs : List A} (ok : select needs p g = some xs) :
    xs ≠ [] ∧ xs.Nodup ∧ xs ⊆ g ∧ Works needs p xs := by
  obtain ⟨_,_,_,_,h,_⟩ := List.findSome?_eq_some_iff.mp ok
  obtain ⟨block,w,good⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tail,rfl,ready⟩ := walked _ _ _ _ w
  split at good
  next clean => cases good; exact ⟨by simp,clean.1,clean.2,ready⟩
  contradiction

theorem progress {p g : List A} (clean : g.Nodup) (ne : g ≠ [])
    (good : Feasible needs p g) : select needs p g ≠ none := by
  intro no
  obtain ⟨xs,perm,ok⟩ := good
  cases xs with
  | nil => exact ne perm.nil_eq.symm
  | cons x xs =>
    have h := List.findSome?_eq_none_iff.mp no x (perm.subset (.head _))
    obtain ⟨ys,w,cut⟩ := initial needs x xs p ok g.length (by rw [← perm.length_eq]; simp)
    have once := (perm.symm.nodup clean).sublist cut.sublist
    have sub := cut.subset.trans perm.subset
    simp [start,w,once,sub] at h

def assemble (p g : List A) : Nat → Option (List A)
  | 0 => if g = [] then some [] else none
  | n+1 =>
    if g = [] then some [] else do
      let block ← select needs p g
      return block ++ (← assemble (block ++ p) (rest g block) n)

theorem output {p g xs : List A} (clean : g.Nodup) (n : Nat)
    (ok : assemble needs p g n = some xs) : xs.Perm g ∧ Works needs p xs := by
  induction n generalizing p g xs with
  | zero =>
    rw [assemble] at ok
    split at ok
    next e => cases ok; subst g; exact ⟨.refl _,trivial⟩
    contradiction
  | succ n ih =>
    rw [assemble] at ok
    split at ok
    next e => cases ok; subst g; exact ⟨.refl _,trivial⟩
    obtain ⟨b,chosen,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,once,sub,ready⟩ := selected _ chosen
    obtain ⟨ys,tail,eq⟩ := Option.bind_eq_some_iff.mp h
    have equal : b ++ ys = xs := Option.some.inj eq
    subst xs
    obtain ⟨perm,good⟩ := ih (clean.sublist List.filter_sublist) tail
    exact ⟨(perm.append_left b).trans (split clean once sub),glue needs ready good⟩

theorem success {p g : List A} (clean : g.Nodup) (n : Nat) (fuel : g.length ≤ n)
    (ok : Feasible needs p g) : ∃ xs, assemble needs p g n = some xs := by
  induction n generalizing p g with
  | zero =>
    have eq : g = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fuel)
    exact ⟨[],by simp [assemble,eq]⟩
  | succ n ih =>
    by_cases eq : g = []
    · exact ⟨[],by simp [assemble,eq]⟩
    have h := progress needs clean eq ok
    cases chose : select needs p g with
    | none => contradiction
    | some b =>
      obtain ⟨ne,once,sub,ready⟩ := selected _ chose
      have smaller : (rest g b).length ≤ n := by
        have e := (split clean once sub).length_eq
        rw [List.length_append] at e
        have l : b.length ≠ 0 := fun z => ne (List.length_eq_zero_iff.mp z)
        omega
      have restOK := (commit needs clean once sub ready).mp ok
      obtain ⟨ys,run⟩ := ih (clean.sublist List.filter_sublist) smaller restOK
      change assemble needs (b ++ p) (rest g b) n = some ys at run
      exact ⟨b ++ ys,by simp [assemble,eq,chose,run]⟩

def plan (g : List A) : Option (A × List A) :=
  match assemble needs [] g g.length with
  | some (x::xs) => some (x,xs)
  | _ => none

theorem planned {g : List A} (clean : g.Nodup) {x : A} {xs : List A}
    (h : plan needs g = some (x,xs)) : (x::xs).Perm g ∧ Fits needs [x] x xs := by
  unfold plan at h
  split at h
  next a l eq =>
    cases h
    obtain ⟨perm,valid⟩ := output needs clean _ eq
    exact ⟨perm,(fits _ [] _ _).mp valid⟩
  contradiction

theorem rejection {g : List A} (clean : g.Nodup) :
    plan needs g = none ↔ ¬ ∃ x xs, (x::xs).Perm g ∧ Fits needs [x] x xs := by
  constructor
  · rintro no ⟨x,xs,perm,valid⟩
    obtain ⟨ys,ok⟩ := success needs clean g.length (Nat.le_refl _)
      (show Feasible needs [] g from ⟨_,perm,(fits _ [] _ _).mpr valid⟩)
    cases ys with
    | nil =>
      have e := (output needs clean _ ok).1.nil_eq
      have n := perm.length_eq
      rw [← e] at n
      simp at n
    | cons a l => simp [plan,ok] at no
  intro no
  cases e : plan needs g with
  | none => rfl
  | some pair =>
    obtain ⟨x,xs⟩ := pair
    exact False.elim (no ⟨x,xs,planned _ clean e⟩)

end Koto.ConvoyLink
