import Proof.Lifetime

/-! Delayed interpretation. A packet may be delivered repeatedly under
different installations. The pending destination and action are metadata.
A delivery reads the transport copy, never the lender's retired storage. -/
namespace Koto.Transit

universe u
variable {L : Type u} {A X : Type} {W : L → Type}

structure Kit (L : Type u) (A X : Type) (W : L → Type) where
  rep : ∀ l, W l → X → Prop
  unit : A
  thenDo : A → A → A
  act : A → X → X
  idle : ∀ x, act unit x = x
  chain : ∀ a b x, act (thenDo a b) x = act b (act a x)
  translate : ∀ i j, A → W i → W j
  valid : ∀ i j a w x, rep i w x → rep j (translate i j a w) (act a x)

inductive Event (L : Type u) (A : Type) where
  | install (destination : L) (action : A)
  | host (e : Lifetime.Event)
  | deliver

abbrev Route (L : Type u) (A : Type) := L × A
abbrev Code (L : Type u) (A : Type) := List (Route L A)

def hosts : List (Event L A) → List Lifetime.Event
  | [] => []
  | .host e :: xs => e :: hosts xs
  | _ :: xs => hosts xs

def reads : List (Event L A) → Nat
  | [] => 0
  | .deliver :: xs => reads xs + 1
  | _ :: xs => reads xs

variable (k : Kit L A X W)

def install (r : Route L A) (j : L) (a : A) : Route L A := (j,k.thenDo r.2 a)

/-- The emitter takes no packet as input. A route in the emitted code
requests one direct conversion from the immutable transport slot. -/
def emit : Route L A → List (Event L A) → Code L A × Route L A
  | r, [] => ([],r)
  | r, .install j a :: xs => emit (install k r j a) xs
  | r, .host _ :: xs => emit r xs
  | r, .deliver :: xs => let rest := emit r xs; (r :: rest.1,rest.2)

def run (loans : Lifetime.Loans) :
    Lifetime.State → Route L A → List (Event L A) →
      Option (Code L A × Route L A × Lifetime.State)
  | s, r, [] => some ([],r,s)
  | s, r, .install j a :: xs => run loans s (install k r j a) xs
  | s, r, .host e :: xs =>
    (Lifetime.advance loans s e).bind fun t => run loans t r xs
  | s, r, .deliver :: xs =>
    (run loans s r xs).map fun t => (r :: t.1,t.2)

variable {loans : Lifetime.Loans} {s t : Lifetime.State}
  {r q : Route L A} {xs : List (Event L A)} {code : Code L A}

theorem accepts : run k loans s r xs = some (code,q,t) ↔
    emit k r xs = (code,q) ∧ Lifetime.Run loans s (hosts xs) t := by
  rw [← Lifetime.execute_iff]
  induction xs generalizing s r code with
  | nil => simp [emit,run,hosts,Lifetime.execute,and_assoc]
  | cons x xs ih =>
    cases x with
    | install => exact ih
    | host e =>
      simp only [run,hosts,emit,Lifetime.execute]
      cases Lifetime.advance loans s e <;> simp [ih]
    | deliver =>
      cases code with
      | nil => simp [run,emit,Option.map_eq_some_iff]
      | cons x l =>
        simp only [run,hosts,emit,Option.map_eq_some_iff, Prod.mk.injEq,
          List.cons.injEq]
        constructor
        · rintro ⟨⟨c,u,v⟩,h,eq⟩
          simp only [Prod.mk.injEq] at eq
          obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := eq
          obtain ⟨he,hs⟩ := ih.mp h
          simp [he,hs]
        · rintro ⟨he,hs⟩
          obtain ⟨⟨rfl,hc⟩,hq⟩ := he
          exact ⟨(l,q,t),ih.mpr ⟨Prod.ext hc hq,hs⟩,⟨rfl,rfl⟩,rfl⟩

theorem resume (r : Route L A) (xs ys : List (Event L A)) :
    emit k r (xs ++ ys) =
      let a := emit k r xs
      let b := emit k a.2 ys
      (a.1 ++ b.1,b.2) := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [List.cons_append,emit,ih]

def eval (i : L) (w : W i) (code : Code L A) : List (Sigma W) :=
  code.map fun r => ⟨r.1,k.translate i r.1 r.2 w⟩

/-- The reference interpreter changes the logical contents immediately. -/
def eager : L → X → List (Event L A) → List (L × X) × (L × X)
  | j, x, [] => ([],(j,x))
  | _, x, .install j a :: xs => eager j (k.act a x) xs
  | j, x, .host _ :: xs => eager j x xs
  | j, x, .deliver :: xs => let rest := eager j x xs; ((j,x) :: rest.1,rest.2)

inductive Rel : List (Sigma W) → List (L × X) → Prop where
  | nil : Rel [] []
  | cons : k.rep j w x → Rel ws ys → Rel (⟨j,w⟩ :: ws) ((j,x) :: ys)

theorem fusion {i : L} {w : W i} {x : X} (h : k.rep i w x)
    (r : Route L A) (xs : List (Event L A)) :
    let out := emit k r xs
    let spec := eager k r.1 (k.act r.2 x) xs
    Rel k (eval k i w out.1) spec.1 ∧
      (out.2.1,k.act out.2.2 x) = spec.2 ∧ out.1.length = reads xs := by
  induction xs generalizing r with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | cons e xs ih =>
    cases e with
    | host => exact ih r
    | install j a =>
      simpa only [emit,eager,reads,install,k.chain] using ih (install k r j a)
    | deliver =>
      obtain ⟨ok,last,cost⟩ := ih r
      exact ⟨.cons (k.valid _ _ _ _ _ h) ok,last,congrArg Nat.succ cost⟩

theorem safety {i : L} {w : W i} {x : X} (h : k.rep i w x)
    (ok : run k loans s (i,k.unit) xs = some (code,q,t))
    (safe : Lifetime.Safe loans s) :
    Rel k (eval k i w code) (eager k i x xs).1 ∧ code.length = reads xs ∧
      Lifetime.Safe loans t ∧
      ∀ key ∈ s.live, ∀ resource ∈ loans key, resource ∈ t.retired →
        Lifetime.Event.cqe key false ∈ hosts xs := by
  obtain ⟨he,hr⟩ := (accepts k).mp ok
  have v := fusion k h (i,k.unit) xs
  simp only [he,k.idle] at v
  exact ⟨v.1,v.2.2,hr.preserves_safe safe,fun _ live _ loan =>
    Lifetime.retirement_requires_terminal hr safe live loan⟩

end Koto.Transit
