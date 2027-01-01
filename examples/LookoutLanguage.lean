import LookoutPlace

/-! A positive language with data-dependent structure. The branch result
is observable. A client may erase it and rerun synthesis on the quotient. -/
namespace Koto.Lookout

variable {W I R Y Z : Type} {P B : W → Prop} {a : W → I → R} {f : W → Y}
  {w v : W} {i : I} {xs ys : List I}

theorem fixed (c : ∀ w, P w → Cert P a f w xs)
    (n : ∀ w, P w → ∀ i, i ∈ xs → Need P a f w i) : Derivable P a f := by
  refine ⟨fun u t => ⟨xs,c u t⟩,?_⟩
  rintro D sub ⟨u,v,p,q,d⟩
  apply Classical.byContradiction
  intro no
  refine d (c u (sub _ p) v (sub _ q) ?_)
  intro j mem
  exact Classical.byContradiction fun ne =>
    no ⟨j,fun t h => n t (sub t h) j mem,u,v,p,q,ne⟩

/-- A visible branch may also be compiled in its original environment.
A certificate for the tagged pair fixes the selected continuation. -/
theorem needOpen {k : Y → W → Z} : Need P a (bind f k) w i ↔
    Need P a f w i ∨ Need P a (k (f w)) w i := by
  constructor
  · intro b
    rcases needBind.mp b with n|n
    · exact .inl n
    · exact .inr fun s c => n s fun u t => c u t.1
  · rintro (n|n) s c
    · exact n s fun u p e => congrArg Prod.fst (c u p e)
    · apply n s
      intro u t e
      have eq := c u t e
      have h : f w = f u := congrArg Prod.fst eq
      have r : k (f w) w = k (f u) u := congrArg Prod.snd eq
      rwa [← h] at r

theorem Derivable.sequence {k : Y → W → Z} (h : Derivable P a f)
    (b : ∀ y, Derivable P a (k y)) : Derivable P a (bind f k) := by
  constructor
  · intro u p
    obtain ⟨s,c⟩ := h.1 u p
    obtain ⟨t,d⟩ := (b (f u)).1 u p
    exact ⟨s++t,joinCert c (fun _ e => d _ e.1)⟩
  · intro D sub diff
    by_cases v : Varies D f
    · obtain ⟨j,n,e⟩ := h.2 D sub v
      exact ⟨j,fun u t => needOpen.mpr (.inl (n u t)),e⟩
    obtain ⟨x,y,bx,by',ne⟩ := diff
    have same (u) (t : D u) : f u = f x := Classical.byContradiction fun d =>
      v ⟨u,x,t,bx,d⟩
    have d : k (f x) x ≠ k (f x) y := by
      intro e
      exact ne (by simp only [bind,same y by',e])
    obtain ⟨j,n,e⟩ := (b (f x)).2 D sub ⟨x,y,bx,by',d⟩
    refine ⟨j,fun u t => needOpen.mpr (.inr ?_),e⟩
    rw [same u t]
    exact n u t

abbrev Bits (I : Type) := I → Bool
abbrev Total (f : Bits I → Y) := Derivable (fun _ => True) (fun w => w) f

inductive Signal (I : Type) : Type → Type 1 where
  | pure {Y : Type} (y : Y) : Signal I Y
  | bit (i : I) : Signal I Bool
  | parity (i j : I) : Signal I Bool
  | pair {Y Z : Type} (l : Signal I Y) (r : Signal I Z) : Signal I (Y × Z)
  | route {Y Z : Type} (l : Signal I Y) (k : Y → Signal I Z) : Signal I (Y × Z)

def Signal.eval : {A : Type} → Signal I A → Bits I → A
  | _, .pure y => fun _ => y
  | _, .bit i => fun w => w i
  | _, .parity i j => fun w => w i ^^ w j
  | _, .pair l r => fun w => (l.eval w,r.eval w)
  | _, .route l k => bind l.eval (fun y => (k y).eval)

theorem flip (g : Bits I → Y) (u : Bits I) (j : I)
    (change : ∀ v : Bits I, v j = !u j → (∀ t, t ≠ j → v t = u t) → g u ≠ g v) :
    Need (fun _ => True) (fun v => v) g u j := by
  classical
  let v t := if t = j then !u j else u t
  apply necessary.mpr
  intro s n
  refine ⟨v,trivial,?_,change v (by simp [v]) (fun t b => by simp [v,b])⟩
  intro t m
  have b : t ≠ j := fun h => n (h ▸ m)
  simp [v,b]

theorem parity (i j : I) : Total (fun w => w i ^^ w j) := by
  by_cases eq : i = j
  · subst j
    exact fixed (xs:=[]) (fun _ _ _ _ _ => by simp) (by simp)
  apply fixed (xs:=[i,j])
  · intro u _ v _ h
    have e : u i = v i := h i (by simp)
    have d : u j = v j := h j (by simp)
    simp only [e,d]
  intro u _ t m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · apply flip
    intro v bit rest
    rw [bit,rest j (Ne.symm eq)]
    cases u t <;> cases u j <;> decide
  · apply flip
    intro v bit rest
    rw [bit,rest i eq]
    cases u i <;> cases u t <;> decide

theorem Signal.sound (e : Signal I Y) : Total e.eval := by
  induction e with
  | pure y => exact fixed (xs:=[]) (fun _ _ _ _ _ => rfl) (by simp)
  | bit i =>
    apply fixed (xs:=[i])
    · exact fun _ _ _ _ e => e _ (by simp)
    intro u _ j m
    obtain rfl := List.mem_singleton.mp m
    apply flip
    intro v bit _
    simp [Signal.eval,bit]
  | parity i j => exact Koto.Lookout.parity i j
  | pair _ _ l r => exact l.pair r
  | route _ k l r => exact l.sequence (k:=fun y => (k y).eval) r

theorem Signal.compile (e : Signal I Y) (w : Bits I) :
    ∃ m, Best (fun _ => True) (fun t => t) e.eval m :=
  (derivation (e.eval w)).mp e.sound

end Koto.Lookout
