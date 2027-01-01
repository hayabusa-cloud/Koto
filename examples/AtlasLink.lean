import AtlasModal

/-! One publication shared by independently authored readers. Different
ports can have unrelated local state spaces. The issuer sees only its key. -/
namespace Koto.Atlas

structure Local (X A : Type) where
  State : Type
  allowed : State → Prop
  key : State → X
  reply : State → A

abbrev Law (I X A : Type) := I → X → A → Prop
abbrev Edge (X : Type) := X → X → Prop

variable {I J X A W : Type}

def collect (p : I → Local X A) : Law I X A :=
  fun i x a => ∃ h, (p i).allowed h ∧ (p i).key h = x ∧ (p i).reply h = a

def Implements (r : Law I X A) (e : X → W) (d : I → W → A) :=
  ∀ i x a, r i x a → d i (e x) = a

theorem local_iff (p : I → Local X A) (e : X → W) (d : I → W → A) :
    Implements (collect p) e d ↔
    ∀ i h, (p i).allowed h → d i (e ((p i).key h)) = (p i).reply h := by
  constructor
  · exact fun run i h ok => run i _ _ ⟨h,ok,rfl,rfl⟩
  · rintro run i x a ⟨h,ok,rfl,rfl⟩
    exact run i h ok

/-- The environment selects a reader after the publication. -/
def later (r : Law I X A) : Tree X :=
  .step (fun x (_ : I) y => y = x) fun i => .answer fun x a => ∀ b, r i x b → a = b

def network (r : Law I X A) (W : Type) : Tree X := .publish W id (later r)

def apart (r : Law I X A) : Edge X :=
  fun x y => ∃ i a b, r i x a ∧ r i y b ∧ a ≠ b

def Separates (g : Edge X) (e : X → W) := ∀ x y, g x y → e x ≠ e y

/-- The local obligation exported to a linker. This is the actual demand
of the modal subtree after the send. -/
theorem boundary [Nonempty A] (r : Law I X A) (B : Block X) :
    (later r).infer.holds B ↔ ∀ x y, B x → B y → ¬apart r x y := by
  classical
  constructor
  · rintro run x y hx hy ⟨i,a,b,u,v,ne⟩
    obtain ⟨z,f⟩ := run i
    exact ne ((f x ⟨x,hx,rfl⟩ a u).symm.trans (f y ⟨y,hy,rfl⟩ b v))
  · intro ok i
    by_cases h : ∃ x a, B x ∧ r i x a
    · obtain ⟨x,a,b,u⟩ := h
      refine ⟨a,?_⟩
      rintro y ⟨z,c,eq⟩ t v
      subst y
      exact Classical.byContradiction fun ne => ok x z b c ⟨i,a,t,u,v,ne⟩
    · exact ⟨Classical.choice ‹Nonempty A›,fun _ ⟨z,c,eq⟩ a v =>
        (h ⟨z,a,c,eq ▸ v⟩).elim⟩

theorem extract (r : Law I X A) (W : Type) :
    (network r W).infer.holds (fun _ => True) ↔
      ∃ (e : X → W) (d : I → W → A), Implements r e d := by
  rw [Tree.adequacy]
  constructor
  · rintro ⟨p,ok⟩
    exact ⟨p.1,fun i w => p.2 w i,fun i x a row => ok x trivial i x rfl a row⟩
  · rintro ⟨e,d,ok⟩
    refine ⟨(e,fun w i => d i w),?_⟩
    intro x _ i y eq
    change y = x at eq
    subst y
    exact fun a row => ok i x a row

theorem factor [Nonempty A] (r : Law I X A) (e : X → W) :
    (∃ d : I → W → A, Implements r e d) ↔ Separates (apart r) e := by
  classical
  constructor
  · rintro ⟨d,h⟩ x y ⟨i,a,b,u,v,n⟩ eq
    exact n ((h i x a u).symm.trans ((congrArg (d i) eq).trans (h i y b v)))
  · intro ok
    have good (w : W) := (boundary r (fun x => e x = w)).mpr
      (fun x y a b n => ok x y n (a.trans b.symm))
    have choose := fun w => (Tree.adequacy _ _).mp (good w)
    exact ⟨fun i w => (choose w).choose i,fun i x a row =>
      (choose (e x)).choose_spec x rfl i x rfl a row⟩

def link (r : Law I X A) (s : Law J X A) : Law (Sum I J) X A := Sum.elim r s

theorem union (r : Law I X A) (s : Law J X A) (x y : X) :
    apart (link r s) x y ↔ apart r x y ∨ apart s x y := by
  constructor
  · rintro ⟨i,a,b,h⟩
    cases i with
    | inl i => exact .inl ⟨i,a,b,h⟩
    | inr i => exact .inr ⟨i,a,b,h⟩
  · rintro (⟨i,a,b,h⟩ | ⟨i,a,b,h⟩)
    · exact ⟨.inl i,a,b,h⟩
    · exact ⟨.inr i,a,b,h⟩

theorem separate [Nonempty A] (r : Law I X A) (s : Law J X A) :
    (later (link r s)).infer = (later r).infer.meet (later s).infer := by
  apply Demand.ext
  intro B
  change _ ↔ (later r).infer.holds B ∧ (later s).infer.holds B
  simp only [boundary,union,not_or]
  exact ⟨fun f => ⟨fun x y a b => (f x y a b).1,fun x y a b => (f x y a b).2⟩,
    fun ⟨f,g⟩ x y a b => ⟨f x y a b,g x y a b⟩⟩

def Feasible (W : Type) (r : Law I X A) := (network r W).infer.holds (fun _ => True)

theorem compile_iff [Nonempty A] (r : Law I X A) (W : Type) :
    Feasible W r ↔ ∃ e : X → W, Separates (apart r) e := by
  unfold Feasible
  rw [extract]
  exact exists_congr fun e => factor r e

theorem joint [Nonempty A] (r : Law I X A) (s : Law J X A) (W : Type) :
    Feasible W (link r s) ↔ ∃ e : X → W, Separates (apart r) e ∧ Separates (apart s) e := by
  rw [compile_iff]
  apply exists_congr
  intro e
  simp only [Separates,union]
  exact ⟨fun f => ⟨fun x y h => f x y (.inl h),fun x y h => f x y (.inr h)⟩,
    fun ⟨f,g⟩ x y h => h.elim (f x y) (g x y)⟩

/-- A test reader remembers only a pair of keys. It asks one binary question. -/
def probes (e : X → W) (a b : A) : Law (X × X) X A :=
  fun p x z => e p.1 ≠ e p.2 ∧ ((x = p.1 ∧ z = a) ∨ (x = p.2 ∧ z = b))

theorem probe (e f : X → W) {a b : A} (ab : a ≠ b) :
    Separates (apart (probes e a b)) f ↔ ∀ x y, e x ≠ e y → f x ≠ f y := by
  constructor
  · exact fun h x y n => h x y ⟨(x,y),a,b,⟨n,.inl ⟨rfl,rfl⟩⟩,⟨n,.inr ⟨rfl,rfl⟩⟩,ab⟩
  · rintro h x y ⟨p,u,v,⟨n,l⟩,⟨_,r⟩,ne⟩
    rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (ne rfl).elim
    · exact h _ _ n
    · exact (h _ _ n).symm
    · exact (ne rfl).elim

def Refines (e f : X → W) := ∀ x y, e x ≠ e y → f x ≠ f y

/-- Recompilation may refine old classes when there is room for more words. -/
theorem contextual (r : Law I X A) (s : Law J X A) (W : Type) {a b : A} (ab : a ≠ b) :
    (∀ (T : Type) (c : Law T X A), Feasible W (link r c) → Feasible W (link s c)) ↔
    ∀ e : X → W, Separates (apart r) e →
      ∃ f : X → W, Separates (apart s) f ∧ Refines e f := by
  letI : Nonempty A := ⟨a⟩
  constructor
  · intro ctx e good
    have self := (probe e e ab).mpr fun _ _ n => n
    obtain ⟨f,ok,tests⟩ := (joint s _ W).mp (ctx _ (probes e a b)
      ((joint r _ W).mpr ⟨e,good,self⟩))
    exact ⟨f,ok,(probe e f ab).mp tests⟩
  · intro h T c good
    obtain ⟨e,u,v⟩ := (joint r c W).mp good
    obtain ⟨f,ok,ref⟩ := h e u
    exact (joint s c W).mpr ⟨f,ok,fun x y n => ref x y (v x y n)⟩

end Koto.Atlas
