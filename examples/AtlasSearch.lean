import AtlasLive
import AtlasCycle

/-! Finite syntax. Rows may repeat, overlap, or contradict one another.
Enumeration is confined to preparation. No enumeration of decoder tables. -/
namespace Koto.Atlas

abbrev Row (I X A : Type) := I × X × A

structure Source (I X A W : Type) where
  rows : List (Row I X A)
  live : List (W × X)

structure Code (I X A W : Type) where
  emit : X → W
  read : I → W → A

namespace Source
variable {I X A W : Type} (s : Source I X A W)

def law : Law I X A := fun i x a => (i,x,a) ∈ s.rows
def old : Bundle W X := fun w x => (w,x) ∈ s.live

def Correct (c : Code I X A W) :=
  Implements s.law c.emit c.read ∧
  ∀ i w x a, s.old w x → s.law i x a → c.read i w = a

theorem agreement : Install (later s.law) id s.old ↔ ∃ c, s.Correct c := by
  constructor
  · rintro ⟨e,d,p,q⟩
    exact ⟨⟨e,fun i w => d w i⟩, fun i x a r => q x i x rfl a r,
      fun i w x a m r => p w x m i x rfl a r⟩
  · rintro ⟨c,f,g⟩
    refine ⟨c.emit,fun w i => c.read i w,?_,?_⟩
    · intro w x m i y eq
      change y = x at eq
      subst y
      exact fun a r => g i w x a m r
    · intro x i y eq
      change y = x at eq
      subst y
      exact fun a r => f i x a r

/-- Directly testing the read table describes all old and fresh obligations
that can be promised by the same image. -/
theorem readback (c : Code I X A W) :
    s.Correct c ↔ ∀ i x a, s.law i x a →
      ∀ w, s.old w x ∨ c.emit x = w → c.read i w = a := by
  constructor
  · rintro ⟨f,g⟩ i x a r w (p|rfl)
    · exact g i w x a p r
    · exact f i x a r
  · exact fun f => ⟨fun i x a r => f i x a r _ (.inr rfl),
      fun i w x a h r => f i x a r w (.inl h)⟩

variable [DecidableEq X]

def entries (e : X → W) : List (Row I W A) :=
  s.rows.flatMap fun (i,x,a) =>
    (i,e x,a) :: (s.live.filter fun p => p.2 == x).map fun p => (i,p.1,a)

theorem entries_iff (e : X → W) (i : I) (w : W) (a : A) :
    (i,w,a) ∈ s.entries e ↔ ∃ x, s.law i x a ∧ (s.old w x ∨ e x = w) := by
  simp only [entries,List.mem_flatMap,Prod.exists,List.mem_cons,List.mem_map,
    List.mem_filter,beq_iff_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨j,x,b,r,⟨rfl,rfl,rfl⟩ | ⟨v,y,⟨m,rfl⟩,rfl,rfl,rfl⟩⟩
    · exact ⟨x,r,.inr rfl⟩
    · exact ⟨_,r,.inl m⟩
  · rintro ⟨x,r,m|rfl⟩
    · exact ⟨i,x,a,r,.inr ⟨w,x,⟨m,rfl⟩,rfl,rfl,rfl⟩⟩
    · exact ⟨i,x,a,r,.inl ⟨rfl,rfl,rfl⟩⟩

def Fits (rows : List (Row I W A)) (d : I → W → A) :=
  ∀ i w a, (i,w,a) ∈ rows → d i w = a

theorem fits_iff (c : Code I X A W) :
    Fits (s.entries c.emit) c.read ↔ s.Correct c := by
  rw [readback]
  constructor
  · exact fun h i x a r w m => h _ _ _ ((s.entries_iff _ _ _ _).mpr ⟨x,r,m⟩)
  · intro h i w a m
    obtain ⟨x,r,f⟩ := (s.entries_iff _ _ _ _).mp m
    exact h i x a r w f

variable [DecidableEq I] [DecidableEq W]

def decode (rows : List (Row I W A)) (zero : A) (i : I) (w : W) : A :=
  match rows.find? (fun p => p.1 == i && p.2.1 == w) with
  | some p => p.2.2
  | none => zero

omit [DecidableEq X] in
theorem decode_ok {rows : List (Row I W A)} {d : I → W → A} (h : Fits rows d) (a₀ : A) :
    Fits rows (decode rows a₀) := by
  intro i w a m
  unfold decode
  split
  next row eq =>
    have u := List.mem_of_find?_eq_some eq
    have sameKey := List.find?_some eq
    simp only [Bool.and_eq_true,beq_iff_eq] at sameKey
    have same := h row.1 row.2.1 row.2.2 u
    rw [sameKey.1,sameKey.2] at same
    exact same.symm.trans (h _ _ _ m)
  next eq => exact ((List.find?_eq_none.mp eq) _ m (by simp)).elim

variable [DecidableEq A]

def check (a₀ : A) (e : X → W) : Bool :=
  let rows := s.entries e
  rows.all fun p => decode rows a₀ p.1 p.2.1 == p.2.2

theorem check_iff (a₀ : A) (e : X → W) :
    s.check a₀ e = true ↔ s.Correct ⟨e,decode (s.entries e) a₀⟩ := by
  rw [← fits_iff]
  simp only [check,List.all_eq_true,Prod.forall,beq_iff_eq,Fits]

def codes (words : List W) (w₀ : W) : List X → List (X → W)
  | [] => [fun _ => w₀]
  | x :: xs => (codes words w₀ xs).flatMap fun e =>
      words.map fun w y => if y = x then w else e y

omit [DecidableEq I] [DecidableEq W] [DecidableEq A] in
theorem cover (words : List W) (w₀ : W) (e : X → W)
    (xs : List X) (all : ∀ x ∈ xs, e x ∈ words) :
    ∃ f ∈ codes words w₀ xs, ∀ x ∈ xs, f x = e x := by
  induction xs with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons x xs ih =>
    obtain ⟨f,m,h⟩ := ih (fun _ a => all _ (List.mem_cons_of_mem _ a))
    refine ⟨_,List.mem_flatMap.mpr ⟨f,m,List.mem_map.mpr ⟨e x,all _ List.mem_cons_self,rfl⟩⟩,?_⟩
    intro y n
    by_cases eq : y = x
    · simp [eq]
    · exact (ite_eq_right eq).trans (h y ((List.mem_cons.mp n).resolve_left eq))

def keys := (s.rows.map fun p => p.2.1).eraseDups

def solve (words : List W) (w₀ : W) (a₀ : A) : Option (Code I X A W) :=
  ((codes words w₀ s.keys).find? (s.check a₀)).map fun f =>
    ⟨f,decode (s.entries f) a₀⟩

theorem sound {words : List W} {w₀ : W} {a₀ : A} {c : Code I X A W}
    (ok : s.solve words w₀ a₀ = some c) : s.Correct c := by
  obtain ⟨e,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact (s.check_iff a₀ e).mp (List.find?_some h)

omit [DecidableEq I] [DecidableEq W] [DecidableEq A] in
theorem range {words : List W} {w₀ : W} {xs : List X} {f : X → W}
    (mem : f ∈ codes words w₀ xs) : ∀ x ∈ xs, f x ∈ words := by
  induction xs generalizing f with
  | nil => simp
  | cons y xs ih =>
    obtain ⟨g,m,n⟩ := List.mem_flatMap.mp mem
    obtain ⟨w,h,rfl⟩ := List.mem_map.mp n
    intro x k
    by_cases eq : x = y
    · simp [eq,h]
    · simpa [eq] using ih m x ((List.mem_cons.mp k).resolve_left eq)

def Admits (words : List W) :=
  ∃ c, s.Correct c ∧ ∀ x ∈ s.keys, c.emit x ∈ words

theorem menu (words : List W) (w₀ : W) (a₀ : A) :
    (s.solve words w₀ a₀).isSome = true ↔ s.Admits words := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c,s.sound h,?_⟩
    obtain ⟨e,f,rfl⟩ := Option.map_eq_some_iff.mp h
    exact range (List.mem_of_find?_eq_some f)
  · rintro ⟨c,ok,allowed⟩
    obtain ⟨e,m,h⟩ := cover words w₀ c.emit s.keys allowed
    have valid : s.Correct ⟨e,c.read⟩ := by
      refine ⟨fun i x a r => ?_,ok.2⟩
      have mem : x ∈ s.keys := by
        unfold keys
        exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(i,x,a),r,rfl⟩)
      change c.read i (e x) = a
      rw [h x mem]
      exact ok.1 i x a r
    have pass := (s.check_iff a₀ e).mpr ((s.fits_iff _).mp
      (decode_ok ((s.fits_iff _).mpr valid) a₀))
    unfold solve
    cases eq : (codes words w₀ s.keys).find? (s.check a₀) with
    | some f => exact ⟨_,rfl⟩
    | none => exact ((List.find?_eq_none.mp eq) _ m pass).elim

theorem complete (words : List W) (w₀ : W) (a₀ : A) (all : ∀ w, w ∈ words) :
    (s.solve words w₀ a₀).isSome = true ↔ Install (later s.law) id s.old := by
  rw [agreement,menu]
  exact ⟨fun ⟨c,h,_⟩ => ⟨c,h⟩,fun ⟨c,h⟩ => ⟨c,h,fun _ _ => all _⟩⟩

end Source
end Koto.Atlas
