import WeftCut

namespace Koto.Weft

variable {S E W : Type} {p : Plant S E W} {A B : Calendar E}
    {i : S} {t : Nat} {x y : W} {d : Demand S W}

def blind (p : Plant S E W) (A : Calendar E) : Demand S W :=
  fun i t x y => ¬ Split p A i t x y

def best (p : Plant S E W) (A : Calendar E) : Mail E W (W → Prop) :=
  fun e s => Telltale.Joined (blind p A (p.src e) s) (p.guard e)

theorem sound (h : Split p A i t x y) : ¬ same p A (best p A) i t x y := by
  intro k
  cases h with
  | read l => exact l k.1
  | route e s f a b c g ne sub =>
    exact ne ((Telltale.row.mp (k.2 e s a b c)).respects
      (fun u v z => Classical.byContradiction fun r => z (sub u v r)) g)

theorem usable (p : Plant S E W) (A : Calendar E) : Legal p A (best p A) := by
  intro e s _ u v h
  apply Telltale.row.mpr
  cases h with
  | inl h => exact .localEq fun k => sound k h
  | inr h => exact .hidden h

theorem same_best : same p A (best p A) i t x y ↔ blind p A i t x y :=
  ⟨fun h k => sound k h, fun h => Classical.byContradiction fun n => h (necessary (usable p A) n)⟩

theorem universal {D : Type} {m : Mail E W D} (h : Legal p A m)
    (k : same p A (best p A) i t x y) : same p A m i t x y :=
  Classical.byContradiction fun n => sound (necessary h n) k

theorem criterion : Possible p A d ↔ ∀ i t x y, ¬ d i t x y → Split p A i t x y := by
  constructor
  · rintro ⟨_,_,h,k⟩ i t x y n
    exact necessary h fun l => n (k i t x y l)
  intro h
  exact ⟨_,_,usable p A,fun i t x y l => Classical.byContradiction fun n => sound (h i t x y n) l⟩

theorem handles_best : Possible p A d ↔ Handles p A (best p A) d := by
  constructor
  · rintro ⟨_,_,h,k⟩ i t x y l
    exact k i t x y (universal h l)
  exact fun h => ⟨_,_,usable p A,h⟩

theorem extend (h : Possible p A d) (inc : within A B) : Possible p B d :=
  criterion.mpr fun i t x y n => grow inc (criterion.mp h i t x y n)

def together {J : Type} (ds : J → Demand S W) : Demand S W :=
  fun i t x y => ∀ j, ds j i t x y

/-- No agreement on encoders, alphabets or intermediate publications
between the independently solved contracts is needed. -/
theorem combine {J : Type} {ds : J → Demand S W} :
    Possible p A (together ds) ↔ ∀ j, Possible p A (ds j) := by
  simp only [handles_best]
  exact ⟨fun h j i t x y k => h i t x y k j, fun h i t x y k j => h j i t x y k⟩

end Koto.Weft
