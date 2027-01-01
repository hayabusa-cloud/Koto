import WeirBind

/-! Compile a single report for the pending addresses and an interrupted
reaction. The presentation can be finite even if the history type is
infinite. Neither compiler enumerates the space of future inputs. -/
namespace Koto.WeirLaw
open WeirWindow WeirRepair WeirReport RippleWidth

variable {H S O X Y : Type} (send : H → S) (view : H → O) (pins : H → List Pin)
  (act : H → X → Y)

def Distinguish (s t : S) :=
  Conflict send view pins s t ∨
  ∃ h g x, send h = s ∧ send g = t ∧ view h = view g ∧ act h x ≠ act g x

def Proper (tag : S → Nat) :=
  ∀ s t, Distinguish send view pins act s t → tag s ≠ tag t

abbrev Decoder (O X Y : Type) := O → Nat → Code × (X → Y)

variable (lo : Code) (k n q : Nat) (tag : S → Nat)

def Correct (d : Decoder O X Y) :=
  ∀ h, let pair := d (view h) (tag (send h))
       Works lo k n q (pins h) pair.1 ∧ ∀ x, pair.2 x = act h x

theorem lower [Nonempty H] (valid : ∀ r, lo r ≤ r)
    (locked : ∀ h x, x ∈ pins h → Locks lo k n q x)
    {d} (good : Correct send view pins act lo k n q tag d) :
    tail lo n k ≤ q ∧ Proper send view pins act tag := by
  obtain ⟨h⟩ := ‹Nonempty H›
  have ready : Implements send view pins lo k n q tag (fun v i => (d v i).1) :=
    fun g => (good g).1
  refine ⟨necessary lo valid (ready h).1 (fits (ready h).2.1),?_⟩
  intro s t conflict
  rcases conflict with bad|⟨u,g,x,rfl,rfl,same,ne⟩
  · exact separate send view pins lo k n q locked ready _ _ bad
  intro eq
  apply ne
  rw [← (good u).2 x,← (good g).2 x,same,eq]

/-- An exact finite presentation need only cover the pins and observable
continuation. A representative may have additional commitments. -/
def Covers (hs : List H) :=
  ∀ h, ∃ g ∈ hs, view g = view h ∧ send g = send h ∧
    (∀ x ∈ pins h, x ∈ pins g) ∧ ∀ x, act g x = act h x

variable [DecidableEq O]

def pool (hs : List H) (v : O) (j : Nat) :=
  hs.filter fun h => decide (view h = v ∧ tag (send h) = j)

def build (hs : List H) (fallback : X → Y) : Decoder O X Y :=
  fun v j =>
    let choices := pool send view tag hs v j
    (rebuild lo k n (choices.flatMap pins), match choices with
      | [] => fallback
      | g::_ => act g)

theorem synthesize (hs : List H) (cover : Covers send view pins act hs)
    (fallback : X → Y) (locked : ∀ h x, x ∈ pins h → Locks lo k n q x)
    (room : tail lo n k ≤ q) (ok : Proper send view pins act tag) :
    let d := build send view pins act lo k n tag hs fallback
    Correct send view pins act lo k n q tag d ∧ ∀ v j, AllWindows lo k n (d v j).1 := by
  let choices := pool send view tag hs
  have mem v j g : g ∈ choices v j ↔ g ∈ hs ∧ view g = v ∧ tag (send g) = j := by
    simp [choices,pool]
  have ready v j :=
    construct lo k n q ((choices v j).flatMap pins)
      (by
        intro x m
        obtain ⟨g,_,p⟩ := List.mem_flatMap.mp m
        exact locked g x p)
      room
      (by
        intro x a y b
        obtain ⟨h,m,u⟩ := List.mem_flatMap.mp a
        obtain ⟨g,l,w⟩ := List.mem_flatMap.mp b
        obtain ⟨_,s,t⟩ := (mem _ _ _).mp m
        obtain ⟨_,e,f⟩ := (mem _ _ _).mp l
        exact Classical.byContradiction fun ne =>
          ok _ _ (.inl ⟨h,g,x,y,rfl,rfl,s.trans e.symm,u,w,ne⟩) (t.trans f.symm))
  refine ⟨?_,fun v j => (ready v j).2⟩
  intro h
  let v := view h
  let j := tag (send h)
  obtain ⟨g,m,a,b,includes,_⟩ := cover h
  have found : g ∈ choices v j := (mem _ _ _).mpr ⟨m,a,congrArg tag b⟩
  obtain ⟨safe,small,keep⟩ := (ready v j).1
  refine ⟨⟨safe,small,fun x hx => keep x (List.mem_flatMap.mpr ⟨g,found,includes x hx⟩)⟩,?_⟩
  change ∀ x, (match choices v j with | [] => fallback | u::_ => act u) x = act h x
  cases eq : choices v j with
  | nil => rw [eq] at found; contradiction
  | cons u more =>
    obtain ⟨_,same,agree⟩ := (mem v j u).mp (by rw [eq]; exact List.mem_cons_self)
    intro x
    exact Classical.byContradiction fun ne =>
      ok _ _ (.inr ⟨u,h,x,rfl,rfl,same,ne⟩) agree

end Koto.WeirLaw
