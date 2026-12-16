import Proof.PortRetained

/-! Late updates about a fixed position after its input cells are reused.
    The sender keeps a known projection and chooses a tag at that position.
    Count the tag separately from the symbol sent to a worker. -/
namespace Koto.Port.Cut.Handoff.Archive

variable {X S T : Type} (s : CutData X) {xs : List X} (all : ∀ x, x ∈ xs)
  (l : Lifetime.Loans) (b : Cursor) (upper : List Lifetime.Key)

private theorem project {d e x y} (sub : d ⊆ e)
    (same : label s all l b e x = label s all l b e y) :
    label s all l b d x = label s all l b d y := by
  apply Classical.byContradiction
  intro conflict
  obtain ⟨k,hk,req⟩ := (distinguished ..).mp conflict
  exact (distinguished ..).mpr ⟨k,hk,fun _ h => sub (req h)⟩ same

/-- If any encoding of the saved record works, the record itself works.
    This allows arbitrary packet sizes in the storage lower bound. -/
def Supports (record : X → S) :=
  ∀ batch, batch ⊆ upper → Update.Works s all l b upper batch record

theorem of_encoding (record : X → S) (emit : List Lifetime.Key → S → T)
    (ok : ∀ batch, batch ⊆ upper → Update.Works s all l b upper batch (emit batch ∘ record)) :
    Supports s all l b upper record := by
  intro batch sub
  apply (Update.last_iff ..).mpr
  intro x y old eq
  exact (Update.last_iff ..).mp (ok batch sub) x y old (congrArg (emit batch) eq)

/-- A worker with no updates can ask for every permission at once.
    That single query also suffices to check all possible deliveries. -/
theorem final_iff (record : X → S) :
    Supports s all l b upper record ↔
    ∀ x y, label s all l b [] x = label s all l b [] y → record x = record y →
      label s all l b upper x = label s all l b upper y := by
  constructor
  · intro ok x y initial same
    exact (least s all l b _ _).mp (ok upper (fun _ h => h) [] (by simp))
      x y (Prod.ext initial same)
  · intro ok batch sub prior bound
    apply (least s all l b _ _).mpr
    intro x y same
    have old := project s all l b (d := []) (by simp) (congrArg Prod.fst same)
    apply project s all l b _ (ok x y old (congrArg Prod.snd same))
    exact fun _ h => (List.mem_append.mp h).elim (@bound _) (@sub _)

theorem full_iff (record : X → S) :
    Supports s all l b upper record ↔ Update.Works s all l b upper upper record := by
  constructor
  · exact fun ok => ok upper (fun _ h => h)
  · intro ok
    apply (final_iff ..).mpr
    intro x y initial same
    exact (least s all l b _ _).mp (ok [] (by simp)) x y (Prod.ext initial same)

variable [DecidableEq S] (kept : X → S)

private def group (x : X) := (kept x, (label s all l b [] x).val)
private def finalLabel (x : X) := (label s all l b upper x).val

def cost := Update.width (group s all l b kept) (finalLabel s all l b upper) xs

def tag : X → Fin (cost s all l b upper kept) :=
  Update.number all (group s all l b kept) (finalLabel s all l b upper)

/-- At the original position, choose the tag from the surviving
    projection and the worker's live cells before they are overwritten. -/
theorem tag_at_cut (plan : Target.Layout) (machines : X → Target.Layout.Machine)
    (correct : ∀ x, plan.Represents (erase (localAt s x)) (machines x))
    (count : ∀ x y, (machines x).n = (machines y).n)
    (x y : X) (eq : kept x = kept y)
    (cells : Update.key plan (machines x) = Update.key plan (machines y)) :
    tag s all l b upper kept x = tag s all l b upper kept y := by
  have agree (done) := (least s all l b done _).mp
    (Update.retained s plan machines correct count l b done) x y cells
  apply Fin.ext
  simp only [tag, Update.number, group, finalLabel, eq, agree]

theorem minimum :
    Supports s all l b upper (fun x => (kept x, tag s all l b upper kept x)) ∧
    ∀ n (save : X → Fin n), Supports s all l b upper (fun x => (kept x,save x)) →
      cost s all l b upper kept ≤ n := by
  constructor
  · apply (final_iff ..).mpr
    intro x y old eq
    have sides : kept x = kept y := congrArg Prod.fst eq
    exact Fin.ext (Update.separates all (group s all l b kept) (finalLabel s all l b upper)
      x y (Prod.ext sides (congrArg Fin.val old)) (congrArg Prod.snd eq))
  · intro n save ok
    apply Update.lower _ _ save
    intro x y pair eq
    have sides : kept x = kept y := congrArg Prod.fst pair
    exact congrArg Fin.val ((final_iff ..).mp ok x y
      (Fin.ext (congrArg Prod.snd pair)) (Prod.ext sides eq))

/-- A finite encoder compiled before the owner loses the original input. -/
def emit (batch : List Lifetime.Key) (saved : S × Fin (cost s all l b upper kept)) :=
  (xs.find? fun x => decide ((kept x,tag s all l b upper kept x) = saved)).map
    (Update.send s all l b upper batch)

/-- When the sender's surviving data determines the initial label, a
    minimum archive also produces every minimum update symbol. -/
theorem simultaneous (known : ∀ x y, kept x = kept y → label s all l b [] x = label s all l b [] y)
    (batch : List Lifetime.Key) (sub : batch ⊆ upper) (x : X) :
    emit s all l b upper kept batch (kept x,tag s all l b upper kept x) =
      some (Update.send s all l b upper batch x) := by
  let key := fun x => (kept x,tag s all l b upper kept x)
  let check := fun y => decide (key y = key x)
  change (xs.find? check).map _ = _
  cases found : xs.find? check with
  | none => exact False.elim ((List.find?_eq_none.mp found x (all x)) (by simp [check]))
  | some y =>
    have seen := List.find?_some found
    have same : key y = key x := of_decide_eq_true seen
    have full := (final_iff ..).mp (minimum s all l b upper kept).1 y x
      (known y x (congrArg Prod.fst same)) same
    apply congrArg some
    apply Update.send_eq
    · apply project s all l b _ full
      exact fun _ h => (List.mem_filter.mp h).1
    · apply project s all l b _ full
      exact fun _ h => (List.mem_append.mp h).elim id (@sub _)

local instance rowEq {m : Nat} {packets : Fin m → Nat} :
    DecidableEq ((i : Fin m) → Fin (packets i)) :=
  fun f g => decidable_of_iff (∀ i, f i = g i) ⟨funext,congrFun⟩

/-- Choose a tag before learning which batch a worker will ask about.
    Each column need only separate the last delivery's conflicts. Within
    a surviving value, count distinct *rows* across the entire menu.
    These two tests eliminate both the tag assignment and the decoders. -/
theorem menu_iff {m : Nat} (batch : Fin m → List Lifetime.Key) (packets : Fin m → Nat)
    (tags : Nat) (sample : X) :
    (∃ save : X → Fin tags, ∃ packet : S × Fin tags → (i : Fin m) → Fin (packets i),
      ∀ i, Update.Works s all l b upper (batch i) (fun x => packet (kept x,save x) i)) ↔
    (∃ row : X → (i : Fin m) → Fin (packets i),
      Update.width kept row xs ≤ tags ∧
      ∀ i x y, label s all l b (Update.outside upper (batch i)) x =
        label s all l b (Update.outside upper (batch i)) y →
        row x i = row y i →
        label s all l b (upper ++ batch i) x = label s all l b (upper ++ batch i) y) := by
  constructor
  · rintro ⟨save,packet,ok⟩
    refine ⟨fun x => packet (kept x,save x),Update.lower _ _ save ?_,?_⟩
    · intro x y h e
      rw [h,e]
    · exact fun i => (Update.last_iff ..).mp (ok i)
  · rintro ⟨row,room,sep⟩
    let save := fun x => (Update.number all kept row x).castLE room
    let packet := fun p : S × Fin tags =>
      ((Update.options kept row xs p.1)[p.2.val]?).getD (row sample)
    have read (x) : packet (kept x,save x) = row x := by
      simp [packet,save,Update.select all kept row x]
    refine ⟨save,packet,fun i => (Update.last_iff ..).mpr ?_⟩
    intro x y same eq
    rw [read,read] at eq
    exact sep i x y same eq

end Koto.Port.Cut.Handoff.Archive
