import RidgeEncode

/-! Expressiveness of genuine late-request contracts. One request can
single out one member of a finite set, or signal no member. -/
namespace Koto.Ridge
open Grove
variable {X V : Type}

/-- No finite command type can also encode a distinct silence symbol. -/
theorem extra (menu : Braid.Cover V) (f : Option V → V) : ¬ Function.Injective f := by
  classical
  intro inj
  let vs := unique menu.items
  have nd : (none :: vs.map some).Nodup := by
    refine List.nodup_cons.mpr ⟨by simp,List.pairwise_map.mpr ?_⟩
    exact (uniqueOnce _).imp (fun {_ _} ne e => ne (Option.some.inj e))
  have distinct : ((none :: vs.map some).map f).Nodup :=
    List.pairwise_map.mpr (nd.imp (fun {_ _} ne e => ne (inj e)))
  have bound := distinct.length_le_of_subset (l₂ := vs)
    (fun x _ => uniqueMem.mpr (menu.full x))
  simp only [List.length_map,List.length_cons] at bound
  omega

abbrev Member (xs : List X) := {x // x ∈ xs}

noncomputable def pulse (xs : List X) (q : Option (Member xs)) (x : X) : Bool := by
  classical
  exact decide (q.map Subtype.val = some x)

noncomputable def probe (xs : List X) :=
  demand (fun _ _ => ()) (pulse xs) (Member xs)

theorem witness (xs : List X) (s : X → Prop) :
    (probe xs).ok s ↔ ¬ (∀ x ∈ xs, s x) := by
  classical
  constructor
  · rintro ⟨_,f,ok⟩ all
    have atOne (v : Member xs) (q : Option (Member xs)) :
        pulse xs q v.val = true ↔ q = some v := by
      cases q with
      | none => simp [pulse]
      | some w => simp [pulse,Subtype.ext_iff]
    apply extra ⟨xs.attach,List.mem_attach _⟩ f
    intro q t eq
    have h (v : Member xs) : q = some v ↔ t = some v := by
      rw [← atOne,← atOne,ok _ (all _ v.property) q t eq]
    cases q with
    | some v => exact ((h v).mp rfl).symm
    | none => cases t with
      | none => rfl
      | some v => exact (h v).mpr rfl
  intro miss
  obtain ⟨x,w⟩ := Classical.not_forall.mp miss
  obtain ⟨v,bad⟩ := Classical.not_imp.mp w
  let d : Member xs := ⟨x,v⟩
  refine ⟨fun _ _ _ _ => rfl,fun q => q.getD d,?_⟩
  intro y hy q t e
  have ne : x ≠ y := fun a => bad (a.symm ▸ hy)
  have view (u : Option (Member xs)) : pulse xs u y = decide ((u.getD d).val = y) := by
    cases u <;> simp [pulse,d,ne]
  change q.getD d = t.getD d at e
  rw [view,view,e]

/-- Every hereditary test of finite character has a presentation as
simultaneous uses of the SAME report by ordinary Boolean-output ports.
Admissibility of the empty class ensures every command menu is inhabited. -/
theorem universal (t : Test X) :
    Finitary t ↔ ∃ forbidden : List X → Prop,
      ∀ s, t.ok s ↔ ∀ xs, forbidden xs → (probe xs).ok s := by
  constructor
  · intro fin
    refine ⟨fun xs => ¬ t.ok (fun x => x ∈ xs),fun s => ⟨?_,?_⟩⟩
    · intro ok xs bad
      exact (witness xs s).mpr fun all => bad (t.shrink ok all)
    intro ok
    apply fin s
    intro xs sub
    exact Classical.byContradiction fun bad => (witness _ _).mp (ok xs bad) sub
  rintro ⟨forbidden,h⟩ s finiteTests
  apply (h s).mpr
  intro xs f
  apply (witness xs s).mpr
  intro sub
  exact (witness xs _).mp ((h _).mp (finiteTests xs sub) xs f) (fun _ m => m)

/-- In particular, graph colouring uses at most two commands per edge.
The encoder of the common report must work before the edge is known. -/
theorem coloring (edge : X → X → Prop) (k : Nat) :
    (∃ c : X → Fin k, ∀ x y, edge x y → c x ≠ c y) ↔
    ∃ c : X → Fin k, ∀ x y, edge x y → ∀ b, (probe [x,y]).ok (fun v => c v = b) := by
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c,fun x y e b => (witness _ _).mpr fun a => ?_⟩
    exact h x y e ((a x (by simp)).trans (a y (by simp)).symm)
  rintro ⟨c,h⟩
  refine ⟨c,fun x y e eq => (witness _ _).mp (h x y e (c y)) ?_⟩
  simp [eq]

end Koto.Ridge
