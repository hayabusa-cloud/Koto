/-! An offer is a set of authorized reports. A readiness predicate may
have several incomparable sufficient offers, even for a single reader. -/
namespace Koto.Repair

variable {I J : Type}

abbrev Offer (I : Type) := I → Prop
abbrev Demand (I : Type) := Offer I → Prop
def Below (x y : Offer I) := ∀ i, x i → y i
def Up (r : Demand I) := ∀ {x y}, Below x y → r x → r y
def Principal (r : Demand I) := ∃ x, ∀ y, r y ↔ Below x y
def forced (r : Demand I) (i : I) := ¬r (fun j => j ≠ i)

variable {r t : Demand I} {x y : Offer I}

theorem necessary (u : Up r) (h : r x) : Below (forced r) x := by
  intro i f
  apply Classical.byContradiction
  intro absent
  exact f (u (fun _ present eq => absent (eq ▸ present)) h)

/-- Test one maximal omission per report and then the bundle of
mandatory reports. There is no finiteness or decidability assumption. -/
theorem principal_iff (u : Up r) : Principal r ↔ r (forced r) := by
  constructor
  · rintro ⟨p,h⟩
    apply (h _).mpr
    intro i hi ok
    exact (h _).mp ok i hi rfl
  · exact fun h => ⟨_,fun _ => ⟨necessary u, fun k => u k h⟩⟩

theorem forced_both (r t : Demand I) :
    forced (fun a => r a ∧ t a) = fun i => forced r i ∨ forced t i := by
  funext i
  apply propext
  unfold forced
  exact ⟨fun h => Classical.or_iff_not_imp_left.mpr
    (fun x y => h ⟨Classical.byContradiction x,y⟩),
    fun h g => h.elim (· g.1) (· g.2)⟩

theorem forced_either (r t : Demand I) :
    forced (fun a => r a ∨ t a) = fun i => forced r i ∧ forced t i := by
  funext i
  apply propext
  exact ⟨fun h => ⟨fun a => h (.inl a), fun b => h (.inr b)⟩,
    fun h c => c.elim h.1 h.2⟩

/-- Principal representability is precisely preservation of arbitrary
intersections of successes. Binary tests would miss infinite obligations. -/
def Closed (r : Demand I) :=
  ∀ family : Offer I → Prop, (∀ a, family a → r a) →
    r (fun i => ∀ a, family a → a i)

theorem closed_iff (u : Up r) : Closed r ↔ Principal r := by
  constructor
  · intro c
    apply (principal_iff u).mpr
    exact u (fun i seen missing => seen _ missing rfl) (c r (fun _ h => h))
  · rintro ⟨p,h⟩ family all
    exact (h _).mpr fun i hi a ha => (h _).mp (all a ha) i hi

/-- A fixed mandatory interface exists after every change of demand
exactly when the forward map preserves every intersection, including top. -/
theorem transport_iff (f : Offer I → Offer J)
    (mono : ∀ {a b}, Below a b → Below (f a) (f b)) :
    (∀ d : Offer J, Principal (fun a => Below d (f a))) ↔
      ∀ family : Offer I → Prop, f (fun i => ∀ a, family a → a i) =
        (fun j => ∀ a, family a → f a j) := by
  have up (d : Offer J) : Up (fun a => Below d (f a)) :=
    fun {_ _} h sat j hj => mono h j (sat j hj)
  constructor
  · intro all family
    let d := fun j => ∀ a, family a → f a j
    have h := (closed_iff (up d)).mpr (all d) family (fun a ha _ hit => hit a ha)
    funext j
    exact propext ⟨fun hj a ha => mono (fun i hi => hi a ha) j hj, h j⟩
  · intro law d
    apply (closed_iff (up d)).mp
    intro family ok
    change Below d (f _)
    rw [law family]
    exact fun j hj a ha => ok a ha j hj

/-- Exact open substitution. Testing a demand in all restricted supply
contexts recovers the entire predicate, including nonprincipal choices. -/
def Can (r : Demand I) (cap : Offer I) := ∃ a, Below a cap ∧ r a

theorem contextual (u : Up r) (v : Up t) :
    (∀ cap, Can r cap ↔ Can t cap) ↔ r = t := by
  have hit {p : Demand I} (w : Up p) (a) : Can p a ↔ p a :=
    ⟨fun ⟨_,h,k⟩ => w h k, fun h => ⟨_,fun _ k => k,h⟩⟩
  constructor
  · exact fun h => funext fun a => propext ((hit u a).symm.trans ((h a).trans (hit v a)))
  · rintro rfl _
    rfl

/-- One reader accepts either author, another needs the first. Discarding
the former at a nonprincipal intermediate step loses a principal link. -/
theorem alternatives (i j : I) (ne : i ≠ j) :
    ¬ Principal (fun a : Offer I => a i ∨ a j) ∧
    Principal (fun a : Offer I => (a i ∨ a j) ∧ a i) := by
  constructor
  · rintro ⟨p,h⟩
    rcases (h p).mpr (fun _ z => z) with hi | hj
    · exact ne ((h (· = j)).mp (.inr rfl) i hi)
    · exact ne ((h (· = i)).mp (.inl rfl) j hj).symm
  · refine ⟨(· = i),fun a => ⟨fun h _ eq => eq.symm ▸ h.2,fun k => ?_⟩⟩
    exact ⟨.inl (k _ rfl),k _ rfl⟩

end Koto.Repair
