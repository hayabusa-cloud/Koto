import Proof.EndpointReplacement

/-! All resume addresses for two finite images. The search follows common
    committed actions and visits the true arm first at a Boolean receive. -/
namespace Koto.RelocationTable

open Branch (Code Program Represents MachineRun Typed)

structure Site where
  pc : Nat
  dst : Nat
  pending : Program

def actionNext (code : Code) (pc : Nat) (a : Sequence.Action) : Option Nat :=
  match code[pc]? with
  | some (.action b i) => if b = a then some i else none
  | _ => none

def arms (code : Code) (pc : Nat) : Option (Nat × Nat) :=
  match code[pc]? with
  | some (.receive y n) => some (y,n)
  | _ => none

private theorem action_fetch (h : actionNext code pc a = some i) :
    code[pc]? = some (.action a i) := by
  unfold actionNext at h
  split at h <;> simp_all

private theorem receive_fetch (h : arms code pc = some (y,n)) :
    code[pc]? = some (.receive y n) := by
  unfold arms at h
  split at h <;> simp_all

/-- A path may stop at its current pair, cross the same action, or take the
    same receive outcome in both graphs. It carries the old pending program. -/
inductive Aligned (old new : Code) (site : Site) : Site → Prop where
  | here : Aligned old new site site
  | action : actionNext old pc a = some i → actionNext new dst a = some j →
      Aligned old new site ⟨i,j,p⟩ → Aligned old new site ⟨pc,dst,.seq a p⟩
  | yes : arms old pc = some (i,k) → arms new dst = some (j,l) →
      Aligned old new site ⟨i,j,p⟩ → Aligned old new site ⟨pc,dst,.receive p q⟩
  | no : arms old pc = some (i,k) → arms new dst = some (j,l) →
      Aligned old new site ⟨k,l,q⟩ → Aligned old new site ⟨pc,dst,.receive p q⟩

def visits (old new : Code) (pc dst : Nat) : Program → List Site
  | .pure v => [⟨pc,dst,.pure v⟩]
  | .seq a p => ⟨pc,dst,.seq a p⟩ :: (match actionNext old pc a, actionNext new dst a with
    | some i, some j => visits old new i j p
    | _, _ => [])
  | .receive p q => ⟨pc,dst,.receive p q⟩ :: (match arms old pc, arms new dst with
    | some (i,k), some (j,l) => visits old new i j p ++ visits old new k l q
    | _, _ => [])

theorem mem_visits : site ∈ visits old new pc dst p ↔ Aligned old new site ⟨pc,dst,p⟩ := by
  constructor
  · intro h
    induction p generalizing pc dst with
    | pure v =>
      have eq : site = ⟨pc,dst,.pure v⟩ := by simpa [visits] using h
      exact eq ▸ .here
    | seq a p ih =>
      simp only [visits, List.mem_cons] at h
      rcases h with eq | h
      · exact eq ▸ .here
      · split at h <;> try contradiction
        exact .action (by assumption) (by assumption) (ih h)
    | receive p q left right =>
      simp only [visits, List.mem_cons] at h
      rcases h with eq | h
      · exact eq ▸ .here
      · split at h <;> try contradiction
        rcases List.mem_append.mp h with h | h
        · exact .yes (by assumption) (by assumption) (left h)
        · exact .no (by assumption) (by assumption) (right h)
  · intro path
    generalize eq : (⟨pc,dst,p⟩ : Site) = start at path
    induction path generalizing pc dst p with
    | here => cases eq; cases p <;> simp [visits]
    | action a b _ ih => cases eq; simp [visits, a, b, ih rfl]
    | yes a b _ ih => cases eq; simp [visits, a, b, ih rfl]
    | no a b _ ih => cases eq; simp [visits, a, b, ih rfl]

theorem Aligned.represents (path : Aligned old new site start)
    (atStart : Represents old start.pc start.pending) : Represents old site.pc site.pending := by
  induction path with
  | here => exact atStart
  | action a _ _ ih =>
    cases atStart with
    | seq f tail => cases Option.some.inj (f.symm.trans (action_fetch a)); exact ih tail
  | yes a _ _ ih =>
    cases atStart with
    | receive f left _ => cases Option.some.inj (f.symm.trans (receive_fetch a)); exact ih left
  | no a _ _ ih =>
    cases atStart with
    | receive f _ right => cases Option.some.inj (f.symm.trans (receive_fetch a)); exact ih right

/-- An aligned path from a well-typed source admits an actual common schedule
    of successful polls. Both machines reach the cut in the same state. -/
theorem Aligned.arrival (path : Aligned old new site start) (typed : Typed start.pending s out) :
    ∃ rs after, MachineRun old ⟨start.pc,s⟩ rs ⟨site.pc,after⟩ ∧
      MachineRun new ⟨start.dst,s⟩ rs ⟨site.dst,after⟩ ∧ Typed site.pending after out := by
  induction path generalizing s with
  | here => exact ⟨[],s,.nil,.nil,typed⟩
  | action a b _ ih =>
    cases typed with
    | seq valid tail =>
      obtain ⟨rs, after, l, r, t⟩ := ih tail
      exact ⟨⟨⟨0,.ok⟩,false⟩ :: rs, after, .cons (.commit (action_fetch a) valid) l,
        .cons (.commit (action_fetch b) valid) r, t⟩
  | yes a b _ ih =>
    cases typed with
    | receive valid left _ =>
      obtain ⟨rs, after, l, r, t⟩ := ih left
      exact ⟨⟨⟨0,.ok⟩,true⟩ :: rs, after, .cons (.receive (receive_fetch a) valid) l,
        .cons (.receive (receive_fetch b) valid) r, t⟩
  | no a b _ ih =>
    cases typed with
    | receive valid _ right =>
      obtain ⟨rs, after, l, r, t⟩ := ih right
      exact ⟨⟨⟨0,.ok⟩,false⟩ :: rs, after, .cons (.receive (receive_fetch a) valid) l,
        .cons (.receive (receive_fetch b) valid) r, t⟩

def Eligible (old new : Code) (p : Program) (pc dst : Nat) : Prop :=
  ∃ rest, Aligned old new ⟨pc,dst,rest⟩ ⟨0,0,p⟩ ∧ Represents new dst rest

def candidates (old new : Code) (p : Program) : List (Nat × Nat) :=
  ((visits old new 0 0 p).filter fun site => Branch.matchCode new site.dst site.pending).map
    fun site => (site.pc,site.dst)

theorem mem_candidates : (pc,dst) ∈ candidates old new p ↔ Eligible old new p pc dst := by
  constructor
  · intro h
    obtain ⟨⟨i,j,rest⟩, found, eq⟩ := List.mem_map.mp h
    cases eq
    obtain ⟨visit, located⟩ := List.mem_filter.mp found
    exact ⟨rest, mem_visits.mp visit, Branch.matchCode_sound located⟩
  · rintro ⟨rest, route, rep⟩
    exact List.mem_map.mpr ⟨⟨pc,dst,rest⟩,
      List.mem_filter.mpr ⟨mem_visits.mpr route, Branch.matchCode_complete rep⟩, rfl⟩

/-- One entry per old instruction. Shared old addresses select the first
    eligible occurrence in the common traversal. -/
def table (old new : Code) (p : Program) : List (Option Nat) :=
  let pairs := candidates old new p
  (List.range old.length).map fun pc => pairs.lookup pc

private theorem row_at (h : pc < old.length) :
    (table old new p)[pc]? = some ((candidates old new p).lookup pc) := by
  simp [table, h]

theorem selected (row : (table old new p)[pc]? = some (some dst)) : Eligible old new p pc dst := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp row
  simp only [table, List.length_map, List.length_range] at bound
  rw [row_at bound] at row
  obtain ⟨l,r,parts,_⟩ := List.lookup_eq_some_iff.mp (Option.some.inj row)
  apply mem_candidates.mp
  simp [parts]

theorem missing_iff (bound : pc < old.length) :
    (table old new p)[pc]? = some none ↔ ∀ dst, ¬ Eligible old new p pc dst := by
  rw [row_at bound, Option.some.injEq, List.lookup_eq_none_iff]
  constructor
  · intro absent dst h
    exact (by simpa using absent (pc,dst) (mem_candidates.mpr h) : False)
  · rintro absent ⟨i,j⟩ member
    simp only [bne_iff_ne]
    intro same
    subst i
    exact absent j (mem_candidates.mp member)

/-- Every selected row comes with both representations, even when a different
    old history than the one that located the destination reaches this row. -/
theorem same_continuation (entry : Represents old 0 p)
    (row : (table old new p)[pc]? = some (some dst)) :
    ∃ rest, Represents old pc rest ∧ Represents new dst rest := by
  obtain ⟨rest, path, revised⟩ := selected row
  exact ⟨rest, path.represents entry, revised⟩

theorem switched_source (specialized : Surface.specialize source env = some p)
    (entry : Represents old 0 p) (row : (table old new p)[pc]? = some (some dst))
    (pre : MachineRun old ⟨0,initial⟩ past ⟨pc,s⟩) (post : MachineRun new ⟨dst,s⟩ future last) :
    ∃ q env' rest, Surface.Run ⟨source,env,initial⟩ (past ++ future) ⟨q,env',last.state⟩ ∧
      Surface.Specializes q env' rest ∧ Represents new last.position rest := by
  obtain ⟨_, before, after⟩ := same_continuation entry row
  exact EndpointReplacement.switched_source specialized entry before after pre post

end Koto.RelocationTable
