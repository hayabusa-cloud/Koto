import Proof.CallbackProjection

/-! A decision procedure for ordinary discard under every finite shallow stack. -/
namespace Koto.OpenHandler.Discard.Recursive.ShallowGraph
open Projection
variable {A P Q : Type} {R : A → Type} [DecidableEq A] [DecidableEq P] [DecidableEq Q]
variable (reply : (a : A) → Option (R a)) (alphabet : Enumeration A) (p : Graph A P) (q : Graph A Q)

/-- Replay a reported script. Supply the declared reply at each answerable
    step and hide the other labels for the rest of the observation. -/
def receiver : List A → Option A → PathTest R
  | [],z => .first z
  | a::u,z => match reply a with
    | some r => .answer a r (receiver u z)
    | none => .ignoreLabel a (receiver u z)

private theorem generated (w : List A) (b : Boundary) (t : PathTest R)
    (mem : t ∈ ShallowCuts.requirements reply w b) : ∃ u z, receiver reply u z = t := by
  cases w with
  | nil =>
    cases b with
    | pending => simp [ShallowCuts.requirements] at mem
    | returned =>
      obtain rfl : t = .first none := by simpa [ShallowCuts.requirements] using mem
      exact ⟨[],none,rfl⟩
  | cons a w =>
    rw [ShallowCuts.requirements] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨[],some a,rfl⟩
    · cases e : reply a with
      | some r =>
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (e ▸ mem)
        obtain ⟨u,z,rfl⟩ := generated w b t ht
        exact ⟨a::u,z,by simp [receiver,e]⟩
      | none =>
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (e ▸ mem)
        obtain ⟨u,z,rfl⟩ := generated (w.filter (· != a)) b t ht
        exact ⟨a::u,z,by simp [receiver,e]⟩
termination_by w.length
decreasing_by all_goals subst_vars; simp_wf <;> exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- Each subset stores its members in graph enumeration order. Equal subsets
    therefore compare as lists, and later steps reuse the computed members. -/
private abbrev Mask (xs : Enumeration T) := {items : List T // ∃ f : T → Bool, items = xs.values.filter f}

private def select (xs : Enumeration T) (f : T → Bool) : Mask xs :=
  ⟨xs.values.filter f,f,rfl⟩

private def member [DecidableEq T] {xs : Enumeration T} (m : Mask xs) : T → Bool := m.val.contains

private theorem member_select [DecidableEq T] (xs : Enumeration T) (f : T → Bool) : member (select xs f) = f := by
  funext x; apply Bool.eq_iff_iff.mpr; simp [member,select,xs.covers]

private theorem finiteMasks [DecidableEq T] (xs : Enumeration T) : Nonempty (Enumeration (Mask xs)) := by
  let extended : Domain (Option T) := ⟨none,fun _ => xs.option.values,xs.option.covers,inferInstance⟩
  let maps := extended.arrow Domain.bool
  refine ⟨⟨(maps.enumerate ()).map (fun f => select xs (fun x => f (some x))),?_⟩⟩
  rintro ⟨_,f,rfl⟩
  exact List.mem_map.mpr ⟨fun x => x.elim false f,maps.mem _,rfl⟩

private abbrev State := Mask alphabet × Mask p.states × Mask q.states

private theorem finiteSpace : Nonempty (Enumeration (State alphabet p q)) := by
  obtain ⟨hs⟩ := finiteMasks alphabet
  obtain ⟨ps⟩ := finiteMasks p.states
  obtain ⟨qs⟩ := finiteMasks q.states
  exact ⟨hs.pair (ps.pair qs)⟩

private def start : State alphabet p q :=
  (select alphabet (fun _ => false),select p.states (initial p),select q.states (initial q))

private def step (s : State alphabet p q) (a : A) : State alphabet p q :=
  let hidden := member s.1
  match reply a with
  | none => (select alphabet (hide hidden a),s.2)
  | some _ => (s.1,select p.states (advance alphabet p hidden (member s.2.1) a),
      select q.states (advance alphabet q hidden (member s.2.2) a))

private def differs (s : State alphabet p q) (z : Option A) :=
  finish alphabet q (member s.1) (member s.2.2) z && !finish alphabet p (member s.1) (member s.2.1) z

private theorem run (s : State alphabet p q) (u : List A) (z : Option A) :
    let e := u.foldl (step reply alphabet p q) s
    (finish alphabet p (member e.1) (member e.2.1) z = true ↔ Projection.Matches p (member s.1) (member s.2.1) (receiver reply u z)) ∧
    (finish alphabet q (member e.1) (member e.2.2) z = true ↔ Projection.Matches q (member s.1) (member s.2.2) (receiver reply u z)) := by
  induction u generalizing s with
  | nil => exact ⟨finish_iff ..,finish_iff ..⟩
  | cons a u ih =>
    have rest := ih (step reply alphabet p q s a)
    cases e : reply a with
    | none => simpa only [List.foldl_cons,step,e,member_select,receiver,hides] using rest
    | some r => simpa only [List.foldl_cons,step,e,member_select,receiver,answers alphabet] using rest

private theorem distinguishes (u : List A) (z : Option A) :
    differs alphabet p q (u.foldl (step reply alphabet p q) (start alphabet p q)) z = true ↔
      ShallowCuts.Matches q.source (receiver reply u z) ∧ ¬ShallowCuts.Matches p.source (receiver reply u z) := by
  obtain ⟨left,right⟩ := run reply alphabet p q (start alphabet p q) u z
  simp only [start,member_select,initial_iff] at left right
  simp only [differs,start,Bool.and_eq_true,Bool.not_eq_true',← left,← right,Bool.not_eq_true]

private def inspect (n : Search.Visit A (State alphabet p q)) :=
  (alphabet.option.values.find? (differs alphabet p q n.state)).map (n.reverseWord.reverse,·)

/-- Return a script and its final observation if a shallow receiver distinguishes
    the replacement. An answer step requires an actual supplied reply. -/
def difference : Option (List A × Option A) :=
  (Search.reachable alphabet (finiteSpace alphabet p q) (step reply alphabet p q) (start alphabet p q)).findSome? (inspect alphabet p q)

theorem difference_some {u : List A} {z : Option A} (found : difference reply alphabet p q = some (u,z)) :
    let s := (receiver reply u z).stack (X := Unit)
    Allows p.source s ∧ ¬Allows q.source s := by
  let states := Classical.choice (finiteSpace alphabet p q)
  obtain ⟨n,hn,code⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨key,hit,eq⟩ := Option.map_eq_some_iff.mp code
  cases eq
  rw [Search.reachable_eq_table alphabet states] at hn
  have access := Search.table_paths alphabet states (step reply alphabet p q) (start alphabet p q) n hn
  have bad := List.find?_some hit
  obtain ⟨after,before⟩ := (distinguishes reply alphabet p q _ _).mp (access.symm ▸ bad)
  exact ⟨(ShallowCuts.installation ..).mpr ⟨trivial,before⟩,fun ok => ((ShallowCuts.installation ..).mp ok).2 after⟩

private theorem included (clear : difference reply alphabet p q = none) (u : List A) (z : Option A) :
    ShallowCuts.Matches q.source (receiver reply u z) → ShallowCuts.Matches p.source (receiver reply u z) := by
  let states := Classical.choice (finiteSpace alphabet p q)
  obtain ⟨n,hn,eq⟩ := Search.table_covers alphabet states (step reply alphabet p q) (start alphabet p q) u
  rw [← Search.reachable_eq_table] at hn
  have misses := List.findSome?_eq_none_iff.mp clear n hn
  have absent : (alphabet.option.values.find? (differs alphabet p q n.state)) = none := by simpa [inspect] using misses
  have no := List.find?_eq_none.mp absent z (alphabet.option.covers z)
  intro after
  apply Classical.byContradiction
  intro before
  have hit := (distinguishes reply alphabet p q u z).mpr ⟨after,before⟩
  simp [eq,hit] at no

/-- The comparison decides preservation for all finite shallow stacks. Only a
    changed cut needs evidence that every missing reply on it has an empty type. -/
theorem difference_none (cl : ∀ w b, q.source.cut w b → ¬p.source.cut w b → MixedReplies.Classified reply w) :
    difference reply alphabet p q = none ↔ ShallowCuts.Preserves p.source q.source R := by
  constructor
  · intro clear
    refine (ShallowCuts.exact reply p.source q.source cl).mpr ⟨fun _ => trivial,?_⟩
    intro _ w b hw t ht
    obtain ⟨u,z,rfl⟩ := generated reply w b t ht
    exact included reply alphabet p q clear u z ⟨w,b,hw,ShallowCuts.detects_own reply w b _ ht⟩
  · intro all
    cases hit : difference reply alphabet p q with
    | none => rfl
    | some pair =>
      obtain ⟨u,z⟩ := pair
      obtain ⟨old,bad⟩ := difference_some _ _ _ _ hit
      exact (bad (all _ (PathTest.shallow _) old)).elim

end Koto.OpenHandler.Discard.Recursive.ShallowGraph
