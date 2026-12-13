import Proof.LinkSchedule

/-! Admission for independent instances of one checked pair. A paired
    arrival brings an offer and a request. A spare brings just an offer.
    Equal kinds remain distinct occurrences in the multiset of offers. -/
namespace Koto.Discovery

structure Kind where
  name : String
  accepts : List String
  keep : Bool
  deriving DecidableEq

structure Policy where
  host : String
  accepts : List String
  kinds : List Kind
  deriving DecidableEq

structure Slot where
  kind : Kind
  vacant : Bool
  deriving DecidableEq

def permitted (p : Policy) (s : Slot) : Prop :=
  s.kind ∈ p.kinds ∧ (s.vacant = true → s.kind.keep = true)

instance (p : Policy) (s : Slot) : Decidable (permitted p s) := by
  unfold permitted
  infer_instance

abbrev Admitted (p : Policy) (room : List Slot) :=
  ∀ s ∈ room, permitted p s

/-- Each occupied slot contributes exactly one client. A returning client
    may keep its own provider or use any of its declared substitutes. -/
def fits : List Slot → List String → Bool
  | [], out => out.isEmpty
  | s :: ss, out =>
    if s.vacant then fits ss out
    else match out with
      | [] => false
      | k :: ks => (k == s.kind.name || s.kind.accepts.contains k) && fits ss ks

structure Assignment where
  first : String
  others : List String
  unused : List String

/-- Permutation accounts for every individual slot, including unused
    providers and the original host. -/
abbrev Legal (p : Policy) (room : List Slot) (a : Assignment) : Prop :=
  (a.first = p.host ∨ a.first ∈ p.accepts) ∧ fits room a.others = true ∧
    (a.first :: (a.others ++ a.unused)).Perm (p.host :: room.map (·.kind.name))

def Forced (p : Policy) (room : List Slot) : Prop :=
  ∀ a, Legal p room a → a.first = p.host

def Stable (p : Policy) : Prop := ∀ room, Admitted p room → Forced p room

/-- Keep each client where it arrived, retaining all unoccupied slots. -/
theorem feasible (p : Policy) (room : List Slot) :
    ∃ a, Legal p room a ∧ a.first = p.host := by
  suffices h : ∃ xs ys, fits room xs = true ∧
      (xs ++ ys).Perm (room.map (·.kind.name)) by
    obtain ⟨xs, ys, fit, perm⟩ := h
    exact ⟨⟨p.host,xs,ys⟩, ⟨.inl rfl, fit, perm.cons _⟩, rfl⟩
  induction room with
  | nil => exact ⟨[], [], rfl, .refl _⟩
  | cons s ss ih =>
    obtain ⟨xs, ys, fit, perm⟩ := ih
    cases e : s.vacant with
    | false => exact ⟨s.kind.name :: xs, ys, by simp [fits,e,fit], perm.cons _⟩
    | true =>
      refine ⟨xs, s.kind.name :: ys, by simp [fits,e,fit], ?_⟩
      exact List.perm_middle.trans (perm.cons _)

abbrev Covers (p : Policy) (cut : List String) :=
  p.host ∉ cut ∧ ∀ k ∈ p.accepts, k ∈ cut

abbrev Keeps (cut : List String) (s : Slot) :=
  s.kind.name ∈ cut → s.vacant = false ∧ ∀ k ∈ s.kind.accepts, k ∈ cut

/-- Admission is decided per kind. No reachable offer can become spare. -/
abbrev Guards (p : Policy) (cut : List String) :=
  Covers p cut ∧ ∀ k ∈ p.kinds, k.name ∈ cut →
    k.keep = false ∧ ∀ b ∈ k.accepts, b ∈ cut

private theorem occupied (cut : List String) {room : List Slot} {out : List String}
    (hold : ∀ s ∈ room, Keeps cut s) (legal : fits room out = true) :
    (room.map (·.kind.name)).countP cut.contains ≤ out.countP cut.contains := by
  induction room generalizing out with
  | nil => simp
  | cons s ss ih =>
    have rest : ∀ t ∈ ss, Keeps cut t := fun t ht => hold t (List.mem_cons_of_mem _ ht)
    have head := hold s (by simp)
    cases ev : s.vacant with
    | true =>
      have miss : s.kind.name ∉ cut := fun inCut => by
        have closed := (head inCut).1
        simp [ev] at closed
      simpa [miss] using ih (out := out) rest (by simpa [fits,ev] using legal)
    | false =>
      cases out with
      | nil => simp [fits, ev] at legal
      | cons k ks =>
        simp [fits, ev] at legal
        have le := ih rest legal.2
        by_cases h : s.kind.name ∈ cut
        · have hk : k ∈ cut := legal.1.elim (fun eq => eq.symm ▸ h) ((head h).2 k)
          simpa [h, hk] using le
        simp [h] at le ⊢
        rw [List.countP_cons]
        omega

theorem forced {p : Policy} {room : List Slot} {cut : List String}
    (seeds : Covers p cut) (hold : ∀ s ∈ room, Keeps cut s) : Forced p room := by
  rintro a ⟨first, legal, perm⟩
  rcases first with same | other
  · exact same
  have atRoot := seeds.2 _ other
  have eq := perm.countP_eq cut.contains
  have le := occupied cut hold legal
  simp [atRoot, seeds.1] at eq le
  omega

theorem stable {p : Policy} {cut : List String} (guard : Guards p cut) : Stable p := by
  intro room ok
  refine forced guard.1 ?_
  intro s hs inside
  obtain ⟨declared, spare⟩ := ok s hs
  obtain ⟨kept, targets⟩ := guard.2 _ declared inside
  refine ⟨?_, targets⟩
  cases e : s.vacant with
  | false => rfl
  | true => have h := spare e
            simp [kept] at h

theorem ambiguous {p : Policy} {room : List Slot} {a : Assignment}
    (legal : Legal p room a) (changed : a.first ≠ p.host) : ¬ Forced p room :=
  fun claim => changed (claim a legal)

theorem unstable {p : Policy} {room : List Slot} (ok : Admitted p room)
    (different : ¬ Forced p room) : ¬ Stable p :=
  fun safe => different (safe room ok)

/-- The root asks first. Thereafter, replace the offer of one occupied
    client by any substitute that client accepts. -/
inductive Reach (p : Policy) (room : List Slot) : String → Prop
  | root {x} (accept : x ∈ p.accepts) : Reach p room x
  | next {k x} (present : Slot.mk k false ∈ room) (previous : Reach p room k.name)
      (accept : x ∈ k.accepts) : Reach p room x

/-- A walk records exactly which clients change providers. Each kind
    occurs at most once, so one instance of each suffices. -/
private inductive Walk (p : Policy) : String → List Kind → Prop
  | root {x} (accept : x ∈ p.accepts) : Walk p x []
  | extend {k x ks} (previous : Walk p k.name ks) (fresh : k ∉ ks)
      (accept : x ∈ k.accepts) : Walk p x (k :: ks)

private theorem Walk.truncate {p : Policy} {x ks k} (w : Walk p x ks) (used : k ∈ ks) :
    ∃ part, Walk p k.name part ∧ k ∉ part ∧ ∀ j ∈ part, j ∈ ks := by
  induction w with
  | root => simp at used
  | extend previous fresh _ ih =>
    rcases List.mem_cons.mp used with rfl | later
    · exact ⟨_,previous,fresh,fun _ h => List.mem_cons_of_mem _ h⟩
    obtain ⟨part,path,ok,subset⟩ := ih later
    exact ⟨part,path,ok,fun j h => List.mem_cons_of_mem _ (subset j h)⟩

private theorem simple {p : Policy} {room x} (path : Reach p room x) :
    ∃ ks, Walk p x ks ∧ ∀ k ∈ ks, Slot.mk k false ∈ room := by
  induction path with
  | root h => exact ⟨[], .root h, by simp⟩
  | @next k x here _ accept ih =>
    obtain ⟨ks,walk,present⟩ := ih
    by_cases used : k ∈ ks
    · obtain ⟨part,w,fresh,subset⟩ := walk.truncate used
      exact ⟨_, .extend w fresh accept, List.forall_mem_cons.mpr
        ⟨here,fun j h => present j (subset j h)⟩⟩
    exact ⟨_, .extend walk used accept, List.forall_mem_cons.mpr ⟨here,present⟩⟩

private theorem insert_client {k : Kind} {x} (accept : x ∈ k.accepts)
    (pre post : List Slot) {out} (fit : fits (pre ++ post) out = true) :
    ∃ result, fits (pre ++ ⟨k,false⟩ :: post) result = true ∧ result.Perm (x :: out) := by
  induction pre generalizing out with
  | nil => exact ⟨x :: out, by simpa [fits, accept] using fit, .refl _⟩
  | cons s ss ih =>
    cases e : s.vacant with
    | true =>
      obtain ⟨result,ok,perm⟩ := ih (out := out) (by simpa [fits,e] using fit)
      exact ⟨result,by simpa [fits,e] using ok,perm⟩
    | false =>
      cases out with
      | nil => simp [fits,e] at fit
      | cons y ys =>
        simp [fits,e] at fit
        obtain ⟨result,ok,perm⟩ := ih fit.2
        exact ⟨y :: result,by simpa [fits,e] using And.intro fit.1 ok,
          (perm.cons y).trans (.swap _ _ _)⟩

private theorem insert_spare (pre post : List Slot) (k : Kind) (out : List String) :
    fits (pre ++ ⟨k,true⟩ :: post) out = fits (pre ++ post) out := by
  induction pre generalizing out with
  | nil => rfl
  | cons s ss ih => cases e : s.vacant <;> cases out <;> simp [fits,e,ih]

/-- Give every displaced client a legal offer, assuming one extra copy
    of the last kind. Removing a slot and reinserting it at its original
    position preserves the client order even with repeated providers. -/
private theorem demand {p : Policy} {x ks} (w : Walk p x ks) (room : List Slot)
    (present : ∀ k ∈ ks, Slot.mk k false ∈ room) :
    ∃ first out free, first ∈ p.accepts ∧ fits room out = true ∧
      (first :: (out ++ free)).Perm (x :: room.map (·.kind.name)) := by
  induction w generalizing room with
  | @root x root =>
    obtain ⟨a,⟨_,fit,perm⟩,eq⟩ := feasible {p with host := x} room
    exact ⟨a.first,a.others,a.unused,by simpa [eq] using root,fit,perm⟩
  | @extend k x ks _ fresh accept ih =>
    obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp (present k (by simp))
    have remain (j) (hj : j ∈ ks) : Slot.mk j false ∈ pre ++ post := by
      have ne : j ≠ k := fun eq => fresh (eq ▸ hj)
      simpa [ne] using present j (List.mem_cons_of_mem _ hj)
    obtain ⟨first,out,free,root,fit,perm⟩ := ih _ remain
    obtain ⟨result,ok,move⟩ := insert_client accept pre post fit
    refine ⟨first,result,free,root,ok,?_⟩
    apply ((move.append_right free).cons first).trans
    apply (List.Perm.swap _ _ _).trans
    apply (perm.cons x).trans
    simp only [List.map_append, List.map_cons]
    exact List.perm_middle.symm.cons _

abbrev Boundary (p : Policy) (room : List Slot) (cut : List String) :=
  Covers p cut ∧ ∀ s ∈ room, Keeps cut s

theorem contained {p : Policy} {room cut} (guard : Boundary p room cut) {x}
    (path : Reach p room x) : x ∈ cut := by
  induction path with
  | root h => exact guard.1.2 _ h
  | next here _ accept ih => exact (guard.2 _ here ih).2 _ accept

/-- A path to the original host closes a cycle. A path to a spare leaves
    the original host unused. Both change the peer of the first client. -/
private theorem excludes {p : Policy} {room} (apart : p.host ∉ p.accepts)
    (h : Forced p room) :
    ¬Reach p room p.host ∧ ∀ k, Slot.mk k true ∈ room → ¬Reach p room k.name := by
  constructor
  · intro path
    obtain ⟨ks,w,present⟩ := simple path
    obtain ⟨first,out,free,root,fit,perm⟩ := demand w room present
    have eq := h ⟨first,out,free⟩ ⟨.inr root,fit,perm⟩
    exact apart (eq ▸ root)
  intro k here path
  obtain ⟨ks,w,present⟩ := simple path
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp here
  have remain (j) (hj : j ∈ ks) : Slot.mk j false ∈ pre ++ post := by
    simpa using present j hj
  obtain ⟨first,out,free,root,fit,perm⟩ := demand w _ remain
  have legal : Legal p (pre ++ ⟨k,true⟩ :: post) ⟨first,out,free ++ [p.host]⟩ := by
    refine ⟨.inr root, (insert_spare pre post k out).trans fit, ?_⟩
    simp only [← List.append_assoc]
    apply (List.perm_middle (l₁ := first :: (out ++ free)) (l₂ := [])).trans
    rw [List.append_nil]
    apply (perm.cons _).trans
    simp only [List.map_append, List.map_cons]
    exact List.perm_middle.symm.cons _
  exact apart (h _ legal ▸ root)

/-- An exact, least boundary for a concrete roster. -/
theorem forced_iff (p : Policy) (room : List Slot) (apart : p.host ∉ p.accepts) :
    Forced p room ↔ ∃ cut, Boundary p room cut ∧
      ∀ other, Boundary p room other → ∀ x ∈ cut, x ∈ other := by
  classical
  refine ⟨fun safe => ?_, fun ⟨_,guard,_⟩ => forced guard.1 guard.2⟩
  let names := p.accepts ++ room.flatMap (·.kind.accepts)
  let cut := names.filter (fun x => decide (Reach p room x))
  have mem (x) : x ∈ cut ↔ Reach p room x := by
    simp only [cut, List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun path => ⟨?_,path⟩⟩
    cases path with
    | root h => exact List.mem_append_left _ h
    | next here _ accept =>
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,here,accept⟩)
  obtain ⟨outside,noSpare⟩ := excludes apart safe
  refine ⟨cut, ⟨⟨fun h => outside ((mem _).mp h), fun _ h => (mem _).mpr (.root h)⟩,
    ?_⟩, fun _ guard _ h => contained guard ((mem _).mp h)⟩
  rintro ⟨k,v⟩ here inside
  have path : Reach p room k.name := (mem _).mp inside
  cases v with
  | true => exact False.elim (noSpare k here path)
  | false => exact ⟨rfl, fun _ h => (mem _).mpr (.next here path h)⟩

/-- Independent sites may combine their evidence exactly when a single
    boundary works for both. Separate proofs with different cuts can fail. -/
theorem append_iff (p : Policy) (a b : List Slot) (apart : p.host ∉ p.accepts) :
    Forced p (a ++ b) ↔ ∃ cut, Boundary p a cut ∧ Boundary p b cut := by
  constructor
  · intro h
    obtain ⟨cut,⟨seeds,hold⟩,_⟩ := (forced_iff p _ apart).mp h
    exact ⟨cut,⟨seeds,fun s hs => hold s (List.mem_append_left _ hs)⟩,
      seeds,fun s hs => hold s (List.mem_append_right _ hs)⟩
  rintro ⟨cut,left,right⟩
  exact forced left.1 fun s hs =>
    (List.mem_append.mp hs).elim (left.2 s) (right.2 s)

/-- Each reported name must be a root alternative or follow a name
    justified earlier in the certificate. -/
def justified (p : Policy) (room : List Slot) : List String → List String → Bool
  | _, [] => true
  | seen, x :: xs =>
    (p.accepts.contains x || room.any fun s =>
      !s.vacant && seen.contains s.kind.name && s.kind.accepts.contains x) &&
      justified p room (x :: seen) xs

theorem least {p : Policy} {room cut}
    (ok : justified p room [] cut = true) {other} (guard : Boundary p room other) :
    ∀ x ∈ cut, x ∈ other := by
  suffices go : ∀ seen rest, (∀ x ∈ seen, x ∈ other) →
      justified p room seen rest = true → ∀ x ∈ rest, x ∈ other from
    go [] cut (by simp) ok
  intro seen rest
  induction rest generalizing seen with
  | nil => simp
  | cons x xs ih =>
    intro earlier checked
    simp only [justified, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
      List.any_eq_true, Bool.not_eq_true'] at checked
    have here : x ∈ other := by
      rcases checked.1 with root | ⟨s,hs,⟨_,prev⟩,accept⟩
      · exact guard.1.2 x root
      exact (guard.2 s hs (earlier _ prev)).2 _ accept
    exact List.forall_mem_cons.mpr ⟨here, ih _ (List.forall_mem_cons.mpr ⟨here, earlier⟩) checked.2⟩

/-- One representative per kind, in its spare phase whenever permitted. -/
def sample (p : Policy) := p.kinds.map fun k => Slot.mk k k.keep

theorem sample_boundary (p : Policy) (cut) :
    Boundary p (sample p) cut ↔ Guards p cut := by
  simp [Boundary, sample, Guards, Keeps]

/-- One finite roster decides discovery for all finite populations. -/
theorem representative (p : Policy) (apart : p.host ∉ p.accepts) :
    Stable p ↔ Forced p (sample p) := by
  constructor
  · intro h
    apply h
    intro s hs
    obtain ⟨k,allowed,rfl⟩ := List.mem_map.mp hs
    exact ⟨allowed,fun e => e⟩
  intro safe
  obtain ⟨cut,guard,_⟩ := (forced_iff p _ apart).mp safe
  exact stable ((sample_boundary p cut).mp guard)

theorem stable_iff (p : Policy) (apart : p.host ∉ p.accepts) :
    Stable p ↔ ∃ cut, Guards p cut ∧ ∀ other, Guards p other → ∀ x ∈ cut, x ∈ other := by
  rw [representative p apart, forced_iff p _ apart]
  simp only [sample_boundary]

/-! A serialized pre-commit history. Retired names retain a generation
    watermark. No resource or transport operation is modeled by a ticket. -/

inductive Change where
  | join (kind : Kind)
  | leave
  | retire
  deriving DecidableEq

structure Event where
  id : String
  generation : Nat
  change : Change
  deriving DecidableEq

structure Ticket where
  id : String
  generation : Nat
  slot : Option Slot
  deriving DecidableEq

def advance (p : Policy) (e : Event) (old : Option Ticket) : Option Ticket :=
  let fresh (s : Option Slot) := some (Ticket.mk e.id e.generation s)
  match e.change with
  | .join k =>
    if k ∈ p.kinds ∧ (old.bind Ticket.slot).isNone ∧
        (old.map Ticket.generation).getD 0 < e.generation
    then fresh (some ⟨k,false⟩) else none
  | .leave | .retire =>
    match old with
    | some ⟨_,g,some s⟩ =>
      if e.generation ≠ g then none
      else if e.change = .leave ∧ s.vacant = false then
        fresh (if s.kind.keep then some ⟨s.kind,true⟩ else none)
      else if e.change = .retire ∧ s.vacant = true then fresh none else none
    | _ => none

def step (p : Policy) (book : List Ticket) (e : Event) : Option (List Ticket) :=
  (advance p e (book.find? (·.id == e.id))).map fun t =>
    t :: book.filter (·.id != e.id)

def replay (p : Policy) (events : List Event) :=
  events.foldlM (step p) ([] : List Ticket)

def slots (book : List Ticket) := book.filterMap Ticket.slot

def Valid (p : Policy) (book : List Ticket) : Prop :=
  book.Pairwise (fun a b => a.id ≠ b.id) ∧ Admitted p (slots book)

theorem stale (p : Policy) (e : Event) (old : Ticket)
    (h : e.generation < old.generation) : advance p e (some old) = none := by
  obtain ⟨id, g, s⟩ := old
  change e.generation < g at h
  cases s <;> cases ev : e.change <;>
    simp [advance, ev, Nat.ne_of_lt h, Nat.not_lt_of_ge (Nat.le_of_lt h)]

private theorem advance_valid {p : Policy} {e : Event} {old : Option Ticket} {t : Ticket}
    (before : ∀ u, old = some u → ∀ s, u.slot = some s → permitted p s)
    (ok : advance p e old = some t) :
    t.id = e.id ∧ ∀ s, t.slot = some s → permitted p s := by
  cases ev : e.change with
  | join k =>
    simp only [advance, ev] at ok
    split at ok
    · rename_i h
      cases ok
      exact ⟨rfl, fun _ eq => by cases eq; exact ⟨h.1, by simp⟩⟩
    contradiction
  | leave | retire =>
    cases old with
    | none => simp [advance, ev] at ok
    | some old =>
      obtain ⟨id,g,_ | s⟩ := old
      · simp [advance, ev] at ok
      have member := (before _ rfl s rfl).1
      cases keep : s.kind.keep <;> simp [advance, ev, keep] at ok <;>
        obtain ⟨_,_,rfl⟩ := ok <;> simp_all [permitted]

theorem step_valid {p : Policy} {book next : List Ticket} {e : Event}
    (prior : Valid p book) (h : step p book e = some next) : Valid p next := by
  obtain ⟨unique, valid⟩ := prior
  simp only [step, Option.map_eq_some_iff] at h
  obtain ⟨t, ok, rfl⟩ := h
  have present (u : Ticket) (hu : u ∈ book) (s : Slot) (eq : u.slot = some s) :
      permitted p s :=
    valid s (List.mem_filterMap.mpr ⟨u,hu,eq⟩)
  obtain ⟨name, now⟩ := advance_valid
    (fun u eq => present u (List.mem_of_find?_eq_some eq)) ok
  constructor
  · apply List.pairwise_cons.mpr
    refine ⟨?_, unique.filter _⟩
    intro u hu
    have other := (List.mem_filter.mp hu).2
    simpa [name, ne_comm] using other
  intro s hs
  obtain ⟨u, hu, eq⟩ := List.mem_filterMap.mp hs
  rcases List.mem_cons.mp hu with rfl | rest
  · exact now _ eq
  exact present u (List.mem_filter.mp rest).1 _ eq

theorem replay_valid {p : Policy} {events : List Event} {book : List Ticket}
    (ok : replay p events = some book) : Valid p book := by
  suffices go : ∀ (es : List Event) (start : List Ticket), Valid p start →
      es.foldlM (step p) start = some book → Valid p book from
    go events [] ⟨.nil, by simp [Admitted, slots]⟩ ok
  intro es
  induction es with
  | nil =>
    intro start hs eq
    change some start = some book at eq
    exact (Option.some.inj eq) ▸ hs
  | cons e es ih =>
    intro start hs eq
    cases he : step p start e with
    | none => simp [List.foldlM_cons, he] at eq
    | some next =>
      apply ih next (step_valid hs he)
      simpa [List.foldlM_cons, he] using eq

theorem through_changes {p : Policy} (policy : Stable p)
    {events : List Event} {book : List Ticket} (ok : replay p events = some book) :
    Forced p (slots book) := policy _ (replay_valid ok).2

/-! After commitment each client and its assigned provider instantiate
    a separate linked pair. The tag identifies that pair for the round. -/
abbrev Instances (n : Nat) := Fin n → Link.Network 2

def dispatch {n} (s : Instances n) (e : Fin n × Link.Event) (t : Instances n) : Prop :=
  Link.Commit (s e.1) e.2 (t e.1) ∧ ∀ j, j ≠ e.1 → t j = s j

def localTrace {n} (i : Fin n) (w : List (Fin n × Link.Event)) :=
  w.filterMap fun e => if e.1 = i then some e.2 else none

/-- Any interleaving is executable exactly when its per-instance traces
    are executable. Each step makes one original link commitment. -/
theorem interleave {n} {s t : Instances n} {w} :
    Concurrent.Path dispatch s w t ↔ ∀ i, Link.Run (s i) (localTrace i w) (t i) := by
  induction w generalizing s with
  | nil =>
    constructor
    · intro h i
      cases h
      exact .nil
    · intro h
      have eq : s = t := by
        funext i r
        have one : Link.Run (s i) [] (t i) := h i
        exact Option.some.inj (((Link.compose_iff ..).mp one).2 r)
      subst t
      exact .nil
  | cons e rest ih =>
    constructor
    · intro h
      cases h with
      | cons step tail =>
        intro i
        have run := ih.mp tail i
        by_cases eq : e.1 = i
        · subst i
          rw [show localTrace e.1 (e :: rest) = e.2 :: localTrace e.1 rest by simp [localTrace]]
          exact .cons step.1.legal step.1.step run
        rw [step.2 i (Ne.symm eq)] at run
        simpa [localTrace, eq] using run
    · intro h
      have one := h e.1
      rw [show localTrace e.1 (e :: rest) = e.2 :: localTrace e.1 rest by simp [localTrace]] at one
      obtain ⟨u, commit, tail⟩ : ∃ u, Link.Commit (s e.1) e.2 u ∧
          Link.Run u (localTrace e.1 rest) (t e.1) := by
        cases one with
        | cons legal step run => exact ⟨_, ⟨legal, step⟩, run⟩
      let mid : Instances n := fun i => if i = e.1 then u else s i
      apply Concurrent.Path.cons (t := mid)
      · exact ⟨by simpa [mid] using commit, fun j ne => by simp [mid, ne]⟩
      apply ih.mpr
      intro i
      by_cases eq : e.1 = i
      · subst i
        simpa [mid] using tail
      simpa [mid, Ne.symm eq, localTrace, eq] using h i

theorem finished {p : Policy} {room : List Slot} {a : Assignment}
    (fixed : Forced p room) (chosen : Legal p room a)
    {start finish : Link.Network 2} {history}
    (reference : Link.Run start history finish) (terminal : Link.Stopped finish)
    {last : Instances (a.others.length + 1)} {w}
    (run : Concurrent.Path dispatch (fun _ => start) w last)
    (done_ : ∀ i, Link.Stopped (last i)) :
    a.first = p.host ∧ ∀ i, last i = finish ∧ ∀ r : Fin 2,
      Link.ports r (localTrace i w) = Link.ports r history :=
  ⟨fixed _ chosen, fun i =>
    (interleave.mp run i).maximal_result (done_ i) reference terminal⟩

end Koto.Discovery
