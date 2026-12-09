import Proof.CallbackCuts
import Proof.HandlerTests

/-! Which operation prefixes and returns can a finite typed handler stack observe? -/

namespace Koto.OpenHandler.Discard.Recursive
open SavedStack (Stack OpenFrame)
variable {Op : Type} {R : Op → Type}

private abbrev Stage (R : Op → Type) := Handler Op R Unit Unit Unit
private abbrev Stages (R : Op → Type) := Stack (OpenFrame Op R) Unit Unit

private def select [DecidableEq Op] (a : Op) : Stage R where
  onReturn := .ask a (.ret fun _ => ())
  clause b := if b = a then some (.stop ()) else none

private def requireRequest : Stage R where
  onReturn := .act (fun _ => .close) (.ret id)
  clause _ := some (.stop ())

private def consume [DecidableEq Op] (a : Op) (r : R a) : Stage R where
  onReturn := .ret id
  clause b := if h : a = b then some (.resume (h ▸ r) (.ret id)) else some (.stop ())

/-- Look for a supplied sequence of replies and one final request. The last
    request needs no reply. Upon a match an actual shallow return clause owes a close. -/
def watch [DecidableEq Op] (last : Op) : List (Sigma R) → Stages R
  | [] => .push (.delimiter .shallow (select last)) (.push (.delimiter .shallow requireRequest) .done)
  | ⟨a,r⟩::ps => .push (.delimiter .shallow (consume a r)) (watch last ps)

private theorem select_quiet [DecidableEq Op] (a : Op) (w : List Op) (e : Boundary) :
    handleCut false (select (R := R) a) w (fun _ _ => true) e = true := by
  induction w with
  | nil => cases e <;> rfl
  | cons b w ih =>
    by_cases eq : b = a
    · simp [select,handleCut,eq]
    · simpa [select,handleCut,eq] using ih

private theorem return_id (k : Observer Op) (w : List Op) (e : Boundary) :
    follow (.ret id : Frames Op R Unit Unit) k w e = k w e := by
  cases e <;> simp [follow,test]

theorem watch_exact [DecidableEq Op] (last : Op) (ps : List (Sigma R)) (w : List Op) (e : Boundary) :
    install (watch last ps) (fun _ _ => true) w e = !decide (List.IsPrefix (ps.map Sigma.fst ++ [last]) w) := by
  induction ps generalizing w e with
  | nil =>
    cases w with
    | nil => cases e <;> rfl
    | cons b w =>
      by_cases eq : b = last
      · subst b; cases e <;> simp [watch,install,reinstalls,handleCut,select,requireRequest,test]
      · have ne : last ≠ b := Ne.symm eq
        simpa [watch,install,reinstalls,handleCut,select,requireRequest,test,eq,ne] using
          select_quiet (R := R) last w e
  | cons pair ps ih =>
    obtain ⟨a,r⟩ := pair
    cases w with
    | nil => cases e <;> simp [watch,install,handleCut,consume,test,ih]
    | cons b w =>
      by_cases eq : a = b
      · subst b; simpa [watch,install,reinstalls,handleCut,consume,return_id] using ih w e
      · simp [watch,install,reinstalls,handleCut,consume,eq,ih]

def encodeReplies (answer : ∀ a, R a) (ps : List Op) : List (Sigma (Reply R)) :=
  ps.map fun a => ⟨some a, answer a⟩

private theorem encoded_names (answer : ∀ a, R a) (ps : List Op) :
    (encodeReplies answer ps).map Sigma.fst = ps.map some := by
  simp [encodeReplies,List.map_map,Function.comp_def]

private def watchReturn [DecidableEq Op] (ps : List (Sigma (Reply R))) : TestStack R Unit Unit :=
  .push (.bind (.ask none (.ret fun _ => ()))) (watch none ps)

def returnsExactly [DecidableEq Op] (answer : ∀ a, R a) (w : List Op) : TestStack R Unit Unit :=
  watchReturn (encodeReplies answer w)

private theorem no_marker (w v : List Op) : ¬List.IsPrefix (w.map some ++ [none]) (v.map some) := by
  induction w generalizing v with
  | nil => cases v <;> simp
  | cons a w ih => cases v <;> simp [ih]

private theorem last_marker (w v : List Op) :
    List.IsPrefix (w.map some ++ [none]) (v.map some ++ [none]) ↔ w = v := by
  induction w generalizing v with
  | nil => cases v <;> simp
  | cons a w ih => cases v <;> simp [ih]

private theorem watchReturn_exact [DecidableEq Op] (ps : List (Sigma (Reply R))) (w v : List Op)
    (names : ps.map Sigma.fst = w.map some) (e : Boundary) :
    install (watchReturn ps) (fun _ _ => true) (v.map some) e =
      !(decide (e = .returned) && decide (w = v)) := by
  cases e <;> simp [watchReturn,install,follow,test,watch_exact,names,no_marker,last_marker]

theorem returns_exact [DecidableEq Op] (answer : ∀ a, R a) (w v : List Op) (e : Boundary) :
    install (returnsExactly answer w) (fun _ _ => true) (v.map some) e =
      !(decide (e = .returned) && decide (w = v)) :=
  watchReturn_exact _ w v (encoded_names answer w) e

/-- Test the producer without granting it the observer's private return marker. -/
def Allows (p : Source Op) (s : TestStack R Unit Y) : Prop :=
  p.permits ∧ ∀ w b, p.cut w b → install s (fun _ _ => true) (w.map some) b = true

def Indistinguishable (p q : Source Op) (R : Op → Type) : Prop :=
  ∀ {Y : Type} (s : TestStack R Unit Y), Allows p s ↔ Allows q s

/-- Legal source cuts contain their root and all earlier pending prefixes. -/
structure Coherent (p : Source Op) : Prop where
  root : p.cut [] .pending
  earlier : ∀ u v b, p.cut (u ++ v) b → p.cut u .pending

private theorem returned_with [DecidableEq Op] (ps : List (Sigma (Reply R))) (p : Source Op)
    (ok : p.permits) (w : List Op) (names : ps.map Sigma.fst = w.map some) :
    Allows p (watchReturn ps) ↔ ¬p.cut w .returned := by
  constructor
  · intro h hw; simpa [watchReturn_exact ps w _ names] using h.2 w .returned hw
  · intro absent
    refine ⟨ok,?_⟩
    intro v e hv
    cases e with
    | pending => simp [watchReturn_exact ps w _ names]
    | returned => have ne : w ≠ v := fun eq => absent (eq ▸ hv)
                  simp [watchReturn_exact ps w _ names,ne]

theorem returned_test [DecidableEq Op] (answer : ∀ a, R a) (p : Source Op) (ok : p.permits) (w : List Op) :
    Allows p (returnsExactly answer w) ↔ ¬p.cut w .returned :=
  returned_with _ p ok w (encoded_names answer w)

private theorem map_prefix (u v : List Op) :
    List.IsPrefix (u.map some) (v.map some) ↔ List.IsPrefix u v := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih => cases v <;> simp [ih]

private theorem prefix_with [DecidableEq Op] (ps : List (Sigma (Reply R))) (p : Source Op) (ok : p.permits)
    (hp : Coherent p) (pre : List Op) (last : Op) (names : ps.map Sigma.fst = pre.map some) :
    Allows p (watch (some last) ps) ↔ ¬p.cut (pre ++ [last]) .pending := by
  have eq (v : List Op) (e : Boundary) :
      install (watch (some last) ps) (fun _ _ => true) (v.map some) e = true ↔
        ¬List.IsPrefix (pre ++ [last]) v := by
    rw [watch_exact, names]
    change (!decide (List.IsPrefix (pre.map some ++ [some last]) (v.map some)) = true) ↔ _
    simpa using not_congr (map_prefix (pre ++ [last]) v)
  constructor
  · intro h hu
    exact (eq _ _).mp (h.2 _ .pending hu) (List.prefix_refl _)
  · intro absent
    refine ⟨ok,?_⟩
    intro v e hv
    apply (eq _ _).mpr
    rintro ⟨t,rfl⟩
    exact absent (hp.earlier _ t e hv)

theorem prefix_test [DecidableEq Op] (answer : ∀ a, R a) (p : Source Op) (ok : p.permits)
    (hp : Coherent p) (pre : List Op) (last : Op) :
    Allows p (watch (some last) (encodeReplies answer pre)) ↔ ¬p.cut (pre ++ [last]) .pending :=
  prefix_with _ p ok hp pre last (encoded_names answer pre)

private def collectReplies (reply : (a : Op) → Option (R a)) : List Op → Option (List (Sigma (Reply R)))
  | [] => some []
  | a::w => do
    let r ← reply a
    let tail ← collectReplies reply w
    return ⟨some a,r⟩ :: tail

private theorem collected (reply : (a : Op) → Option (R a)) (w : List Op) :
    (collectReplies reply w).isSome = w.all (fun a => (reply a).isSome) ∧
      ∀ ps, collectReplies reply w = some ps → ps.map Sigma.fst = w.map some := by
  induction w with
  | nil => simp [collectReplies]
  | cons a w ih =>
    cases e : reply a <;> cases t : collectReplies reply w <;> simp_all [collectReplies]

/-- Observe one source cut. The endpoint of a pending word needs no reply.
    The empty pending word is shared by all coherent sources. -/
def observeCut? [DecidableEq Op] (reply : (a : Op) → Option (R a)) (w : List Op) : Boundary → Option (TestStack R Unit Unit)
  | .returned => (collectReplies reply w).map watchReturn
  | .pending => match w.reverse with
    | [] => none
    | a::u => (collectReplies reply u.reverse).map (watch (some a))

theorem observeCut_available [DecidableEq Op] (reply : (a : Op) → Option (R a)) (w : List Op) (b : Boundary)
    (nonempty : b = .pending → w ≠ []) :
    (observeCut? reply w b).isSome =
      (if b = .returned then w else w.dropLast).all (fun a => (reply a).isSome) := by
  cases b with
  | returned => simp [observeCut?,(collected reply w).1]
  | pending =>
    rcases List.eq_nil_or_concat w with rfl | ⟨u,a,rfl⟩
    · exact False.elim (nonempty rfl rfl)
    · simp [observeCut?,List.concat_eq_append,(collected reply u).1]

theorem observeCut_spec [DecidableEq Op] (reply : (a : Op) → Option (R a)) (w : List Op) (b : Boundary)
    {s : TestStack R Unit Unit} (built : observeCut? reply w b = some s)
    (p : Source Op) (ok : p.permits) (co : Coherent p) : Allows p s ↔ ¬p.cut w b := by
  cases b with
  | returned =>
    obtain ⟨ps,yes,rfl⟩ := Option.map_eq_some_iff.mp built
    exact returned_with _ p ok w ((collected reply w).2 ps yes)
  | pending =>
    rcases List.eq_nil_or_concat w with rfl | ⟨u,a,rfl⟩
    · contradiction
    · simp only [observeCut?,List.concat_eq_append,List.reverse_append,List.reverse_singleton,List.singleton_append,
        List.reverse_reverse] at built
      obtain ⟨ps,yes,rfl⟩ := Option.map_eq_some_iff.mp built
      simpa [List.concat_eq_append] using prefix_with _ p ok co u a ((collected reply u).2 ps yes)

/-- With a reply for each label and a fresh observer marker, ordinary discard under
    all finite installations determines both the pending and returning languages. -/
theorem clients_iff [DecidableEq Op] (answer : ∀ a, R a) (p q : Source Op) (hp : Coherent p) (hq : Coherent q) :
    Indistinguishable p q R ↔ (p.permits ↔ q.permits) ∧
      (p.permits → ∀ w b, p.cut w b ↔ q.cut w b) := by
  constructor
  · intro clients
    have idTest := clients (.done : TestStack R Unit Unit)
    have permission : p.permits ↔ q.permits := by simpa [Allows,install] using idTest
    refine ⟨permission,?_⟩
    intro pp w e
    have qq := permission.mp pp
    cases e with
    | returned =>
      classical
      simpa [returned_test answer p pp, returned_test answer q qq] using
        not_congr (clients (returnsExactly answer w))
    | pending =>
      rcases List.eq_nil_or_concat w with rfl | ⟨pre,last,rfl⟩
      · exact iff_of_true hp.root hq.root
      · classical
        simpa [prefix_test answer p pp hp, prefix_test answer q qq hq] using
          not_congr (clients (watch (some last) (encodeReplies answer pre)))
  · rintro ⟨per,obs⟩ _ s
    exact ⟨fun h => ⟨per.mp h.1, fun w e hq => h.2 w e ((obs h.1 w e).mpr hq)⟩,
      fun h => ⟨per.mpr h.1, fun w e hp => h.2 w e ((obs (per.mpr h.1) w e).mp hp)⟩⟩

/-- Retain the real returns and just the unfinished prefixes that they force.
    Every source also admits the empty unfinished cut. -/
def fromReturns (p : Source Op) : Source Op where
  permits := p.permits
  cut w
    | .returned => p.cut w .returned
    | .pending => w = [] ∨ ∃ tail, p.cut (w ++ tail) .returned

theorem coherent_returns (p : Source Op) : Coherent (fromReturns p) := by
  refine ⟨Or.inl rfl, ?_⟩
  intro u v e h
  cases e with
  | returned => exact Or.inr ⟨v,h⟩
  | pending =>
    rcases h with empty | ⟨t,ht⟩
    · exact Or.inl (List.append_eq_nil_iff.mp empty).1
    · exact Or.inr ⟨v ++ t, by simpa [List.append_assoc] using ht⟩

private theorem install_root (s : Stack (OpenFrame Op R) X Y) (k : Observer Op) :
    install s k [] .pending = k [] .pending := by
  induction s with
  | done => rfl
  | push f s ih => cases f <;> exact ih

/-- A check against the return-generated source needs only the existing finite
    semantics on normally returning words, even when the set of those words is empty. -/
theorem allows_from_returns (p : Source Op) (s : TestStack R Unit Y) :
    Allows (fromReturns p) s ↔ p.permits ∧
      ∀ w, p.cut w .returned → pull s (fun _ => true) (w.map some) = true := by
  constructor
  · intro h; exact ⟨h.1, fun w hw => by simpa [install_return] using h.2 w .returned hw⟩
  · rintro ⟨perm, pass⟩
    refine ⟨perm,?_⟩
    intro w e h
    cases e with
    | returned => simpa [install_return] using pass w h
    | pending =>
      rcases h with rfl | ⟨t,ht⟩
      · exact install_root s _
      · apply install_closed s (k := fun _ _ => true) (by intro _ _ _ _; rfl) (w.map some) (t.map some) .returned
        simpa [install_return] using pass _ ht

/-- Returning paths suffice exactly when each observable nonempty pending prefix
    can still occur on a returning path. A permanently silent source needs no such path. -/
theorem returns_suffice_iff [DecidableEq Op] (answer : ∀ a, R a) (p : Source Op)
    (hp : Coherent p) (perm : p.permits) :
    (∀ {Y : Type} (s : TestStack R Unit Y), Allows p s ↔
      ∀ w, p.cut w .returned → pull s (fun _ => true) (w.map some) = true) ↔
        ∀ w, p.cut w .pending → w ≠ [] → ∃ t, p.cut (w ++ t) .returned := by
  have agree {Y : Type} (s : TestStack R Unit Y) :
      Allows (fromReturns p) s ↔ ∀ w, p.cut w .returned → pull s (fun _ => true) (w.map some) = true := by
    simpa [perm] using allows_from_returns p s
  constructor
  · intro h w hw ne
    have clients : Indistinguishable p (fromReturns p) R := fun s => (h s).trans (agree s).symm
    have ko := ((clients_iff answer p _ hp (coherent_returns p)).mp clients).2 perm w .pending
    exact (ko.mp hw).resolve_left ne
  · intro h Y s
    apply Iff.trans _ (agree s)
    apply (clients_iff answer p _ hp (coherent_returns p)).mpr
    refine ⟨Iff.rfl,?_⟩
    intro _ w e
    cases e with
    | returned => rfl
    | pending =>
      constructor
      · intro hw
        by_cases eq : w = []
        · exact Or.inl eq
        · exact Or.inr (h w hw eq)
      · rintro (rfl | ⟨t,ht⟩)
        · exact hp.root
        · exact hp.earlier w t .returned ht

end Koto.OpenHandler.Discard.Recursive
