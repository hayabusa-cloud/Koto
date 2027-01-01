import Tree
import Regroup

namespace Koto.Port.Tournament.Regroup

def Group.game : Group → Tree
  | .player _ v => .leaf v
  | .relay _ l r => .join l.game r.game

private theorem projection (t : Group) :
    t.game.seats = t.seats.map Prod.snd ∧ t.reduce.1 = winner t.game.seats := by
  induction t with
  | player i v => simp [Group.game,Group.seats,Tree.seats,Group.reduce,winner,pick]
  | relay i l r hl hr =>
    simp [Group.game,Group.seats,Tree.seats,Group.reduce,hl.2,hr.2,append,hl.1,hr.1,first,pick]

theorem decision (n : Network) :
    n.decision = winner (n.north.game.seats ++ n.south.game.seats) := by
  rw [append,Network.decision,(projection _).2,(projection _).2]
  rfl

theorem stable {a b : Network} (same : Compatible a b) : a.decision = b.decision := by
  rw [decision,decision,(projection _).1,(projection _).1,(projection _).1,(projection _).1,
    ← List.map_append, ← List.map_append]
  exact congrArg (fun xs => winner (xs.map Prod.snd)) same.2.1

private theorem truthful {t : Group} {b : Bid} (mem : b ∈ t.reduce.2) :
    b.sent = pick b.left b.right := by
  induction t with
  | player => simp [Group.reduce] at mem
  | relay i l r hl hr =>
    simp only [Group.reduce,List.mem_append,List.mem_singleton] at mem
    rcases mem with (e | e) | rfl
    · exact hl e
    · exact hr e
    · rfl

/-- A continuing relay uses its own original input pair and publication,
    then the new child routes. No second upward phase is permitted. -/
inductive Continue (book : List Bid) : Group → Rank → List Rank → Prop where
  | player {i v d} {result : Rank} (ok : player v v d = some result.val) :
    Continue book (.player i v) d [result]
  | relay {x y d l r xs ys} {b : Bid} {result : Rank}
    (seen : b ∈ book)
    (left : Continue book x l xs) (right : Continue book y r ys)
    (ok : relay b.left b.right b.sent d l r = some result.val) :
    Continue book (.relay b.id x y) d (result :: (xs ++ ys))

theorem forward (book : List Bid) (t : Group) (d : Rank) (rs : List Rank)
    (ready : ∀ i ∈ t.reduce.2.map Bid.id, ∃ b ∈ book, b.id = i ∧ b.sent = pick b.left b.right) :
    Continue book t d rs ↔ rs = answers d t.game := by
  constructor
  · intro h
    clear ready
    induction h with
    | player ok =>
      simp only [player_law,ite_true] at ok
      exact congrArg (fun v => [v]) (Fin.ext (Option.some.inj ok)).symm
    | relay _ _ _ ok ihx ihy =>
      rw [relay_law] at ok
      split at ok
      · rename_i h
        obtain ⟨_,rfl,rfl⟩ := h
        have := Fin.ext (Option.some.inj ok)
        simp [Group.game,answers,ihx,ihy,this]
      · contradiction
  · rintro rfl
    induction t with
    | player i v =>
      apply Continue.player
      simp [player_law]
    | relay i l r hl hr =>
      simp only [Group.reduce,List.map_append,List.map_singleton,List.mem_append,List.mem_singleton] at ready
      obtain ⟨b,seen,rfl,bid⟩ := ready i (Or.inr rfl)
      exact .relay seen (hl fun j m => ready j (.inl (.inl m)))
        (hr fun j m => ready j (.inl (.inr m))) (by simp [relay_law,bid])

def Resumed (c : Cut) (rs : List Rank) : Prop :=
  c.recipient = c.next.north.root ∧
  ∃ s xs ys, ∃ v : Rank,
    table c.old.north.reduce.1 c.old.south.reduce.1 c.award s = some v.val ∧
    Continue c.bids c.next.north c.award xs ∧ Continue c.bids c.next.south s ys ∧
    rs = v :: (xs ++ ys)

theorem completed {c : Cut} (same : Compatible c.old c.next) (recorded : c.bids.Perm c.old.book)
    (rs : List Rank) :
    Resumed c rs ↔ accept c ∧ Final c.next.north.game c.next.south.game rs := by
  have available (i : Nat) (mem : i ∈ c.next.names) :
      ∃ b ∈ c.bids, b.id = i ∧ b.sent = pick b.left b.right := by
    obtain ⟨b,old,rfl⟩ := List.mem_map.mp (same.2.2.1.mem_iff.mpr mem)
    exact ⟨b,recorded.mem_iff.mpr old,rfl,(List.mem_append.mp old).elim truthful truthful⟩
  have north := fun i h => available i (by
    rw [Network.names,Network.book,List.map_append]; exact List.mem_append_left _ h)
  have south := fun i h => available i (by
    rw [Network.names,Network.book,List.map_append]; exact List.mem_append_right _ h)
  have win : pick c.old.north.reduce.1 c.old.south.reduce.1 = c.next.decision := stable same
  rw [accept_iff,final_iff,← decision]
  simp only [Resumed,table_law,win,forward _ _ _ _ north,forward _ _ _ _ south,answers]
  simp only [Admissible,same,recorded,same.2.2.2.1,stable same,true_and]
  constructor
  · rintro ⟨bound,s,xs,ys,v,ok,rfl,rfl,rfl⟩
    split at ok
    · rename_i eq
      rw [eq.1,eq.2,Fin.ext (Option.some.inj ok)]
      exact ⟨⟨bound,rfl⟩,rfl⟩
    · contradiction
  · rintro ⟨⟨bound,h⟩,rfl⟩
    refine ⟨bound,c.next.decision,_,_,c.next.decision,ite_eq_left ⟨h,rfl⟩,rfl,rfl,?_⟩
    rw [h]

private theorem copies (t : Tree) (d : Rank) :
    0 < t.seats.length ∧ answers d t = List.replicate (2*t.seats.length-1) d := by
  induction t with
  | leaf => exact ⟨by decide +revert, rfl⟩
  | join l r hl hr =>
    simp only [Tree.seats,List.length_append,answers,hl.2,hr.2,List.replicate_append_replicate]
    refine ⟨by omega, ?_⟩
    rw [← List.replicate_succ]
    congr 1
    omega

theorem regrouped {a b : Network} (same : Compatible a b) (rs : List Rank) :
    Final b.north.game b.south.game rs ↔ Final a.north.game a.south.game rs := by
  have order : b.north.game.seats ++ b.south.game.seats =
      a.north.game.seats ++ a.south.game.seats := by
    rw [(projection _).1,(projection _).1,(projection _).1,(projection _).1,
      ← List.map_append,← List.map_append]
    exact congrArg (fun xs => xs.map Prod.snd) same.2.1.symm
  rw [final_iff,final_iff,(copies _ _).2,(copies _ _).2]
  simp only [Tree.seats,order]

/-- Even the whole vector of returned ranks matches an uninterrupted
    execution on the original tree. The internal bids need not match. -/
theorem uninterrupted {c : Cut} (ok : accept c) (rs : List Rank) :
    Resumed c rs ↔ Final c.old.north.game c.old.south.game rs := by
  obtain ⟨same,recorded,_⟩ := (accept_iff c).mp ok
  rw [completed same recorded,regrouped same,and_iff_right ok]

theorem exact (c : Cut) :
    accept c ↔ Compatible c.old c.next ∧ c.bids.Perm c.old.book ∧ ∃ rs, Resumed c rs := by
  constructor
  · intro h
    obtain ⟨same,recorded,_⟩ := (accept_iff c).mp h
    exact ⟨same,recorded,_,(completed same recorded _).mpr ⟨h,(final_iff _ _ _).mpr rfl⟩⟩
  · rintro ⟨same,recorded,rs,h⟩
    exact ((completed same recorded rs).mp h).1

-- Count committed send instructions in the linked suffix. The table
-- has published once. Every relay and player is waiting for the award.
private def sends (p : Interface) (pc : Nat) :=
  ((p.code.drop pc).filter fun | .send .. => true | _ => false).length

theorem suffix :
    sends Role0.endpoint 4 = 1 ∧ sends Role1.endpoint 3 = 2 ∧
    ∀ v : Rank, sends (seat v) 1 = 0 := by decide +kernel

def Network.remaining (n : Network) :=
  sends Role0.endpoint 4 + n.names.length * sends Role1.endpoint 3 +
    (n.seats.map fun e => sends (seat e.2) 1).sum

def Network.reports (n : Network) :=
  (n.seats.map Prod.fst ++ n.names).map fun i => (i,n.decision.val)

private theorem size (g : Group) : g.seats.length = g.reduce.2.length + 1 := by
  induction g with
  | player => rfl
  | relay i l r hl hr =>
    simp only [Group.reduce,Group.seats,List.length_append,List.length_singleton]
    omega

private theorem count (n : Network) : n.remaining + 1 = n.reports.length := by
  have players (xs : List (Nat × Rank)) : (xs.map fun e => sends (seat e.2) 1).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons e xs ih => rw [List.map_cons,List.sum_cons,ih,Nat.add_zero,suffix.2.2]
  simp only [Network.remaining,suffix.1,suffix.2.1,players,Network.reports,
    Network.seats,Network.names,Network.book,List.length_append,List.length_map,size]
  omega

theorem identities {a b : Network} (same : Compatible a b) :
    b.reports.Perm a.reports := by
  unfold Network.reports
  rw [same.2.1,stable same]
  exact (same.2.2.1.symm.append_left _).map _

/-- The outcome for each original identity is preserved independently of
    delivery order. One message is already waiting at the north root. -/
theorem account {c : Cut} {seen : List (Nat × Nat)} (ok : accept c)
    (delivered : seen.Perm c.next.reports) :
    seen.Perm c.old.reports ∧ (seen.map Prod.fst).Nodup ∧
    c.next.remaining = c.old.remaining ∧ c.next.remaining + 1 = seen.length := by
  obtain ⟨same,_⟩ := (accept_iff _).mp ok
  have original := delivered.trans (identities same)
  have unique : (c.old.reports.map Prod.fst).Nodup := by
    simpa [Network.reports,List.map_map,Function.comp_def] using same.1
  have sizeOld := original.length_eq.trans (count c.old).symm
  have sizeNew := delivered.length_eq.trans (count c.next).symm
  exact ⟨original,(original.map Prod.fst).nodup_iff.mpr unique,by omega,sizeNew.symm⟩

#print axioms rebind_iff
#print axioms earlier
#print axioms regrouped
#print axioms identities
#print axioms suffix
#print axioms account
#print axioms stable
#print axioms forward
#print axioms completed
#print axioms uninterrupted
#print axioms exact
end Koto.Port.Tournament.Regroup
