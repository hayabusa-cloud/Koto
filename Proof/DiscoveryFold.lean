import Proof.DiscoveryBroadcast

/-! A common withdrawal reaches every selected publication. Selective
    withdrawals need individual flags. Fold a fully covered pattern into
    the previous count, where each owner can detect the inversion. -/
namespace Koto.Discovery.Broadcast
open Batch Rollout Notice Receipt

variable {rs : List Route} {own common extra a c v q : List Event} {z : Event}
  {b : Batch} {p : Policy} {gs : List Gate} {es log : List Event}

def shared (rs : List Route) (own : List Event) (u : Event) :=
  own.all fun z => decide (u ∈ watch rs [z])

def universal (rs : List Route) (own : List Event) :=
  (watch rs own).filter (shared rs own)

def selective (rs : List Route) (own : List Event) :=
  (watch rs own).filter fun u => !shared rs own u

structure Layout (rs : List Route) (own common extra : List Event) : Prop where
  unique : (common ++ extra).Nodup
  all : ∀ u, u ∈ common ++ extra ↔ u ∈ watch rs own
  every : ∀ z ∈ own, Includes (watch rs [z]) common

theorem layout (unique : (watch rs own).Nodup) :
    Layout rs own (universal rs own) (selective rs own) := by
  constructor
  · rw [List.nodup_append]
    refine ⟨unique.filter _,unique.filter _,?_⟩
    simp only [universal,selective,List.mem_filter,Bool.not_eq_true']
    grind
  · simp only [List.mem_append,universal,selective,List.mem_filter,Bool.not_eq_true']
    grind
  intro z hz e he
  exact of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp he).2 z hz)

abbrev Marks (extra : List Event) := {e // e ∈ extra} → Bool

def flags (extra a : List Event) : Marks extra := fun e => decide (e.val ∈ a)

def flip (x : Marks extra) : Marks extra := fun e => !x e

def covers (rs : List Route) (own : List Event) (x : Marks extra) :=
  own.all fun z => extra.attach.any fun e => decide (e.val ∈ watch rs [z]) && x e

theorem covers_iff {x : Marks extra} : covers rs own x = true ↔
    ∀ z ∈ own, ∃ e, e.val ∈ watch rs [z] ∧ x e = true := by
  simp [covers]

def encode (rs : List Route) (own common extra a : List Event) : Nat × Marks extra :=
  let r := rank common a
  let x := flags extra a
  if 0 < r ∧ covers rs own x then (r - 1, flip x) else (r, x)

def Matches (q : List Event) (x : Marks extra) (v : List Event) :=
  ∀ e, e.val ∈ q → (x e = true ↔ e.val ∈ v)

/-- Uses just the local projection of v. -/
def Accept (q common : List Event) (msg : Nat × Marks extra) (v : List Event) :=
  (rank common v = msg.1 ∧ Matches q msg.2 v) ∨
  (rank common v = msg.1 + 1 ∧ Matches q (flip msg.2) v)

private theorem projected (prior : Seen q a v) :
    rank q v ≤ rank q a ∧ (rank q v = rank q a ↔ Agree q a v) := by
  have l : Includes (a ++ v) a := fun _ => List.mem_append_left _
  have r : Includes (a ++ v) v := fun _ => List.mem_append_right _
  have eq := (rank_iff (d := q) r).mpr fun e he =>
    ⟨List.mem_append_right _,fun h => (List.mem_append.mp h).elim (prior e he) id⟩
  rw [eq,eq_comm (a := rank q (a ++ v)),rank_iff l]
  refine ⟨decreases q l,?_⟩
  unfold Seen at prior
  simp only [Agree,List.mem_append]
  grind

theorem accept_iff (plan : Layout rs own common extra) (hz : z ∈ own)
    (prior : Seen (watch rs [z]) a v) :
    Accept (watch rs [z]) common (encode rs own common extra a) v ↔
      Agree (watch rs [z]) a v := by
  obtain ⟨le,eq⟩ := projected (q := common)
    (fun e he => prior e (plan.every z hz e he))
  have split : Agree (watch rs [z]) a v ↔
      rank common v = rank common a ∧ Matches (watch rs [z]) (flags extra a) v := by
    rw [eq]
    constructor
    · exact fun h => ⟨fun e he => h _ (plan.every z hz e he),
        fun e he => by simpa [flags] using h _ he⟩
    rintro ⟨left,right⟩ e he
    rcases List.mem_append.mp ((plan.all e).mpr (row hz he)) with he' | he'
    · exact left _ he'
    simpa [flags] using right ⟨e,he'⟩ he
  rw [split]
  unfold encode
  dsimp only
  split
  · rename_i fold
    obtain ⟨e,he,on⟩ := covers_iff.mp fold.2 z hz
    have impossible : ¬ Matches (watch rs [z]) (flip (flags extra a)) v := by
      intro h
      have yes := (h e he).mpr (prior _ he (of_decide_eq_true on))
      simp [flip,on] at yes
    have twice : flip (flip (flags extra a)) = flags extra a := by funext; simp [flip]
    simp only [Accept,impossible,twice,Nat.sub_add_cancel fold.1,and_false,false_or]
  simp only [Accept]
  exact or_iff_left fun h => by omega

/-- One delayed receipt can authorize separate transfers. Each acceptance
    is still serialized by its owner in the current attempt. -/
theorem install {s : Seat} (wf : WellFormed b es gs)
    (plan : Layout (routes gs es log) own common extra) (hz : z ∈ own)
    (path : Path (table gs es log [z]) {} s) (pending : s.moving = true)
    (sent : rank (table gs es log [z]) a ∈ s.replies)
    (earlier : Seen (table gs es log [z]) a s.replica)
    (accepted : Accept (table gs es log [z]) common
      (encode (routes gs es log) own common extra a) s.visible) :
    s.closed = false ∧ Same gs es log [z] s.replica s.visible := by
  have inv := invariant path
  have prior : Seen (table gs es log [z]) a s.visible :=
    fun e he h => inv.observed e (inv.copied e (earlier e he h))
  have eq := (projected prior).2.mpr ((accept_iff plan hz prior).mp accepted)
  apply Receipt.install wf path pending
  unfold Receipt.Ready
  rwa [eq]

theorem exact (wf : WellFormed b es gs) (plan : Layout (routes gs es log) own common extra) :
    Central gs es log own (encode (routes gs es log) own common extra) := by
  refine ⟨fun msg v z => Accept (table gs es log [z]) common msg v,?_⟩
  intro a v _ sub _ _ z hz
  exact (accept_iff plan hz (fun e _ => sub e)).trans (same_iff wf).symm

end Koto.Discovery.Broadcast
