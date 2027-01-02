import Proof.SourceFrame

/-! Lift the entire source interface over a disjoint row. The row
    alters operation cuts, including those inside recursive calls,
    without adding syntax to the method, policy or handler. -/
namespace Koto.SourceEntry
open Kernel
open Sequence (Resource State)
variable {V : Type} {I : Interface V} {D : Definitions V} {X Y : Port V}

theorem frame_empty (rs : List Resource) : frameRow empty rs = empty := by
  funext o s
  simp [frameRow,empty]

theorem frame_one (o : Op) (s : State) (rs : List Resource) :
    frameRow (one o s) rs = one o (s.frame rs) := by
  funext i t
  simp only [frameRow,one]
  apply propext
  constructor
  · rintro ⟨_,⟨eq,rfl⟩,rfl⟩; exact ⟨eq,rfl⟩
  · rintro ⟨eq,rfl⟩; exact ⟨_,⟨eq,rfl⟩,rfl⟩

theorem frame_union (d e : Row) (rs : List Resource) :
    frameRow (union d e) rs = union (frameRow d rs) (frameRow e rs) := by
  funext o s
  simp only [frameRow,union,or_and_right,exists_or]

theorem frame_seq (X Y : Port V) (rs : List Resource) :
    (seq X Y).frame rs = seq (X.frame rs) (Y.frame rs) := by
  simp only [seq,Port.frame,frame_union]

theorem Derive.frame (d : Derive I Γ s p X) (rs : List Resource) :
    Derive (I.frame rs) Γ (s.frame rs) p (X.frame rs) := by
  induction d with
  | pure a => simp only [Port.frame,frame_empty]; exact .pure a
  | letIn a _ ih => exact .letIn a ih
  | bind _ _ ih jh => rw [frame_seq]; exact .bind ih jh
  | thenDo _ _ ih jh => rw [frame_seq]; exact .thenDo ih jh
  | map _ f ih => exact .map ih f
  | branch a _ _ ih jh => simp only [Port.frame,frame_union]; exact .branch a ih jh
  | perform a => simp only [Port.frame,frame_one]; exact .perform a
  | call a => exact .call a
  | handle _ row sort last ih =>
    exact .handle ih (row.frame rs) sort (congrArg (fun s : State => s.frame rs) last)
  | eval e args => simp only [Port.frame,frame_empty]; exact .eval e args
  | action a => simp only [Port.frame,frame_empty]; exact .action (a.frame rs)

theorem AtPort.frame (d : AtPort I Γ s p X) (rs : List Resource) :
    AtPort (I.frame rs) Γ (s.frame rs) p (X.frame rs) := by
  obtain ⟨_,h,row⟩ := d
  exact ⟨_,h.frame rs,row.frame rs⟩

theorem ClauseType.frame (d : ClauseType I A s X Y Γ t c) (rs : List Resource) :
    ClauseType (I.frame rs) A (s.frame rs) (X.frame rs) (Y.frame rs) Γ (t.frame rs) c := by
  induction d with
  | stop eq h => exact .stop (congrArg (fun s : State => s.frame rs) eq) (h.frame rs)
  | resume a q => exact .resume a (q.frame rs)
  | bind p row _ ih => exact .bind (p.frame rs) (row.frame rs) ih
  | branch a _ _ ih jh => exact .branch a ih jh

theorem Retry.frame {r : Retry V} (d : r.accepts I f s X) (rs : List Resource) :
    r.accepts (I.frame rs) f (s.frame rs) (X.frame rs) := by
  cases r with
  | report =>
    obtain ⟨same,h⟩ := d
    exact ⟨congrArg (fun s : State => s.frame rs) same,h⟩
  | yieldTo | backoff =>
    obtain ⟨unit,_,wait⟩ := d
    exact ⟨unit,_,wait.frame rs⟩

theorem Covers.frame (d : Covers I X Y b) (rs : List Resource) :
    Covers (I.frame rs) (X.frame rs) (Y.frame rs) b := by
  cases d with
  | handler m p arms ret skip cut =>
    refine .handler m p arms (ret.frame rs) ?_ ?_
    · rintro o _ ⟨s,row,rfl⟩ miss
      exact ⟨_,skip _ _ row miss,rfl⟩
    · rintro o _ c ⟨s,row,rfl⟩ hit
      obtain ⟨pass,arm⟩ := cut _ _ _ row hit
      refine ⟨fun eq => (pass eq).frame rs,?_⟩
      cases m <;> exact arm.frame rs
  | reset arms sort same skip cut =>
    refine .reset arms sort (congrArg (fun s : State => s.frame rs) same) ?_ ?_
    · rintro o _ ⟨s,row,rfl⟩ miss
      exact ⟨_,skip _ _ row miss,rfl⟩
    · rintro i _ ⟨s,row,rfl⟩
      exact (cut i s row).frame rs
  | policy r f same done skip more blocked =>
    refine .policy r f (congrArg (fun s : State => s.frame rs) same) done ?_ ?_ ?_
    · rintro o _ ⟨s,row,rfl⟩ a b
      exact ⟨_,skip _ _ row a b,rfl⟩
    · rintro _ ⟨s,row,rfl⟩
      obtain ⟨eq,wrap⟩ := more _ row
      exact ⟨congrArg (fun s : State => s.frame rs) eq,wrap⟩
    · rintro _ ⟨s,row,rfl⟩
      exact Retry.frame (r := r) (blocked _ row) rs

theorem WellFormed.frame (wf : WellFormed I D) (rs : List Resource) :
    WellFormed (I.frame rs) D :=
  ⟨fun i => (wf.method i).frame rs,fun h => (wf.boundary h).frame rs,wf.pureValue,wf.reply⟩

end Koto.SourceEntry
