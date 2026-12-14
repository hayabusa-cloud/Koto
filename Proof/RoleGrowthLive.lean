import Proof.RoleGrowthWords
import Proof.RoleReports

/-! Decide the amount of history needed to answer future handler tests
    after binding any number of role positions to shared names. -/
namespace Koto.RecursiveFunctions.Usage.Roles
open Koto.OpenHandler.Discard Koto.OpenHandler.Discard.Recursive
open Cycle (requests after_path Adequate)

/-- A finite graph recognizing requests also answers every live test.
    Its cursor is determined by the visible replies, including aliases. -/
theorem finite_of_graph (g : Graph α Q) (name : Fin n → α) (R : α → Type)
    (exact : g.source = requests e name) : FiniteReports n e name R := by
  have hit (p : Residual n e) : (g.reached (p.word.map name)).isSome = true := by
    change g.source.cut _ .pending
    rw [exact]
    exact ⟨_,_,_,p.path,rfl,by simp⟩
  let send (p : Residual n e) := (g.reached (p.word.map name)).get (hit p)
  refine ⟨_,⟨g.states⟩,send,?_⟩
  intro Y s
  refine ⟨fun q => Allows {g with initial := q}.source s,fun p => ?_⟩
  suffices {g with initial := send p}.source = requests p.remaining name by rw [← this]
  suffices {g with initial := send p}.source.cut = (requests p.remaining name).cut from
    congrArg (OpenHandler.Discard.Recursive.Source.mk True) this
  funext w b
  apply propext
  rw [after_path p.path,← exact]
  change g.visible (w.foldl g.step (some (send p))) b = true ↔
    g.visible ((p.word.map name ++ w).foldl g.step (some g.initial)) b = true
  unfold send
  rw [List.foldl_append,Option.some_get]
  rfl

namespace Growth

variable (g : Growth (Fin n)) (name : Fin n → α)

theorem cuts (w : List α) (b : Boundary) :
    (requests g.program name).cut w b ↔ b = .pending ∧ (g.map name).covers w := by
  constructor
  · rintro ⟨u,a,z,p,rfl,ret⟩
    obtain ⟨k,t⟩ := (g.exact _).mpr ⟨_,_,p⟩
    refine ⟨?_,k,by rw [map_word]; exact t.map _⟩
    cases b with
    | pending => rfl
    | returned => exact False.elim (g.pending p ((ret rfl).symm ▸ Value.var))
  · rintro ⟨rfl,k,h⟩
    rw [map_word,List.prefix_map_iff] at h
    obtain ⟨u,t,rfl⟩ := h
    obtain ⟨_,_,p⟩ := (g.exact _).mp ⟨k,t⟩
    exact ⟨_,_,_,p,rfl,by simp⟩

theorem live (p : Residual n g.program) (w : List α) (b : Boundary) :
    (requests p.remaining name).cut w b ↔
      b = .pending ∧ (g.map name).covers (p.word.map name ++ w) := by
  rw [after_path p.path,g.cuts]

/-- Only the graph is reused. Source costs remain those of growing rounds. -/
def repeating (p : Growth α) : Cycle α := ⟨[],p.period,0,0⟩

private theorem repeating_word (p : Growth α) (i : Nat) :
    p.repeating.word i = copies p.period i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Cycle.word,ih,copies]; rfl

variable [DecidableEq α] {R : α → Type}

theorem repeat_exact (h : (g.map name).commutes) :
    (g.map name).repeating.graph.source = requests g.program name := by
  suffices (g.map name).repeating.graph.source.cut = (requests g.program name).cut from
    congrArg (OpenHandler.Discard.Recursive.Source.mk True) this
  funext w b
  apply propext
  rw [g.cuts,Cycle.graph_exact,period_exact _ h]
  simp only [Cycle.covers,repeating_word]

def atRound (i : Nat) : Residual n g.program := ⟨_,_,_,g.rounds i⟩

omit [DecidableEq α] in
theorem separated {i j : Nat} (gap : i + (g.map name).finish.length + 1 ≤ j)
    (eq : requests (g.atRound i).remaining name = requests (g.atRound j).remaining name) :
    (g.map name).commutes := by
  apply separate _ gap
  have atStart (k : Nat) (w : List α) :
      (requests (g.atRound k).remaining name).cut w .pending ↔
        (g.map name).covers ((g.map name).word k ++ w) := by
    rw [g.live,map_word]
    exact and_iff_right rfl
  intro w
  rw [← atStart,← atStart,eq]
  exact id

/-- Necessity uses a sparse family of reachable rounds. No shared phase,
    clock or upper bound on the age is available to the receiver. -/
theorem finite_iff (reply : ∀ a, R a) :
    FiniteReports n g.program name R ↔ (g.map name).commutes := by
  constructor
  · rintro ⟨M,⟨table⟩,send,adequate⟩
    apply Classical.byContradiction
    intro ne
    let stride := (g.map name).finish.length + 1
    let f := fun i : Fin (table.values.length+1) => send (g.atRound (i.val*stride))
    have apart (i j : Fin (table.values.length+1)) (lt : i.val < j.val) (eq : f i = f j) : False := by
      have bound := Nat.mul_le_mul_right stride lt
      rw [Nat.succ_mul] at bound
      apply ne
      apply g.separated name (i := i.val*stride) (j := j.val*stride)
      · unfold stride at *
        omega
      · exact (report_iff reply send).mp adequate _ _ eq
    have inject : Function.Injective f := by
      intro i j eq
      rcases Nat.lt_trichotomy i.val j.val with lt | h | gt
      · exact False.elim (apart i j lt eq)
      · exact Fin.ext h
      · exact False.elim (apart j i gt eq.symm)
    have unique : ((List.finRange (table.values.length+1)).map f).Nodup := (List.nodup_finRange _).map (f := f) (fun _ _ diff same => diff (inject same))
    have sub : (List.finRange (table.values.length+1)).map f ⊆ table.values :=
      fun m _ => table.covers m
    have bound := unique.length_le_of_subset sub
    simp at bound
    omega
  · intro h
    exact finite_of_graph _ name R (g.repeat_exact name h)

theorem age_exact (reply : ∀ a, R a) (ne : ¬(g.map name).commutes)
    (p q : Residual n g.program) :
    Indistinguishable (requests p.remaining name) (requests q.remaining name) R ↔
      p.word.length = q.word.length :=
  age_exact_of_infinite reply (fun finite => ne ((g.finite_iff name reply).mp finite)) p q

end Growth
end Koto.RecursiveFunctions.Usage.Roles
