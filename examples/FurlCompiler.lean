import FurlObstruction

/-! Local observations, physical queues and the decoded stream in a
single judgement. Each row is one observed occurrence. -/
namespace Koto.FurlCompiler
open FurlFlow FurlQueue FurlCost FurlObstruction FurlGraph FurlRun

variable {H R S O P B : Type} [DecidableEq P]
  (g : Contract H R S O) (lane : S → P) (word : S → B)

def Installed (listen : R → P → Prop) (read : R → P → B → Option O) :=
  (∀ h, Correct (g.flow h) (ports g lane h) (fun i => listen (g.waitAt h i))
    (fun i => word (g.sendAt h i))) ∧
  ∀ h i, read (g.waitAt h i) (ports g lane h i) (word (g.sendAt h i)) = some (g.result h i)

theorem lower (listen read) :
    Installed g lane word listen read ↔ Run g lane word listen read := by
  simp only [Installed,character,Run]

theorem principal : (∃ l r, Installed g lane word l r) ↔ Hazard g lane ∧ Data g lane word := by
  simp only [lower,FurlGraph.exact]

def decode (h : H) (read : R → P → B → Option O) (rows : List (P × B)) :=
  rows.zipIdx.map fun (z,i) => read (g.waitAt h i) z.1 z.2

theorem result {listen read} (v : Installed g lane word listen read) (h : H)
    {n cap es ys t u} (pos : ∀ p, 0 < cap p)
    (e : Exec (g.flow h) (ports g lane h) (fun i => listen (g.waitAt h i))
      (fun i => word (g.sendAt h i)) start (fun _ => []) es ys t u)
    (a : Prefix n t)
    (stop : ¬ Enabled (g.flow h) (ports g lane h) (fun i => listen (g.waitAt h i)) n cap t u) :
    es.length = 2*n ∧ decode g h read ys = (List.range n).map (fun i => some (g.result h i)) := by
  obtain ⟨work,rows,_⟩ := maximal (((lower _ _ _ _ _).mp v).1 h) pos e a stop
  refine ⟨work,?_⟩
  rw [rows]
  apply List.ext_getElem
  · simp [decode]
  intro i l r
  simp [decode,v.2]

open FurlBound

def Realized {a k d : Nat} (r : Nat) (c : Code a (Fin (k+1)) (Fin d)) :=
  (∀ h t i, Same h t (i+1) → c.out h i = c.out t i) ∧
  (∀ h t i, Same h t i → c.wait h i = c.wait t i ∧ c.read h i = c.read t i) ∧
  (∀ h, Correct (FurlPhase.flow (turns r h)) (fun i => (c.out h i).1)
    (c.wait h) (fun i => (c.out h i).2)) ∧
  ∀ h i, c.read h i (c.out h i) = (h i).val

theorem exact {a r k d : Nat} (pos : 0 < r) (more : r < a) :
    (∃ c : Code a (Fin (k+1)) (Fin d), Realized r c) ↔ r ≤ d ∧ a ≤ k*d := by
  rw [← FurlPack.frontier pos more]
  apply exists_congr
  intro c
  simp only [Realized,character]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun v => ⟨v.localOut,v.localIn,v.safe,v.lossless⟩⟩

end Koto.FurlCompiler
