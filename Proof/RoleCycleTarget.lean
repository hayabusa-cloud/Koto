import Proof.RoleCycleImage
import Proof.UtilityBinding

/-! The host runs the stem once and each lap on the previous block's
    result. Each block gets its own binding table in order of first use. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Cycle
open Koto.UtilityTarget

inductive Block | stem | period

def block (c : Cycle α) : Block → List α
  | .stem => c.stem
  | .period => c.period

def execute (c : Cycle String) (host : String → α → α) (x : α) : Nat → α
  | 0 => run host (c.block .stem) x
  | i+1 => run host (c.block .period) (execute c host x i)

theorem execute_exact (c : Cycle String) (host : String → α → α) (x : α) (i : Nat) :
    c.execute host x i = run host (c.word i) x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [word,run_append,execute,ih]; rfl

/-- Even for a program with no final result, a host can distinguish a
    missed or repeated call at any checkpoint. The cost here is the number
    of external applications. The direct blocks attain this lower bound. -/
theorem exact_calls (c : Cycle String) (i : Nat) (w : List String)
    (same : ∀ f : String → List String → List String, run f w [] = c.execute f [] i) :
    w = c.word i ∧ w.length =
      (instructions c.stem).length + i * (instructions c.period).length := by
  have eq := (word_iff w (c.word i)).mp (fun f => (same f).trans (execute_exact ..))
  refine ⟨eq,?_⟩
  rw [eq,call_count,call_count]
  clear same eq w
  induction i with
  | zero => simp [word]
  | succ i ih => rw [word,List.length_append,ih,Nat.succ_mul,Nat.add_assoc]

theorem Certified.blocks {names : List String} {c : Cycle (Fin names.length)} (h : Certified s c)
    (i : Nat) (host : String → α → α) (x : α) :
    (bind names c).execute host x i = run host (named names (c.word i)) x ∧
      (requests s.raw (fun j : Fin names.length => names[j.val])).cut
        (named names (c.word i)) .pending := by
  constructor
  · rw [execute_exact,bind,map_word]; rfl
  · obtain ⟨_,p⟩ := h.recurrence.rounds i
    exact ⟨_,_,_,p,rfl,by simp⟩

def renderBlock (original : ByteArray) (names : List String) (s : Source) (c : Cycle (Fin names.length))
    (_ : Certified s c) (part : Block) (args : List String) : IO UInt32 := do
  let [input,output] := args | throw <| IO.userError "supply the source and output paths"
  checkSource input original names s
  save output ((bind names c).block part)

end Koto.RecursiveFunctions.Usage.Roles.Cycle
