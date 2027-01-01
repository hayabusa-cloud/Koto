import PilotRun

/-! The public observer's successor sets have no spurious states. A
worst suffix can be spliced back to a single concrete input word. -/
namespace Koto.Pilot
open Mosaic
variable {S H : Type} {n k : Nat}

theorem peakHit {score : S → Nat} {xs : List S} (live : S → Prop)
    (e : ∃ x, x ∈ xs ∧ live x) (off : ∀ x, x ∈ xs → ¬live x → score x = 0) :
    ∃ x, x ∈ xs ∧ live x ∧ score x = peak score xs := by
  obtain ⟨x,m,l⟩ := e
  by_cases zero : peak score xs = 0
  · have z := peak_le.mp (Nat.le_of_eq zero) _ m
    exact ⟨x,m,l,by omega⟩
  apply Classical.byContradiction
  intro no
  have lt : peak score xs ≤ peak score xs - 1 := by
    apply peak_le.mpr
    intro y a
    have bound := peak_le.mp (Nat.le_refl (peak score xs)) y a
    by_cases b : live y
    · have ne : score y ≠ peak score xs := fun eq => no ⟨y,a,b,eq⟩
      omega
    rw [off y a b]
    exact Nat.zero_le _
  omega

variable {xs : List Nat} {home : Fin k} {b : Block Nat n} {fee : Price k} {t : Nat}

theorem realizes [NeZero n] (has : xs ≠ []) :
    ∃ q, q ∈ xs ∧ ∃ w : List (Fin n), w.length = b.length ∧
      cost fee t home (run fee b t home xs q w) = (solve fee b t home xs).cost := by
  induction b generalizing t home xs with
  | nil =>
    obtain ⟨q,m⟩ := List.exists_mem_of_ne_nil _ has
    exact ⟨q,m,[],rfl,rfl⟩
  | cons f b ih =>
    obtain ⟨pick,h⟩ := selection fee f b t home xs
    let tail := solve fee b (t+1)
    let alive := fun e : Fin k × Bool => after f xs pick e.1 e.2 ≠ []
    have e : ∃ x, x ∈ outcomes k ∧ alive x := by
      obtain ⟨q,m⟩ := List.exists_mem_of_ne_nil _ has
      exact ⟨_,outcome (pick q) (f q 0).1,
        List.ne_nil_of_mem (arrive (a:=0) (pick:=pick) (f:=f) m)⟩
    have off (x) (_ : x ∈ outcomes k) (no : ¬alive x) :
        quote fee t home f xs tail pick x = 0 := by
      have nil := Classical.byContradiction no
      simp [quote,nil]
    obtain ⟨⟨d,v⟩,_,yes,eq⟩ := peakHit alive e off
    have ok : after f xs pick d v ≠ [] := yes
    obtain ⟨r,m,w,len,expense⟩ := ih (t:=t+1) (home:=d) ok
    obtain ⟨q,u,rfl,a,p⟩ := arrival.mp m
    refine ⟨q,u,a::w,congrArg Nat.succ len,?_⟩
    rw [headStep h u,p,show solve fee (f::b) t home xs = _ from h]
    change fee t home (mark home (pick q) v (pool xs pick (pick q)).length) +
        cost fee (t+1) (pick q) (run fee b (t+1) (pick q) (after f xs pick (pick q) v) r w)
        = peak _ _
    rw [expense,← eq]
    simp [quote,ok,tail]

def target (fee : Price k) (a : Block S n) [BEq S] (s : S) (home : Fin k) :=
  solve fee (installed a [s]) 0 home [0]

def launch (fee : Price k) (a : Block S n) [BEq S] (s : S) (home : Fin k)
    (w : List (Fin n)) :=
  run fee (installed a [s]) 0 home [0] 0 w

theorem compiledRun [BEq S] [LawfulBEq S] (a : Block S n) (s : S) (w : List (Fin n)) :
    let log := launch fee a s home w
    results log = play a s w ∧ log.length = min a.length w.length ∧
      cost fee 0 home log ≤ (target fee a s home).cost := by
  have e := executes (fee:=fee) (b:=installed a [s]) (t:=0) (home:=home)
    (List.mem_singleton_self 0) w
  have q := compiled a [s] s List.mem_cons_self w
  rw [root] at q
  rw [q,sizeLaw] at e
  exact e

theorem sharp [BEq S] [NeZero n] (a : Block S n) (s : S) :
    ∃ w : List (Fin n), w.length = a.length ∧
      cost fee 0 home (launch fee a s home w) = (target fee a s home).cost := by
  obtain ⟨q,m,w,l,e⟩ := realizes (b:=installed a [s]) (home:=home) (t:=0)
    (fee:=fee) (xs:=[0]) (by simp)
  rw [List.mem_singleton.mp m] at e
  exact ⟨w,l.trans (sizeLaw a [s]),e⟩

end Koto.Pilot
