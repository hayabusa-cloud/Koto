import SoundingExecute

namespace Koto.Sounding
open Braid Facet

variable {A E C X Q S V T L J F : Type} {u t m cap n : Nat} {H : Fin u → Type}

/-- The receiver's observation and the local report inputs are fixed
before compilation. The debt is a hidden coordinate, never an address. -/
def attachDebt (cut : A → Option (Entry C S X)) (debt : A → Bool) (a : A) :=
  (cut a).map fun r => Entry.mk r.context r.localView (debt a,r.active)

def promise (world : World V L J) (old : Network S F) (labels : Labels F L J)
    (row : S → V) (seen : S → T → Bool) (ts : Cover T) (vs : Cover V) (ls : Cover L)
    (action : A → L) (reply : A → J) (wait : A → T → Bool)
    [BEq S] [BEq V] [BEq J] (a : A) :=
  accepted ts seen old (pass world old labels row vs ls (action a) (reply a)) (wait a)

variable [BEq S] [LawfulBEq S] [BEq V] [LawfulBEq V] [BEq J] [LawfulBEq J]
  {world : World V L J} {old : Network S F} {labels : Labels F L J}
  {row : S → V} {seen : S → T → Bool} {v : V} {ts : Cover T} {vs : Cover V} {ls : Cover L}
  {action : A → L} {reply : A → J} {wait : A → T → Bool}

theorem promised (model : Model world v (graph old) labels row)
    (grows : Grows (graph old) (groups seen)) (a : A) :
    promise world old labels row seen ts vs ls action reply wait a = true ↔
      Contract world v (insert (graph old) (waitFor (groups seen) (meaning (wait a))))
        (attach labels (action a) (reply a)) :=
  compileWait model grows

variable [BEq A] [LawfulBEq A] [BEq C] [LawfulBEq C]
  {source : Network A E} {cs : Cover C} {bus : Bus H cap}
  {d : Device (Bool × X) Q (Fin m)} {p : Fin t → Fin cap}
  {take : A → Option (Entry C (Rows u t) X)}
  {next : X → Q → Fin m → X → Prop} {total : ∀ x q, ∃ r y, next x q r y}

/-- No authority to filter prefixes is delegated to the receiver.
Any source history ending at a cut must get the original decision,
even when the continuation changes the hidden operational state. -/
theorem derive (model : Model world v (graph old) labels row)
    (grows : Grows (graph old) (groups seen)) (h : Implements d (freeze next total))
    (ok : columns d n (enumerate source (attachDebt take
      (promise world old labels row seen ts vs ls action reply wait))) cs bus = some p)
    {a c s x} (l : Live (graph source) a) (e : take a = some ⟨c,s,x⟩) :
    let debt := promise world old labels row seen ts vs ls action reply wait
    let fetched := read (deploy source (attachDebt take debt) d n bus p c) (Reach.slot bus p s)
    let run := Direct (freeze next total) fetched.1 (debt a,x) 0
    fetched.2 = 1 ∧ (∃ w y b cost, run w y b cost) ∧
      ∀ w y b cost, run w y b cost → w.length ≤ n ∧ cost = w.length + 1 ∧
      (b = true ↔ Contract world v (insert (graph old)
        (waitFor (groups seen) (meaning (wait a)))) (attach labels (action a) (reply a))) := by
  let debt := promise world old labels row seen ts vs ls action reply wait
  have u : attachDebt take debt a = some ⟨c,s,(debt a,x)⟩ := by simp [attachDebt,e]
  obtain ⟨one,existsRun,correct⟩ := execute h ok l u
  refine ⟨one,existsRun,fun w y b k r => ?_⟩
  obtain ⟨owed,bounded,cost⟩ := correct w y b k r
  refine ⟨bounded,cost,?_⟩
  change b = debt a at owed
  rw [owed]
  exact promised model grows a

end Koto.Sounding
