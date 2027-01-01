import ShuttleRun

namespace Koto.Shuttle
open Braid
variable {S A V : Type} {M : World S A V} {s q x y t : S} {a b : A}
variable {L N K H : Language A} {u v w z : List A}

abbrev Gate (S A : Type) := S → A → Bool

def menu (M : World S A V) (alpha : Cover A) (g : Gate S A) : Menu S A := fun s =>
  (alpha.items.filter (g s)).map fun a => (a,M.next s a)

variable {alpha : Cover A} {g : Gate S A}

theorem arc :
    (a,t) ∈ menu M alpha g s ↔ g s a = true ∧ M.next s a = t := by
  simp [menu,alpha.full]
  exact ⟨fun ⟨_,h,e,f⟩ => e ▸ And.intro h f,fun ⟨h,f⟩ => ⟨a,h,rfl,f⟩⟩

theorem target (p : Path (menu M alpha g) s u t) : reach M s u = t := by
  induction p with
  | nil => rfl
  | cons e _ ih => rw [reach,(arc.mp e).2,ih]

theorem extendGate (p : words (menu M alpha g) s u) :
    g (reach M s u) a = true ↔ words (menu M alpha g) s (u ++ [a]) := by
  constructor
  · obtain ⟨t,h⟩ := p
    rw [target h]
    intro b
    exact ⟨_,h.append (.cons (arc.mpr ⟨b,rfl⟩) (.nil _))⟩
  rintro ⟨_,z⟩
  obtain ⟨q,d,r⟩ := Path.cut (u:=u) z
  rw [target d]
  cases r with
  | cons e _ => exact (arc.mp e).1

variable [DecidableEq S] [BEq V] [LawfulBEq V]
    {nodes : Cover S} {same : S → S → Bool}

def program (M : World S A V) (nodes : Cover S) (alpha : Cover A) (s : S)
    (g : Gate S A) : Script A :=
  ⟨S,s,inferInstance,nodes,menu M alpha g⟩

theorem issueGate (ex : Exact M same) (d : Script A) :
    words (menu M alpha (accepts M nodes same d)) y = dual M y (denotes d) := by
  letI := d.eqv
  exact generated ex

omit [BEq V] [LawfulBEq V] in
theorem decoder (ex : Exact M same) :
    Decoder M s (words (menu M alpha g) s) (merge M (menu M alpha g) nodes nodes same s s) := by
  rintro x y ⟨v,p,e⟩ u m rfl
  exact (e.reach u).symm.trans (merged ex m p (.refl _ _) e).symm

variable {D : Type}

/-- Every revision returns the same finite gate shape, irrespective of
the number of earlier changes. The public demand may have its own graph. -/
def synthesize (demand : D → Script A) (M : World S A V) (nodes : Cover S) (alpha : Cover A)
    (same : S → S → Bool) (ex : Exact M same) : Engine M (Gate S A) D where
  lang s g := words (menu M alpha g) s
  want d := denotes (demand d)
  keep g := g
  freeMove s g := accepts M nodes same (program M nodes alpha s g)
  renew s g _ d := accepts M nodes same (thenRun (program M nodes alpha s g) (demand d))
  install s g := merge M (menu M alpha g) nodes nodes same s s
  closed _ _ := wordClosed _ _
  empty _ _ := ⟨_,.nil _⟩
  future _ := wordClosed _ _
  wait _ := ⟨_,.nil _⟩
  extend _ _ _ p _ := extendGate p
  guard s g _ _ := acceptance (program M nodes alpha s g) ex
  precise s g y d := by rw [issueGate ex,denoteThen]; rfl
  correct _ _ := decoder ex

def derive (demand : D → Script A) (M : World S A V) (nodes : Cover S) (alpha : Cover A) :=
  synthesize demand M nodes alpha (equivalent M nodes alpha) (fun _ _ => equivalent_iff)

theorem derivedCut (ok : Local M (words (menu M alpha g) s) s v)
    (ck : Prefixes K) (demand : D → Script A) (d : D) :
    let y := reach M s v
    let h := (derive demand M nodes alpha).renew s g y d
    Across M s (words (menu M alpha g) s) (denotes (demand d)) v K ↔
      Below K (words (menu M alpha h) y) :=
  (derive demand M nodes alpha).maximal (g:=g) (d:=d) ok (.refl _ _) ck

end Koto.Shuttle
