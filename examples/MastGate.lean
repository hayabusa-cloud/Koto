import MastExec

/-! A return can be removed precisely when the whole fiber has no
remaining dependence on the environment. Neither endpoint waits for
evidence of silence. Both compute the branch from the report. -/
namespace Koto.MastGate
open MastCut
variable {X E Y O U D : Type} (f : Task X E Y O) (u : X → U)

def Settled (a : U) :=
  ∀ x, u x = a → ∀ e t, f.here x e = f.here x t

def CanSkip (a : U) :=
  ∃ g : X → Y, ∀ x, u x = a → ∀ e, g x = f.here x e

theorem knowledge (e₀ : E) (a) : CanSkip f u a ↔ Settled f u a := by
  constructor
  · rintro ⟨g,h⟩ x m e t
    rw [← h x m e,← h x m t]
  intro h
  exact ⟨fun x => f.here x e₀,fun x m _ => h x m _ _⟩

theorem one (a) :
    Settled f u a ↔ ∀ e t, residual f u a e = residual f u a t := by
  constructor
  · exact fun h e t => funext fun x => h _ x.property e t
  exact fun h x eq e t => congrFun (h e t) ⟨x,eq⟩

/-- A protocol may switch off the return for a public set of reports.
One continuation is used on both paths. -/
def Implements (gate : U → Bool) (d : U → E → D) :=
  ∃ k : X → Option D → Y, ∀ x e,
    k x (if gate (u x) then some (d (u x) e) else none) = f.here x e

theorem exact (e₀ : E) (gate : U → Bool) (d : U → E → D) (x₀ : X) :
    Implements f u gate d ↔ In f u d ∧ ∀ a, gate a = false → Settled f u a := by
  constructor
  · rintro ⟨k,works⟩
    constructor
    · intro x e t eq
      rw [← works,← works,eq]
    intro a off x m e t
    rw [← works,← works,m,off]
    rfl
  rintro ⟨ok,skip⟩
  obtain ⟨decode,h⟩ := factor (fun v : X × E => (v.1,d (u v.1) v.2))
    (fun v => f.here v.1 v.2) (x₀,e₀) (by
      rintro ⟨x,e⟩ ⟨y,t⟩ eq
      obtain ⟨rfl,same⟩ := Prod.mk.inj eq
      exact ok x e t same)
  refine ⟨fun x v => decode (x,v.getD (d (u x) e₀)),?_⟩
  intro x e
  cases m : gate (u x) with
  | true => exact h (x,e)
  | false => exact (h (x,e₀)).trans (skip _ m x rfl _ _)

/-- A finite implementation compares each row with one baseline.
No enumeration of functions on inputs is required. -/
def wait [DecidableEq Y] [DecidableEq U] (xs : List X) (es : List E) (e₀ : E) (a : U) :=
  xs.any fun x => decide (u x = a) && es.any fun e => decide (f.here x e ≠ f.here x e₀)

theorem decideWait [DecidableEq Y] [DecidableEq U] (xs : List X) (es : List E)
    (all : ∀ x, x ∈ xs) (env : ∀ e, e ∈ es) (e₀ : E) (a) :
    wait f u xs es e₀ a = false ↔ Settled f u a := by
  rw [← Bool.not_eq_true]
  simp only [wait,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h x m e t
    have aux (i) : f.here x i = f.here x e₀ :=
      Classical.byContradiction fun ne => h ⟨x,all _,m,i,env _,ne⟩
    exact (aux e).trans (aux t).symm
  rintro h ⟨x,_,m,e,_,ne⟩
  exact ne (h x m e e₀)

end Koto.MastGate
