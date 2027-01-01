import FacetMeaning

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {T I : Type} {n h : Nat} {ct : Cover T} {ci : Cover I}
  {a : Layout T n} {v : Bag T → V} {f : I → T → Bool}

/-- Powerset interface for a finite alphabet. A layout may assign
several numbers to the same set. -/
def concept (a : Layout T n) (k : Fin n) := meaning (a.unpack k)

theorem express (a : Layout T n) (x : Bag T) : ∃ k, concept a k = x := by
  classical
  refine ⟨a.pack (fun i => decide (x i)),?_⟩
  funext i
  simp [concept,a.restore,meaning]

theorem finiteBag (ct : Cover T) (x : Bag T) : Batch x := by
  classical
  have l (ts : List T) : Batch (fun i => i ∈ ts) := by
    induction ts with
    | nil => simp only [List.not_mem_nil]; exact .nil
    | cons t ts ih =>
      have e : (fun i => i ∈ t::ts) = add (fun i => i ∈ ts) (one t) := by
        funext i
        simp [add,one,or_comm]
      rw [e]
      exact .push ih _
  have w : (fun t => t ∈ ct.items.filter (fun i => decide (x i))) = x := by
    funext t
    simp [ct.full]
  exact w ▸ l _

def sameReport (ct : Cover T) (ci : Cover I) (f : I → T → Bool)
    (x y : T → Bool) : Bool :=
  ci.items.all fun i => collect ct f x i == collect ct f y i

theorem sameReportIff {x y : T → Bool} :
    sameReport ct ci f x y = true ↔
    status (groups f) (meaning x) = status (groups f) (meaning y) := by
  rw [sameReport,every,← collected (ct:=ct),← collected (ct:=ct)]
  simp only [beq_iff_eq]
  constructor
  · exact fun e => congrArg meaning (funext e)
  intro e i
  exact Bool.eq_iff_iff.mpr (iff_of_eq (congrFun e i))

abbrev Probe (T : Type) := (T → Bool) → (T → Bool) → Bool

def Exact (cmp : Probe T) (v : Bag T → V) :=
  ∀ x y, cmp x y = true ↔ v (meaning x) = v (meaning y)

variable [BEq T] [LawfulBEq T] {cmp : Probe T}

def push (x : T → Bool) (t : T) := fun i => x i || i == t

theorem pushOK {x : T → Bool} {t : T} : meaning (push x t) = add (meaning x) (one t) := by
  funext i
  simp only [meaning,push,add,one,Bool.or_eq_true,beq_iff_eq]

def admits (a : Layout T n) (ct : Cover T) (ci : Cover I) (f : I → T → Bool)
    (cmp : Probe T) : Bool :=
  (indices n).items.all fun k => ct.items.all fun t =>
    let x := a.unpack k
    let y := push x t
    if sameReport ct ci f x y then cmp x y else true

theorem admitsIff (exactly : Exact cmp v) :
    admits a ct ci f cmp = true ↔ Reads (status (groups f)) v := by
  rw [recover (fun _ _ => report)]
  simp only [admits,every,ite_eq_right_iff,sameReportIff,exactly _ _,pushOK]
  constructor
  · intro r x _ t
    obtain ⟨k,rfl⟩ := express a x
    exact r k t
  exact fun r k t => r _ (finiteBag ct _) t

end Koto.Facet
