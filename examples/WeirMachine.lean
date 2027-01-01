import WeirGraph

/-! Install a different cell mapping between any two effective
instructions. The actual registers, counters and inbox are retained. -/
namespace Koto.WeirMachine
open RippleClock RippleClock.Event RippleCut RipplePorts WeirWindow WeirRepair

variable {A V W R : Type} [DecidableEq A] (p : Program A V W R)

abbrev Bank := (i : A) → {a : Code // ∀ n, Separate (p.guaranteed i) n a}

def install (b : Bank p) := {p with binding := b}

theorem unchanged (b : Bank p) (r : Nat) : value (install p b) r = value p r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [value,value,ih];rfl

theorem sent (b : Bank p) (r : Nat) (i : A) :
    frame (install p b) r i = frame p r i := by
  rw [frame,frame,unchanged];rfl

theorem same (b : Bank p) (e : Event A) : reply (install p b) e = reply p e := by
  cases e with
  | post => rfl
  | take => simp only [reply,result,sent,unchanged];rfl

def keep (s : Seen (Event A)) (a b : Bank p) :=
  ∀ i r, pending p.src i s r → (a i).val r = (b i).val r

def history (x : State A V W) (e : Event A) := rank e < x.pc (site e)

variable {a b : Bank p} {x : State A V W} {s : Seen (Event A)}

theorem cells (rel : Related (install p a) x s) (i j w) :
    x.inbox i j = some w ↔
      ∃ r, pending p.src i s r ∧ (a i).val r = j ∧ frame p r (p.src r i) = w := by
  rw [rel.memory]
  simp only [sent]
  rfl

theorem change (rel : Related (install p a) x s) (ok : keep p s a b) :
    Related (install p b) x s := by
  refine ⟨rel.closed,rel.cursor,?_,?_⟩
  · intro i j w
    rw [cells _ rel]
    simp only [sent]
    constructor
    · rintro ⟨r,live,here,data⟩
      exact ⟨r,live,(ok i r live).symm.trans here,data⟩
    rintro ⟨r,live,here,data⟩
    exact ⟨r,live,(ok i r live).trans here,data⟩
  intro i
  rw [rel.state,unchanged,unchanged]

/-- An observer allowed to distinguish outstanding words forces
exactly the equalities used by the implementation. -/
theorem required (rel : Related (install p a) x s) (after : Related (install p b) x s)
    (test : ∀ i r t, pending p.src i s r → pending p.src i s t →
      frame p t (p.src t i) = frame p r (p.src r i) → t = r) :
    keep p s a b := by
  intro i r live
  have h := (cells p rel i ((a i).val r) (frame p r (p.src r i))).mpr ⟨r,live,rfl,rfl⟩
  obtain ⟨t,u,v,w⟩ := (cells p after _ _ _).mp h
  obtain rfl := test i r t live u w
  exact v.symm

/-- The new binding is consulted only on [k,n). Extend with disjoint
names on the unused part of the total instruction stream. -/
def extendCode (a : Code) (k n q r : Nat) := if k ≤ r ∧ r < n then a r else q+r

theorem extendSafe (lo : Code) (k n q : Nat) (u : Code) (safe : Valid lo k n u)
    (inside : Inside u k n q) (m : Nat) : Separate lo m (extendCode u k n q) := by
  intro i j lt _ meet
  unfold extendCode
  split <;> split
  · next h g => exact safe _ _ h.1 lt g.2 meet
  · next h _ => have := inside i h;omega
  · next _ g => have := inside j g;omega
  omega

def single (old : Bank p) (d : A) (u : Code)
    (safe : ∀ n, Separate (p.guaranteed d) n u) : Bank p :=
  fun i => if e : i = d then ⟨u,e.symm ▸ safe⟩ else old i

theorem installOne (old : Bank p) (d : A) (k n q : Nat) (pins : List Pin)
    (locked : ∀ z ∈ pins, Locks (p.guaranteed d) k n q z)
    (possible : ∃ u, Works (p.guaranteed d) k n q pins u)
    (exposed : ∀ r, pending p.src d s r → (r,(old d).val r) ∈ pins) :
    ∃ newBank : Bank p, keep p s old newBank ∧
      (∀ i, i ≠ d → newBank i = old i) ∧
      (∀ r, Region k n r →
        (newBank d).val r = rebuild (p.guaranteed d) k n pins r) ∧
      Inside (newBank d).val k n q ∧ AllWindows (p.guaranteed d) k n (newBank d).val := by
  let lo := p.guaranteed d
  have valid (r) : lo r ≤ r := Nat.le_trans (p.sound d r) (bounded _ _ _ _)
  obtain ⟨⟨ok,small,fixed⟩,all⟩ := (WeirRepair.exact lo k n q valid pins locked).mp possible
  let u := rebuild lo k n pins
  let next := single p old d (extendCode u k n q) (extendSafe lo k n q u ok small)
  have atD (r) (m : Region k n r) : (next d).val r = u r := by
    simp [next,single,extendCode,show k ≤ r ∧ r < n from m]
  have other (i) (ne : i ≠ d) : next i = old i := by simp [next,single,ne]
  refine ⟨next,?_,other,atD,fun r m => (atD r m).symm ▸ small r m,?_⟩
  · intro i r live
    by_cases eq : i = d
    · subst i
      have m := exposed r live
      rw [atD r (locked _ m).1]
      exact (fixed _ m).symm
    rw [other i eq]
  intro i j low high
  obtain ⟨xs,sz,cover⟩ := all i j low high
  refine ⟨xs,sz,?_⟩
  intro r h
  rw [atD r ⟨Nat.le_trans low h.1,Nat.lt_of_lt_of_le h.2 high⟩]
  exact cover _ h

end Koto.WeirMachine
