import Order

/-! A change of order can require information even though both plans
admit small observers. An unknown cut differs from one known cut. -/
namespace Koto.Participation.Switch

variable {A S T X : Type}

def Correct (m : Observer S (Event A)) (q : S ⊕ Bool) (p : List (Slot A)) :=
  ∀ {w d}, Play p w d → m.run q w = .inr d

private def next (m : Observer S X) : S ⊕ Bool → X → S ⊕ Bool
  | .inl q, x => m.step q x
  | .inr b, _ => .inr b

private theorem read (m : Observer S X) (f : Event A → X) (q : S ⊕ Bool)
    (v : Event A) (w : List (Event A)) :
    (m.on f).run q (v::w) = (m.on f).run (next m q (f v)) w := by
  cases q <;> simp [Observer.run,next,Observer.on]

namespace Collision

/- The last optional yes takes e to d. From e, omission followed
by either final vote rejects. From d, the last vote decides. These
force three distinct letters and leave just four table cells free. -/
inductive Row | e | d | f | lose | win deriving DecidableEq
inductive Column | x | z | n deriving DecidableEq

open Row Column

def rows := [e,d,f,lose,win]
def cols := [x,z,n]

def table (dx fx fz fn : Row) : Row → Column → Row
  | e, x => d
  | e, _ => lose
  | d, x => dx
  | d, z => win
  | d, n => lose
  | f, x => fx
  | f, z => fz
  | f, n => fn
  | lose, _ => lose
  | win, _ => win

def fits (δ : Row → Column → Row) (q : Row) (answer : Row) :=
  δ q z == lose && δ q n == lose && δ (δ q x) z == answer && δ (δ q x) n == lose

/-- Necessary suffix tests. The short word reads u v x z on success.
The long word inserts s t at the start. When s is omitted both t
and its negative j must lose, whatever the two middle votes. -/
def valid (δ : Row → Column → Row) :=
  [e,d,f].any fun a => cols.any fun u => cols.any fun v =>
    let read := fun r => δ (δ r u) v
    read a == e && cols.any fun t =>
      fits δ (read (δ a t)) lose && (cols.any fun s => fits δ (read (δ (δ a s) t)) win) &&
        cols.any fun j => j != t && fits δ (read (δ a j)) lose && cols.any fun k =>
          fits δ (δ (δ a k) v) lose && cols.any fun l =>
          fits δ (δ (δ a k) l) lose && fits δ (δ (δ a u) l) lose &&
          [t,j].all fun r => [u,k].all fun i =>
            [v,l].all fun w => fits δ (δ (δ (δ a r) i) w) lose

set_option maxHeartbeats 1500000 in
private theorem check : (rows.any fun dx => rows.any fun fx => rows.any fun fz =>
    rows.any fun fn => valid (table dx fx fz fn)) = false := by decide +kernel

private abbrev Q := Fin 3 ⊕ Bool

private def name (E D F : Fin 3) : Row → Q
  | e => .inl E
  | d => .inl D
  | f => .inl F
  | lose => .inr false
  | win => .inr true

private def letterAt (X Z N : Fin 3) : Column → Fin 3
  | x => X
  | z => Z
  | n => N

private def finish (δ : Q → Fin 3 → Q) (X Z N : Fin 3) (q : Q) (answer : Bool) :=
  δ q Z = .inr false ∧ δ q N = .inr false ∧
    δ (δ q X) Z = .inr answer ∧ δ (δ q X) N = .inr false

private theorem conflict (m : Observer (Fin 3) (Fin 3)) (a : Q) (X Z N : Fin 3)
    (s : Fin 3) (t u v : Bool → Fin 3) (diff : t false ≠ t true)
    (short : ∀ b c, finish (next m) X Z N (next m (next m a (u b)) (v c)) (b && c))
    (long : finish (next m) X Z N
      (next m (next m (next m (next m a s) (t true)) (u true)) (v true)) true)
    (skip : ∀ i b c, finish (next m) X Z N
      (next m (next m (next m a (t i)) (u b)) (v c)) false) : False := by
  have h := short true true
  generalize eqE : next m (next m a (u true)) (v true) = state at h
  obtain ⟨ez,en,dz,dn⟩ := h
  generalize eqD : next m state X = last at dz dn
  rcases last with D|b
  case inr => simp [next] at dz dn; exact Bool.false_ne_true (dn.symm.trans dz)
  rcases state with E|b
  case inr => contradiction
  have ne : E ≠ D := by rintro rfl; simp [ez] at dz
  have xz : X ≠ Z := by rintro rfl; simp [eqD] at ez
  have xn : X ≠ N := by rintro rfl; simp [eqD] at en
  have zn : Z ≠ N := by rintro rfl; simp [dn] at dz
  obtain ⟨F,ef,df⟩ := (show ∀ i j : Fin 3, ∃ k : Fin 3, i ≠ k ∧ j ≠ k by decide) E D
  let row := name E D F
  let col := letterAt X Z N
  have allRows (q : Q) : ∃ r, row r = q := by
    rcases q with i|(_|_)
    · rcases (show i = E ∨ i = D ∨ i = F by omega) with rfl|rfl|rfl
      · exact ⟨e,rfl⟩
      · exact ⟨d,rfl⟩
      · exact ⟨f,rfl⟩
    · exact ⟨lose,rfl⟩
    · exact ⟨win,rfl⟩
  have unique {r r' : Row} : row r = row r' ↔ r = r' := by
    cases r <;> cases r' <;> simp [row,name,ne,ef,df,Ne.symm ne,Ne.symm ef,Ne.symm df]
  have allCols (c : Fin 3) : ∃ r, col r = c := by
    rcases (show c = X ∨ c = Z ∨ c = N by omega) with rfl|rfl|rfl
    · exact ⟨x,rfl⟩
    · exact ⟨z,rfl⟩
    · exact ⟨n,rfl⟩
  obtain ⟨dx,hd⟩ := allRows (m.step D X)
  obtain ⟨fx,hx⟩ := allRows (m.step F X)
  obtain ⟨fz,hz⟩ := allRows (m.step F Z)
  obtain ⟨fn',hn⟩ := allRows (m.step F N)
  let δ := table dx fx fz fn'
  have cell (r c) : row (δ r c) = next m (row r) (col c) := by
    cases r <;> cases c <;> first
      | rfl | exact hd | exact hx | exact hz | exact hn
      | exact eqD.symm | exact ez.symm | exact en.symm | exact dz.symm | exact dn.symm
  have ok (r w b) (same : row w = .inr b) (h : finish (next m) X Z N (row r) b) :
      fits δ r w = true := by
    unfold fits
    simp only [Bool.and_eq_true,beq_iff_eq,← unique,cell]
    rw [same]
    exact ⟨⟨⟨h.1,h.2.1⟩,h.2.2.1⟩,h.2.2.2⟩
  obtain ⟨start,rfl⟩ := allRows a
  obtain ⟨S',hs⟩ := allCols s
  obtain ⟨T',ht⟩ := allCols (t true)
  obtain ⟨J,hj⟩ := allCols (t false)
  obtain ⟨U,hu⟩ := allCols (u true)
  obtain ⟨K,hk⟩ := allCols (u false)
  obtain ⟨V,hv⟩ := allCols (v true)
  obtain ⟨L,hl⟩ := allCols (v false)
  have rmem : ∀ i, i ∈ rows := by intro i; cases i <;> decide
  have cmem : ∀ i, i ∈ cols := by intro i; cases i <;> decide
  have possible : valid δ = true := by
    have live : start ∈ [e,d,f] := by
      cases start <;> first | decide | contradiction
    simp only [valid,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    refine ⟨start,live,U,cmem _,V,cmem _,?_,T',cmem _,⟨?_,S',cmem _,?_⟩,
      J,cmem _,⟨?_,?_⟩,K,cmem _,?_,L,cmem _,⟨?_,?_⟩,?_⟩
    · rw [← unique,cell,cell,hv,hu]
      exact eqE
    · apply ok _ _ false rfl
      simp only [cell,ht,hu,hv]
      exact skip _ _ _
    · apply ok _ _ true rfl
      simp only [cell,hs,ht,hu,hv]
      exact long
    · exact fun eq => diff (hj.symm.trans ((congrArg col eq).trans ht))
    · apply ok _ _ false rfl
      simp only [cell,hj,hu,hv]
      exact skip _ _ _
    · apply ok _ _ false rfl
      simp only [cell,hk,hv]
      exact short false true
    · apply ok _ _ false rfl
      simp only [cell,hk,hl]
      exact short false false
    · apply ok _ _ false rfl
      simp only [cell,hu,hl]
      exact short true false
    · simp only [List.all_eq_true,List.mem_cons,List.not_mem_nil,or_false]
      rintro _ (rfl|rfl) _ (rfl|rfl) _ (rfl|rfl) <;> apply ok _ _ false rfl <;>
        simp only [cell,ht,hj,hu,hk,hv,hl] <;> exact skip _ _ _
  apply Bool.false_ne_true
  rw [← check]
  simp only [List.any_eq_true]
  exact ⟨dx,rmem _,fx,rmem _,fz,rmem _,fn',rmem _,possible⟩


private def Responds (m : Observer S (Event A)) (q : S ⊕ Bool)
    (p : List (Slot A)) (live : Bool) :=
  ∀ {w d}, Play p w d → m.run q w = .inr (live && d)

private theorem vote {m : Observer S X} {f : Event A → X} {p q live s}
    (h : Responds (m.on f) q (s::p) live) (b : Bool) :
    Responds (m.on f) (next m q (f (s,b))) p (live && b) := by
  intro w d play
  rw [← read,Bool.and_assoc]
  exact h (.vote s b play)

private theorem finalTwo {m : Observer (Fin 3) (Fin 3)} {f : Event A → Fin 3}
    {a : A} {r q live}
    (h : Responds (m.on f) q [(a,.optional),r] live) :
    finish (next m) (f ((a,.optional),true)) (f (r,true)) (f (r,false)) q live := by
  have missing (b : Bool) := h (.omit a (.vote r b .nil))
  have present (b : Bool) := h (.vote _ true (.vote r b .nil))
  simp only [read,Observer.run,Bool.and_true,Bool.true_and,Bool.and_false] at missing present
  exact ⟨missing true,missing false,by simpa using present true,by simpa using present false⟩

/-- No single entry state supports both the entire new order and the
suffix after its first two slots. The argument allows any static map
from a slot and its vote to a letter, even for negative votes. -/
theorem no_common_entry (m : Observer (Fin 3) (Fin 3)) (f : Event A → Fin 3)
    (q : Fin 3 ⊕ Bool) (s a : A) (t u v r : Slot A)
    (full : Correct (m.on f) q [(s,.optional),t,u,v,(a,.optional),r])
    (tail : Correct (m.on f) q [u,v,(a,.optional),r]) : False := by
  have before : Responds (m.on f) q [(s,.optional),t,u,v,(a,.optional),r] true :=
    fun h => full h
  have after : Responds (m.on f) q [u,v,(a,.optional),r] true := fun h => tail h
  have absent : Responds (m.on f) q [t,u,v,(a,.optional),r] false :=
    fun h => full (.omit s h)
  apply conflict m q (f ((a,.optional),true)) (f (r,true)) (f (r,false))
    (f ((s,.optional),true)) (fun i => f (t,i)) (fun i => f (u,i)) (fun i => f (v,i))
  · have win := (finalTwo (vote (vote (vote (vote before true) true) true) true)).2.2.1
    have loss := (finalTwo (vote (vote (vote (vote before true) false) true) true)).2.2.1
    intro eq
    change f (t,false) = f (t,true) at eq
    rw [eq] at loss
    exact Bool.false_ne_true (Sum.inr.inj (loss.symm.trans win))
  · exact fun b c => finalTwo (vote (vote after b) c)
  · exact finalTwo (vote (vote (vote (vote before true) true) true) true)
  · exact fun i b c => finalTwo (vote (vote (vote absent i) b) c)

#koto_audit no_common_entry

end Collision

/-- A transfer discards the past. The new observer sees just the
remaining votes. Omitting a scheduled slot still counts as failure. -/
def Transfer (old : Observer S (Event A)) (new : Observer T (Event A))
    (move : S ⊕ Bool → T ⊕ Bool) (past future : List (Slot A)) :=
  ∀ {p b w d}, Play past p b → Play future w d →
    new.run (move (old.decideOn p)) w = .inr (b && d)

private def yes (p : List (Slot A)) := p.map (·,true)

private theorem positive (p : List (Slot A)) : Play p (yes p) true := by
  induction p with
  | nil => exact .nil
  | cons s _ ih => exact .vote s true ih

private theorem winning {p : List (Slot A)} {w b} (h : Play p w b) (ok : b = true) :
    w = yes p := by
  induction h with
  | nil => rfl
  | vote s v _ ih =>
    obtain ⟨rfl,all⟩ := Bool.and_eq_true_iff.mp ok
    simp only [yes,List.map_cons,ih all]
  | «omit» => contradiction

theorem join {p q : List (Slot A)} {x y a b} (h : Play p x a) (k : Play q y b) :
    Play (p ++ q) (x ++ y) (a && b) := by
  induction h with
  | nil => exact k
  | vote s v _ ih =>
    rw [Bool.and_assoc]
    exact .vote s v ih
  | «omit» i _ ih => exact .omit i ih

/-- Compare with the unique winning path at the known cut. Both
constants can be computed before play. Published decisions persist. -/
def rebase [DecidableEq S] (old : Observer S (Event A)) (new : Observer T (Event A))
    (past : List (Slot A)) : S ⊕ Bool → T ⊕ Bool
  | .inr b => .inr b
  | .inl q => if old.decideOn (yes past) = .inl q then new.decideOn (yes past) else .inr false

/-- With a known cut there is no need to keep the history. The old
and new suffixes may have entirely different orders and encodings. -/
theorem known_cut [DecidableEq S] {old : Observer S (Event A)} {new : Observer T (Event A)}
    {past u v : List (Slot A)} (before : Exact old (past ++ u)) (after : Exact new (past ++ v))
    (same : u.Perm v) : Transfer old new (rebase old new past) past v := by
  intro p b w d played suffix
  have test : old.run (old.decideOn p) (yes u) = .inr b := by
    simpa only [Observer.decideOn,Observer.append,Bool.and_true] using before (join played (positive u))
  have full : old.run (old.decideOn (yes past)) (yes u) = .inr true := by
    simpa only [Observer.decideOn,Observer.append,Bool.and_true] using before (join (positive past) (positive u))
  cases eq : old.decideOn p with
  | inl q =>
    rw [eq] at test
    rw [rebase]
    split
    · rename_i matchPath
      rw [matchPath,test] at full
      have ok := Sum.inr.inj full
      rw [winning played ok] at played
      simpa only [Observer.decideOn,Observer.append] using after (join played suffix)
    · rename_i mismatch
      cases b
      · simp
      · rw [winning played rfl] at eq
        contradiction
  | inr a =>
    rw [eq,Observer.done] at test
    have agree := Sum.inr.inj test
    subst a
    rw [rebase,Observer.done]
    cases b
    · rfl
    cases u with
    | nil =>
      have empty := List.Perm.nil_eq same
      subst v
      cases suffix
      rfl
    | cons s t =>
      have impossible := before (join played (.vote s false (positive t)))
      unfold Observer.decideOn at eq impossible
      rw [Observer.append,eq,Observer.done] at impossible
      simp at impossible

#koto_audit known_cut

private theorem flip {m : Order.Machine} (rigid : ∃ a, Order.Rigid m a)
    (q : Bool) (c : Fin 3) (pending : ∃ r, m.step q c = .inl r) :
    m.step q c = .inl (!q) := by
  obtain ⟨a,y,n,z,yn,yz,nz,ay,by',an,bn,az,bz⟩ := rigid
  obtain ⟨r,hr⟩ := pending
  rcases (show q = a ∨ q = !a by cases q <;> cases a <;> decide) with rfl|rfl
  all_goals
    rcases (show c = y ∨ c = n ∨ c = z by omega) with rfl|rfl|rfl <;> simp_all

/-- Every optimal old machine forgets the first two positive votes. -/
theorem returns {m : Order.Machine} {f : Event A → Fin 3}
    {s t u : Slot A} {rest} (ok : Exact (m.on f) (s::t::u::rest))
    (two : 2 ≤ guests (s::t::u::rest)) :
    (m.on f).decideOn [(s,true),(t,true)] = .inl m.start := by
  have h := Order.rigidity f ok two
  have live (b : Bool) := ok (.vote s true (.vote t true (.vote u b (positive rest))))
  have yes' := live true
  have no := live false
  simp only [Observer.decideOn,read,Bool.and_true,Bool.true_and] at yes' no ⊢
  simp only [Observer.on,next] at yes' no ⊢
  cases first : m.step m.start (f (s,true)) with
  | inr b =>
    simp [first] at yes' no
    exact False.elim (Bool.false_ne_true (no.symm.trans yes'))
  | inl q =>
    have a := flip h _ _ ⟨q,first⟩
    cases second : m.step q (f (t,true)) with
    | inr b =>
      simp [first,second] at yes' no
      exact False.elim (Bool.false_ne_true (no.symm.trans yes'))
    | inl r =>
      have b := flip h _ _ ⟨r,second⟩
      have eq := Sum.inl.inj (first.symm.trans a)
      simpa [eq,Observer.run] using b

#koto_audit returns

/-- Moving the second optional vote past the next two votes.
An undisclosed choice between two switch points is impossible even
with a redesigned three-state target and a new ternary encoder. -/
theorem hidden {old : Order.Machine} {f : Event A → Fin 3}
    {s a : A} {t u v r : Slot A}
    (ok : Exact (old.on f) [(s,.optional),t,(a,.optional),u,v,r])
    (new : Observer (Fin 3) (Fin 3)) (g : Event A → Fin 3)
    (move : Bool ⊕ Bool → Fin 3 ⊕ Bool)
    (atStart : Transfer (old.on f) (new.on g) move [] [(s,.optional),t,u,v,(a,.optional),r])
    (afterTwo : Transfer (old.on f) (new.on g) move [(s,.optional),t] [u,v,(a,.optional),r]) :
    False := by
  have two : 2 ≤ guests [(s,.optional),t,(a,.optional),u,v,r] := by
    rcases t with ⟨i,k⟩
    cases k <;> simp [guests]
  apply Collision.no_common_entry new g (move (.inl old.start)) s a t u v r
  · exact fun h => atStart .nil h
  · intro w d h
    have resp := afterTwo (.vote _ true (.vote _ true .nil)) h
    rw [returns ok two] at resp
    exact resp

#koto_audit hidden

/- A compiler for a finite list of switch points sharing one signal.
A cell intersects all their continuation obligations. Pairwise tests
alone would allow the entry state to depend on the hidden cut. -/
namespace Compile

def test (m : Observer S (Event A)) (post : S ⊕ Bool → Bool → Bool) :
    List (Slot A) → S ⊕ Bool → Bool → Bool
  | [], q, b => post q b
  | s::p, q, b =>
    test m post p (next m q (s,true)) b &&
    test m post p (next m q (s,false)) false &&
    match s.2 with
    | .optional => test m post p q false
    | .required .. => true

theorem tested (m : Observer S (Event A)) (post : S ⊕ Bool → Bool → Bool)
    (p : List (Slot A)) (q : S ⊕ Bool) (b : Bool) :
    test m post p q b = true ↔
      ∀ {w d}, Play p w d → post (m.run q w) (b && d) = true := by
  have step (r : S ⊕ Bool) (x : Event A) (w) :
      m.run r (x::w) = m.run (next m r x) w := by
    cases r <;> simp [Observer.run,next]
  induction p generalizing q b with
  | nil =>
    constructor
    · rintro h w d play
      cases play
      simpa [test,Observer.run] using h
    · intro h
      simpa [test,Observer.run] using h .nil
  | cons s p ih =>
    simp only [test,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨⟨yes,no⟩,skip⟩ w d play
      cases play with
      | vote s v h =>
        rw [step]
        cases v
        · simpa using no h
        · exact yes h
      | «omit» a h =>
        change test m post p q false = true at skip
        simpa using (ih q false).mp skip h
    · intro h
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro w d play
        simpa [step] using h (.vote s true play)
      · intro w d play
        simpa [step] using h (.vote s false play)
      · rcases s with ⟨a,k⟩
        cases k
        · apply (ih _ _).mpr
          intro w d play
          simpa using h (.omit a play)
        · rfl

abbrev Boundary (A : Type) := List (Slot A) × List (Slot A)

variable [DecidableEq S] [DecidableEq T]
  (old : Observer S (Event A)) (new : Observer T (Event A))
  (cuts : List (Boundary A))

def accepts (q : S ⊕ Bool) (entry : T ⊕ Bool) : Bool :=
  (match q with | .inr b => entry == .inr b | .inl _ => true) &&
  cuts.all fun (p,v) =>
    test old (fun r b => r != q ||
      test new (fun t d => t == .inr d) v entry b) p (.inl old.start) true

def choose (candidates : List (T ⊕ Bool)) (q : S ⊕ Bool) :=
  candidates.find? (accepts old new cuts q)

def Sound (move : S ⊕ Bool → T ⊕ Bool) :=
  (∀ b, move (.inr b) = .inr b) ∧
    ∀ c ∈ cuts, Transfer old new move c.1 c.2

theorem cells (move : S ⊕ Bool → T ⊕ Bool) :
    (∀ q, accepts old new cuts q (move q) = true) ↔ Sound old new cuts move := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,tested,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq,Bool.true_and]
  constructor
  · intro h
    refine ⟨fun b => beq_iff_eq.mp (h (.inr b)).1,fun c mem => ?_⟩
    intro p b w d played suffix
    exact ((h (old.decideOn p)).2 c mem played).resolve_left (fun ne => ne rfl) suffix
  · rintro ⟨fixed,all⟩ q
    constructor
    · cases q with
      | inl => rfl
      | inr b => exact beq_iff_eq.mpr (fixed b)
    · intro c mem p b played
      by_cases eq : old.decideOn p = q
      · subst q
        exact .inr (fun suffix => all c mem played suffix)
      · exact .inl eq

variable (states : List (S ⊕ Bool)) (candidates : List (T ⊕ Bool))

/-- Every populated cell is sound. With all entries available, one
empty cell rules out every implementation that sees only the old
state and this signal. The fallback is unreachable on success. -/
theorem compile_iff (allStates : ∀ q, q ∈ states) (allTargets : ∀ r, r ∈ candidates) :
    (states.all fun q => (choose old new cuts candidates q).isSome) = true ↔
      ∃ move, Sound old new cuts move := by
  rw [List.all_eq_true]
  constructor
  · intro total
    refine ⟨fun q => (choose old new cuts candidates q).getD (.inr false),
      (cells old new cuts _).mp ?_⟩
    intro q
    have live := total q (allStates q)
    cases h : choose old new cuts candidates q with
    | none => simp [h] at live
    | some r => exact List.find?_some h
  · rintro ⟨move,ok⟩ q _
    exact List.find?_isSome.mpr
      ⟨move q,allTargets _,(cells old new cuts _).mpr ok q⟩

#koto_audit cells
#koto_audit compile_iff

end Compile

end Koto.Participation.Switch
