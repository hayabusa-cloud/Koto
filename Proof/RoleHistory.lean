import Proof.RoleChange

/-! Moving to the address selected by the actual prefix. At a given old
    address a tag names one possible new address. Paths are proof inputs
    only. A host stores the tag and looks up two successor tags. -/
namespace Koto.Role.History
open Branch (Code)

structure Cell where
  dst : Nat
  no : Nat
  yes : Nat
  path : Bits

abbrev Table := List (List Cell)
abbrev State := Nat × Nat

def read (t : Table) (s : State) : Option Cell := do
  let row ← t[s.1]?
  row[s.2]?

def resume (t : Table) (s : State) := (read t s).map Cell.dst

def update (c : Cell) (tag : Nat) (q : Poll) : Nat :=
  if q.commit then (if q.bit then c.yes else c.no) else tag

def step (a : Code) (t : Table) (q : Poll) (s : State) : Option (Nat × State) := do
  let c ← read t s
  let (op,i) ← target a q s.1
  return (op, i, update c s.2 q)

private def agrees (a b : Code) (t : Table) (s : State) (c : Cell) (q : Poll) : Bool :=
  match step a t q s, target b q c.dst with
  | some (op,d), some (other,j) => op == other && resume t d == some j
  | _, _ => false

def check (a b : Code) (t : Table) : Bool :=
  resume t (0,0) == some 0 && t.length == a.length &&
  (List.range t.length).all fun i => t[i]?.any fun row =>
    (row.map Cell.dst).Nodup && (List.range row.length).all fun m =>
      row[m]?.any fun c =>
        Change.arrive a b (0,0) c.path == some (i,c.dst) &&
        [true,false].all fun commit => [true,false].all fun bit =>
          agrees a b t (i,m) c ⟨commit,bit⟩

variable {a b : Code} {t : Table} {i : Nat} {row : List Cell}

theorem pending {s d : State} {bit : Bool} {op : Nat}
    (h : step a t ⟨false,bit⟩ s = some (op,d)) : d = s := by
  cases r : read t s <;> cases f : (EndpointTarget.table a)[s.1]? <;>
    simp [step, r, target, f, EndpointTarget.Row.next, update] at h
  exact h.2.symm

private theorem checked (ok : check a b t = true) (hit : t[i]? = some row) :
    (row.map Cell.dst).Nodup ∧ ∀ m c, row[m]? = some c →
      Change.arrive a b (0,0) c.path = some (i,c.dst) ∧
      ∀ q, agrees a b t (i,m) c q = true := by
  simp only [check, Bool.and_eq_true] at ok
  have h := List.all_eq_true.mp ok.2 i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hit).choose)
  simp only [hit, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun m c e => ?_⟩
  have hc := List.all_eq_true.mp h.2 m (List.mem_range.mpr (List.getElem?_eq_some_iff.mp e).choose)
  simp only [e, Option.any_some, Bool.and_eq_true, beq_iff_eq] at hc
  refine ⟨hc.1, ?_⟩
  rintro ⟨x,y⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp hc.2 x (by cases x <;> simp))
    y (by cases y <;> simp)

private theorem one (ok : check a b t = true) {s : State} {j : Nat}
    (atCut : resume t s = some j) (q : Poll) :
    ∃ op d k, target a q s.1 = some (op,d.1) ∧ step a t q s = some (op,d) ∧
      target b q j = some (op,k) ∧ resume t d = some k := by
  rcases s with ⟨i,m⟩
  obtain ⟨c, hit, rfl⟩ := Option.map_eq_some_iff.mp atCut
  obtain ⟨r, hr, hc⟩ := Option.bind_eq_some_iff.mp
    (show (t[i]?.bind fun row => row[m]?) = some c from hit)
  have h := ((checked ok hr).2 m c hc).2 q
  cases ha : target a q i with
  | none => simp [agrees, step, read, hr, hc, ha] at h
  | some out =>
    obtain ⟨op,u⟩ := out
    cases hb : target b q c.dst with
    | none => simp [agrees, hb] at h
    | some result =>
      obtain ⟨v,k⟩ := result
      simp [agrees, step, read, hr, hc, ha, hb] at h
      obtain ⟨rfl, next⟩ := h
      exact ⟨op, (u,update c m q), k, rfl, by simp [step,read,hr,hc,ha], rfl, next⟩

/-- At any point in an execution the exact destination agrees with
running the replacement on the same polls, including all failed polls. -/
theorem suffix (ok : check a b t = true) {s : State} {j : Nat}
    (atCut : resume t s = some j) (qs : List Poll) :
    ∃ ops d k, run (target a) s.1 qs = some (ops,d.1) ∧
      run (step a t) s qs = some (ops,d) ∧ run (target b) j qs = some (ops,k) ∧
      resume t d = some k := by
  induction qs generalizing s j with
  | nil => exact ⟨[],s,j,rfl,rfl,rfl,atCut⟩
  | cons q qs ih =>
    obtain ⟨op,d,k,old,track,new,hit⟩ := one ok atCut q
    obtain ⟨ops,u,v,oa,tr,nb,last⟩ := ih hit
    exact ⟨op :: ops,u,v,by simp [run,old,oa],by simp [run,track,tr],
      by simp [run,new,nb],last⟩

theorem exact_prefix (ok : check a b t = true) (qs : List Poll) :
    ∃ ops d k, run (target a) 0 qs = some (ops,d.1) ∧
      run (step a t) (0,0) qs = some (ops,d) ∧ run (target b) 0 qs = some (ops,k) ∧
      resume t d = some k := by
  have start : resume t (0,0) = some 0 := by
    simp only [check, Bool.and_eq_true] at ok
    exact eq_of_beq ok.1.1
  exact suffix ok start qs

/-- Both normalized sources reach the continuations corresponding to the
two concrete addresses. No prefix can choose an unrelated equivalent PC. -/
theorem source_cut (ok : check a b t = true) {u v : Spec} {e f : Entries}
    (old : Role.check u a e = true) (next : Role.check v b f = true) (qs : List Poll) :
    ∃ ops d k x y, run (step a t) (0,0) qs = some (ops,d) ∧ resume t d = some k ∧
      run (source u) (.again u.start) qs = some (ops,x) ∧ fits a e d.1 x = true ∧
      run (source v) (.again v.start) qs = some (ops,y) ∧ fits b f k y = true := by
  obtain ⟨ops,d,k,ha,hs,hb,atCut⟩ := exact_prefix ok qs
  obtain ⟨_,x,_,hx,ha',fx⟩ := preserves old qs
  obtain ⟨_,y,_,hy,hb',fy⟩ := preserves next qs
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (ha'.symm.trans ha))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hb'.symm.trans hb))
  exact ⟨_,d,_,x,y,hs,atCut,hx,fx,hy,fy⟩

private theorem nodup_of_map {M : Type} {xs : List M} {f : M → Nat}
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun e => h.1 (List.mem_map_of_mem e), ih h.2⟩

/-- Even an offline encoder given the entire past must have at least
one distinct name for every cell at this old address. -/
theorem necessary (ok : check a b t = true) (hit : t[i]? = some row)
    {M : Type} (encode : List Poll → M) (decode : Nat → M → Nat)
    (correct : ∀ qs ops p j, run (target a) 0 qs = some (ops,p) →
      run (target b) 0 qs = some (ops,j) → decode p (encode qs) = j) :
    ∃ names : List M, names.length = row.length ∧ names.Nodup := by
  have h := checked ok hit
  let name (c : Cell) := encode (c.path.map fun bit => ⟨true,bit⟩)
  refine ⟨row.map name, List.length_map name, nodup_of_map (f := decode i) ?_⟩
  have eq : (row.map name).map (decode i) = row.map Cell.dst := by
    rw [List.map_map]
    apply List.map_congr_left
    intro c hc
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp hc
    obtain ⟨ops, left, right⟩ := Change.common (h.2 m c hm).1
    exact correct _ ops i c.dst left right
  exact eq.symm ▸ h.1

/-- Paths justify the price and are absent from the target table. -/
def render (t : Table) : String :=
  (Lean.toJson (t.map fun row => row.map fun c => [c.dst,c.no,c.yes])).compress ++ "\n"

end Koto.Role.History
