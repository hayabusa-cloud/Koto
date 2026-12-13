import Proof.Role

/-! A finite witness for a live cut between two recurring roles. -/
namespace Koto.Role.Change
open Branch (Code)
abbrev Pair := Nat × Nat
abbrev Relation := List Pair

def joint (a b : Code) (p : Pair) (q : Poll) : Option Pair := do
  let (x,i) ← target a q p.1
  let (y,j) ← target b q p.2
  guard (x == y)
  return (i,j)

def arrive (a b : Code) (p : Pair) : Bits → Option Pair
  | [] => some p
  | bit :: rest => (joint a b p ⟨true,bit⟩).bind (fun next => arrive a b next rest)

private def polls : List Poll := [⟨true,true⟩,⟨true,false⟩,⟨false,true⟩,⟨false,false⟩]

def closed (a b : Code) (r : Relation) : Bool :=
  r.all fun p => polls.all fun q =>
    (joint a b p q).any r.contains

abbrev Row := Option (Nat × Bits)
def admitted (a b : Code) (r : Relation) (i : Nat) : Row → Bool
  | none => true
  | some (j,path) => r.contains (i,j) && arrive a b (0,0) path == some (i,j)

/-- A rejected pair either disagrees at once or has a committed
successor farther down the list. Cycles alone cannot justify rejection. -/
def refutations (a b : Code) : Relation → Bool
  | [] => true
  | p :: rest =>
    [true,false].any (fun bit => (joint a b p ⟨true,bit⟩).all rest.contains) &&
    refutations a b rest

/-- Closed positive pairs already cover their successors. For every
negative pair, check both matching successors, including the branch
that did not witness the failure. -/
def covers (a b : Code) (r bad : Relation) (rows : List Row) : Bool :=
  let all := r ++ bad
  all.contains (0,0) && (r.all fun p => (rows[p.1]?.join).isSome) &&
    (bad.all fun p => [true,false].all fun bit =>
      (joint a b p ⟨true,bit⟩).all all.contains) &&
    refutations a b bad

def check (a b : Code) (r : Relation) (rows : List Row) (bad : Relation := []) : Bool :=
  closed a b r && rows.length == a.length &&
    ((List.range rows.length).all fun i => admitted a b r i (rows[i]?.join)) &&
    covers a b r bad rows

variable {a b : Code} {r bad : Relation} {p : Pair} {rows : List Row}

theorem joint_step {q : Poll} {d : Pair} (h : joint a b p q = some d) :
    ∃ op, target a q p.1 = some (op,d.1) ∧ target b q p.2 = some (op,d.2) := by
  simp [joint, guard, Option.bind_eq_some_iff] at h
  obtain ⟨x,i,hx,y,j,hy,e,rfl⟩ := h
  subst y
  exact ⟨x,hx,hy⟩

theorem common {path : Bits} {d : Pair} (arr : arrive a b p path = some d) :
    ∃ ops, run (target a) p.1 (path.map fun bit => ⟨true,bit⟩) = some (ops,d.1) ∧
      run (target b) p.2 (path.map fun bit => ⟨true,bit⟩) = some (ops,d.2) := by
  induction path generalizing p with
  | nil =>
    simp [arrive] at arr
    subst p
    exact ⟨[],rfl,rfl⟩
  | cons bit rest ih =>
    obtain ⟨m,hm,tail⟩ := Option.bind_eq_some_iff.mp arr
    obtain ⟨x,h1,h2⟩ := joint_step hm
    obtain ⟨ops,t1,t2⟩ := ih tail
    exact ⟨x :: ops, by simp [run,h1,t1], by simp [run,h2,t2]⟩

private theorem successor (ok : closed a b r = true) (h : p ∈ r) (q : Poll) :
    ∃ d, joint a b p q = some d ∧ d ∈ r := by
  have member : q ∈ polls := by
    rcases q with ⟨c,v⟩
    cases c <;> cases v <;> simp [polls]
  have step := List.all_eq_true.mp (List.all_eq_true.mp ok p h) q member
  cases eq : joint a b p q with
  | none => simp [eq] at step
  | some d => exact ⟨d, rfl, by simpa [eq] using step⟩

theorem future (ok : closed a b r = true) (h : p ∈ r) (qs : List Poll) :
    ∃ ops i j, run (target a) p.1 qs = some (ops,i) ∧
      run (target b) p.2 qs = some (ops,j) ∧ (i,j) ∈ r := by
  induction qs generalizing p with
  | nil => exact ⟨[],p.1,p.2,rfl,rfl,h⟩
  | cons q qs ih =>
    obtain ⟨d,eq,hd⟩ := successor ok h q
    obtain ⟨x,h1,h2⟩ := joint_step eq
    obtain ⟨ops,i,j,t1,t2,hr⟩ := ih hd
    exact ⟨x :: ops,i,j,by simp [run,h1,t1],by simp [run,h2,t2],hr⟩

theorem safe {i j : Nat} {path : Bits}
    (ok : check a b r rows bad = true) (row : rows[i]? = some (some (j,path))) :
    arrive a b (0,0) path = some (i,j) ∧
    ∀ qs, ∃ ops u v, run (target a) i qs = some (ops,u) ∧
      run (target b) j qs = some (ops,v) ∧ (u,v) ∈ r := by
  simp only [check, Bool.and_eq_true, and_assoc] at ok
  obtain ⟨stays,_,entries,_⟩ := ok
  have h := List.all_eq_true.mp entries i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp row).choose)
  simp [admitted,row] at h
  exact ⟨h.2, future stays (p := (i,j)) h.1⟩

/-- A matching execution need only have the same sequence of offers.
Its final addresses are private to the two implementations. -/
def Agree (a b : Code) (p : Pair) (qs : List Poll) : Prop :=
  ∃ ops i j, run (target a) p.1 qs = some (ops,i) ∧
    run (target b) p.2 qs = some (ops,j)

private theorem peel {q : Poll} {qs : List Poll} (h : Agree a b p (q :: qs)) :
    ∃ d, joint a b p q = some d ∧ Agree a b d qs := by
  obtain ⟨ops,i,j,ha,hb⟩ := h
  obtain ⟨⟨op,x⟩,hx,tx⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨⟨other,y⟩,hy,ty⟩ := Option.bind_eq_some_iff.mp hb
  obtain ⟨⟨xs,u⟩,hu,e⟩ := Option.bind_eq_some_iff.mp tx
  obtain ⟨⟨ys,v⟩,hv,f⟩ := Option.bind_eq_some_iff.mp ty
  have eq : op :: xs = other :: ys :=
    (Prod.mk.inj (Option.some.inj e)).1.trans (Prod.mk.inj (Option.some.inj f)).1.symm
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  exact ⟨(x,y),by simp [joint,hx,hy,guard],xs,u,v,hu,hv⟩

private theorem distinguishes (ok : refutations a b bad = true) (h : p ∈ bad) :
    ∃ bits : Bits, ¬ Agree a b p (bits.map fun bit => ⟨true,bit⟩) := by
  induction bad generalizing p with
  | nil => simp at h
  | cons d rest ih =>
    rw [refutations,Bool.and_eq_true] at ok
    rcases List.mem_cons.mp h with rfl | hm
    · obtain ⟨bit,_,step⟩ := List.any_eq_true.mp ok.1
      cases eq : joint a b p ⟨true,bit⟩ with
      | none =>
        refine ⟨[bit], fun same => ?_⟩
        obtain ⟨_,next,_⟩ := peel same
        simp [eq] at next
      | some dest =>
        have hd : dest ∈ rest := by simpa [eq] using step
        obtain ⟨bits,fail⟩ := ih ok.2 hd
        refine ⟨bit :: bits, fun same => ?_⟩
        obtain ⟨d,next,tail⟩ := peel same
        cases Option.some.inj (eq.symm.trans next)
        exact fail tail
    · exact ih ok.2 hm

private theorem reached (ok : check a b r rows bad = true) {path : Bits}
    (h : arrive a b (0,0) path = some p) : p ∈ r ++ bad := by
  simp only [check,covers,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨stays,_,_,start,_,both,_⟩ := ok
  suffices ∀ d ∈ r ++ bad, arrive a b d path = some p → p ∈ r ++ bad from
    this (0,0) (List.contains_iff_mem.mp start) h
  clear h
  induction path with
  | nil =>
    intro d hd e
    cases Option.some.inj e
    exact hd
  | cons bit rest ih =>
    intro d hd arr
    obtain ⟨next,step,tail⟩ := Option.bind_eq_some_iff.mp arr
    refine ih next ?_ tail
    rcases List.mem_append.mp hd with good | rejected
    · obtain ⟨_,eq,hm⟩ := successor stays good ⟨true,bit⟩
      cases Option.some.inj (eq.symm.trans step)
      exact List.mem_append_left _ hm
    · have replies := List.all_eq_true.mp both d rejected
      have hit := List.all_eq_true.mp replies bit (by cases bit <;> simp)
      simpa [step] using hit

/-- No common arrival at a missing row can survive all future inputs.
The distinguishing suffix may differ between candidate destinations. -/
theorem refused (ok : check a b r rows bad = true) {i j : Nat} {path : Bits}
    (missing : (rows[i]?.join).isSome = false)
    (arr : arrive a b (0,0) path = some (i,j)) :
    ∃ bits : Bits, ¬ Agree a b (i,j) (bits.map fun bit => ⟨true,bit⟩) := by
  have hit := reached ok arr
  simp only [check,covers,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨_,_,_,_,represented,_,blocked⟩ := ok
  rcases List.mem_append.mp hit with good | rejected
  · have present := List.all_eq_true.mp represented (i,j) good
    simp [missing] at present
  · exact distinguishes blocked rejected

/-- An ordinary resume table has exactly the domain specified by common
arrival and agreement on every future poll sequence. -/
theorem domain (ok : check a b r rows bad = true) (i : Nat) :
    (rows[i]?.join).isSome = true ↔ ∃ j path,
      arrive a b (0,0) path = some (i,j) ∧ ∀ qs, Agree a b (i,j) qs := by
  constructor
  · intro present
    obtain ⟨⟨j,path⟩,hit⟩ := Option.isSome_iff_exists.mp present
    have row : rows[i]? = some (some (j,path)) := by
      cases e : rows[i]? <;> simp [e] at hit ⊢
      exact hit
    obtain ⟨arr,keep⟩ := safe ok row
    refine ⟨j,path,arr,fun qs => ?_⟩
    obtain ⟨ops,u,v,ha,hb,_⟩ := keep qs
    exact ⟨ops,u,v,ha,hb⟩
  · rintro ⟨j,path,arr,keep⟩
    cases present : (rows[i]?.join).isSome with
    | true => rfl
    | false =>
      obtain ⟨_,fail⟩ := refused ok present arr
      exact False.elim (fail (keep _))

end Koto.Role.Change
