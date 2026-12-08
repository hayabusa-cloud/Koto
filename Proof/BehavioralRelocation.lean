import Proof.EndpointBehavior
import Proof.RelocationTable

/-! Offline relocation by shared committed offers and equivalent residual
    behavior. Both cursors keep the addresses of their original images. -/
namespace Koto.BehavioralRelocation

open Branch (Code Program Typed Represents MachineRun)
open HandlerCut (frontier)
open EndpointBehavior (normal)

structure Cursor where
  pc : Nat
  body : Program

structure Site where
  old : Cursor
  new : Cursor

/-- Kernel meaning is ordinary structural equality. Lean can immediately
    recognize the same stored continuation during executable replay. -/
private def sameBody (a b : Program) : Bool :=
  withPtrEq a b (fun _ => a == b) (by rintro rfl; simp)

private theorem sameBody_eq (a b : Program) : sameBody a b = true ↔ a = b := by
  simp [sameBody, withPtrEq]

private def sameSite (a b : Site) : Bool :=
  a.old.pc == b.old.pc && a.new.pc == b.new.pc &&
  sameBody a.old.body b.old.body && sameBody a.new.body b.new.body

private theorem sameSite_eq (a b : Site) : sameSite a b = true ↔ a = b := by
  rcases a with ⟨⟨i,p⟩,⟨j,q⟩⟩
  rcases b with ⟨⟨k,r⟩,⟨l,s⟩⟩
  simp [sameSite, sameBody_eq, and_left_comm, and_assoc]

private def distinctChildren : List Site → List Site
  | [a,b] => if sameSite a b then [a] else [a,b]
  | xs => xs

private theorem mem_distinct (xs : List Site) (s : Site) :
    s ∈ distinctChildren xs ↔ s ∈ xs := by
  match xs with
  | [a,b] => by_cases eq : a = b <;> simp [distinctChildren, sameSite_eq, eq]
  | [] | [_] | _ :: _ :: _ :: _ => rfl

private theorem first_distinct (xs : List Site) (select : Site → Option α) :
    (distinctChildren xs).findSome? select = xs.findSome? select := by
  match xs with
  | [a,b] =>
    by_cases eq : a = b
    · subst b; cases h : select a <;> simp [distinctChildren, sameSite_eq, h]
    · simp [distinctChildren, sameSite_eq, eq]
  | [] | [_] | _ :: _ :: _ :: _ => rfl

def Cursor.advance (g : Code) (c : Cursor) (bit : Bool) : Option Cursor :=
  match c.body with
  | .pure _ => none
  | .seq a p => (RelocationTable.actionNext g c.pc a).map (fun i => ⟨i,p⟩)
  | .receive y n => (RelocationTable.arms g c.pc).map fun (i,j) =>
    if bit then ⟨i,y⟩ else ⟨j,n⟩

def hop (old new : Code) (s : Site) (bit : Bool) : Option Site := do
  if frontier s.old.body ≠ frontier s.new.body then none else
    return ⟨← s.old.advance old bit, ← s.new.advance new bit⟩

private def reads : Program → Bool
  | .receive _ _ => true
  | _ => false

def children (old new : Code) (s : Site) : List Site :=
  let bits := if reads s.old.body || reads s.new.body then [true,false] else [false]
  bits.filterMap (hop old new s)

private theorem ignored (h : reads c.body = false) : Cursor.advance g c true = c.advance g false := by
  rcases c with ⟨i,p⟩; cases p <;> first | rfl | contradiction

theorem mem_children : child ∈ children old new s ↔ ∃ b, hop old new s b = some child := by
  unfold children
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨b,_,h⟩; exact ⟨b,h⟩
  · rintro ⟨b,h⟩
    split
    next => exact ⟨b,by cases b <;> simp,h⟩
    next no =>
      have l : reads s.old.body = false := by cases h' : reads s.old.body <;> simp_all
      have r : reads s.new.body = false := by cases h' : reads s.new.body <;> simp_all
      refine ⟨false,by simp,?_⟩
      cases b with
      | false => exact h
      | true => simpa only [hop,ignored l,ignored r] using h

private theorem hop_parts (h : hop old new s b = some child) :
    frontier s.old.body = frontier s.new.body ∧ s.old.advance old b = some child.old ∧
      s.new.advance new b = some child.new := by
  unfold hop at h
  split at h
  next => contradiction
  next eq =>
    obtain ⟨c,l,c',r,joined⟩ := (by simpa [Option.bind_eq_some_iff] using h)
    cases joined
    exact ⟨Classical.byContradiction eq,l,r⟩

private theorem descends (h : Cursor.advance g c b = some dest) : dest.body.depth < c.body.depth := by
  rcases c with ⟨i,p⟩
  cases p with
  | pure => contradiction
  | seq a p =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [Branch.Program.depth]
  | receive p q =>
    obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h
    cases b <;> simp [Branch.Program.depth] <;> omega

theorem child_smaller (h : child ∈ children old new s) :
    child.old.body.depth < s.old.body.depth := by
  obtain ⟨_,hop⟩ := mem_children.mp h
  exact descends (hop_parts hop).2.1

inductive Path (old new : Code) : Site → Site → Prop where
  | here : Path old new s s
  | step : child ∈ children old new s → Path old new child dest → Path old new s dest

/-- Fuel bounds path length using the old finite source. Two ordinary receives
    contribute one recursive visit even when their payload type is Boolean. -/
def visits (old new : Code) : Nat → Site → List Site
  | 0, s => [s]
  | n+1, s => s :: (distinctChildren (children old new s)).flatMap (visits old new n)

/-- Observe the current site first, then try each reply in the original order. -/
def firstChoice (old new : Code) (select : Site → Option α) : Nat → Site → Option α
  | 0, s => select s
  | n+1, s => (select s).or ((children old new s).findSome? (firstChoice old new select n))

private theorem find_flatMap (xs : List α) (f : α → List β) (pick : β → Option γ) :
    (xs.flatMap f).findSome? pick = xs.findSome? (fun x => (f x).findSome? pick) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.findSome?_append, List.findSome?_cons, ih]
    cases (f x).findSome? pick <;> rfl

theorem visits_first (old new : Code) (select : Site → Option α) (n : Nat) (s : Site) :
    (visits old new n s).findSome? select = firstChoice old new select n s := by
  induction n generalizing s with
  | zero => simp [visits, firstChoice]
  | succ n ih =>
    simp only [visits, firstChoice, List.findSome?_cons, find_flatMap, ih, first_distinct]
    cases select s <;> rfl

theorem mem_visits (bound : start.old.body.depth ≤ n) :
    dest ∈ visits old new n start ↔ Path old new start dest := by
  induction n generalizing start with
  | zero =>
    constructor
    · intro h; cases List.mem_singleton.mp h; exact .here
    · intro h; cases h with
      | here => exact List.mem_singleton_self _
      | step child _ => have := child_smaller child; omega
  | succ n ih =>
    simp only [visits,List.mem_cons,List.mem_flatMap,mem_distinct]
    constructor
    · rintro (rfl | ⟨child,member,rest⟩)
      · exact .here
      · have := child_smaller member
        exact .step member ((ih (by omega)).mp rest)
    · intro h
      cases h with
      | here => exact .inl rfl
      | step member path =>
        have := child_smaller member
        exact .inr ⟨_,member,(ih (by omega)).mpr path⟩

private theorem Cursor.checked {c dest : Cursor} (rep : Represents g c.pc c.body) (move : c.advance g b = some dest) :
    Represents g dest.pc dest.body ∧ dest.body = EndpointBehavior.next c.body b ∧
      ∃ a, frontier c.body = .offered a ∧ ∀ {s after}, a.Valid s after →
        Branch.MachineStep g ⟨c.pc,s⟩ ⟨⟨0,.ok⟩,b⟩ ⟨dest.pc,after⟩ := by
  rcases c with ⟨pc,p⟩
  cases p with
  | pure => contradiction
  | seq a p =>
    cases rep with
    | seq fetch tail =>
      simp [Cursor.advance,RelocationTable.actionNext,fetch] at move
      cases move
      exact ⟨tail,rfl,a,rfl,fun valid => .commit fetch valid⟩
  | receive p q =>
    cases rep with
    | receive fetch y n =>
      cases b <;> simp [Cursor.advance,RelocationTable.arms,fetch] at move <;> cases move
      · exact ⟨n,rfl,_,rfl,fun valid => .receive fetch valid⟩
      · exact ⟨y,rfl,_,rfl,fun valid => .receive fetch valid⟩

theorem Path.cuts (path : Path old new start dest)
    (oldAt : Represents old start.old.pc start.old.body) (newAt : Represents new start.new.pc start.new.body) :
    Represents old dest.old.pc dest.old.body ∧ Represents new dest.new.pc dest.new.body := by
  induction path with
  | here => exact ⟨oldAt,newAt⟩
  | step member _ ih =>
    obtain ⟨_,move⟩ := mem_children.mp member
    obtain ⟨_,l,r⟩ := hop_parts move
    exact ih (Cursor.checked oldAt l).1 (Cursor.checked newAt r).1

private theorem advance_offered {c : Cursor} (rep : Represents g c.pc c.body)
    (offer : frontier c.body = .offered a) (b : Bool) :
    ∃ i, c.advance g b = some ⟨i,EndpointBehavior.next c.body b⟩ := by
  rcases c with ⟨i,p⟩
  cases rep with
  | pure => cases offer
  | seq row _ => simp [Cursor.advance, RelocationTable.actionNext, row, EndpointBehavior.next]
  | receive row _ _ =>
    cases b <;> simp [Cursor.advance, RelocationTable.arms, row, EndpointBehavior.next]

/-- At a represented pair, future observations agree exactly when the current
    observations agree and every common successor has the same future. -/
theorem normal_iff_children {s : Site} (left : Represents old s.old.pc s.old.body)
    (right : Represents new s.new.pc s.new.body) :
    normal s.old.body = normal s.new.body ↔ frontier s.old.body = frontier s.new.body ∧
      ∀ c ∈ children old new s, normal c.old.body = normal c.new.body := by
  constructor
  · intro same
    refine ⟨EndpointBehavior.normal_iff_tests.mp same [], ?_⟩
    intro c member
    obtain ⟨b,step⟩ := mem_children.mp member
    obtain ⟨_,l,r⟩ := hop_parts step
    rw [(Cursor.checked left l).2.1, (Cursor.checked right r).2.1,
      ← EndpointBehavior.next_normal, ← EndpointBehavior.next_normal, same]
  · rintro ⟨head,subs⟩
    apply EndpointBehavior.normal_iff_tests.mpr
    intro bits
    cases bits with
    | nil => exact head
    | cons b bs =>
      cases f : frontier s.old.body with
      | returned v =>
        have pure_of {p : Program} (eq : frontier p = .returned v) : p = .pure v := by
          cases p <;> cases eq; rfl
        exact congrArg (fun p => EndpointBehavior.observe p (b :: bs))
          ((pure_of f).trans (pure_of (head.symm.trans f)).symm)
      | offered a =>
        obtain ⟨i,l⟩ := advance_offered left f b
        obtain ⟨j,r⟩ := advance_offered right (head ▸ f) b
        have step : hop old new s b = some
            ⟨⟨i,EndpointBehavior.next s.old.body b⟩,⟨j,EndpointBehavior.next s.new.body b⟩⟩ := by
          simp [hop,head,l,r]
        exact EndpointBehavior.normal_iff_tests.mp (subs _ (mem_children.mpr ⟨b,step⟩)) bs

theorem Path.arrival (path : Path old new start dest) (oldAt : Represents old start.old.pc start.old.body)
    (newAt : Represents new start.new.pc start.new.body) (typed : Typed start.old.body s out) :
    ∃ rs after, MachineRun old ⟨start.old.pc,s⟩ rs ⟨dest.old.pc,after⟩ ∧
      MachineRun new ⟨start.new.pc,s⟩ rs ⟨dest.new.pc,after⟩ := by
  induction path generalizing s with
  | here => exact ⟨[],s,.nil,.nil⟩
  | step member _ ih =>
    obtain ⟨b,move⟩ := mem_children.mp member
    obtain ⟨same,l,r⟩ := hop_parts move
    obtain ⟨left,residual,a,offer,oldStep⟩ := Cursor.checked oldAt l
    obtain ⟨right,_,act,offer',newStep⟩ := Cursor.checked newAt r
    cases HandlerCut.Frontier.offered.inj (offer.symm.trans (same.trans offer'))
    obtain ⟨mid,valid,tails⟩ := EndpointBehavior.typed_offer typed offer
    obtain ⟨rs,after,first,second⟩ := ih left right (residual ▸ tails b)
    exact ⟨⟨⟨0,.ok⟩,b⟩::rs,after,.cons (oldStep valid) first,.cons (newStep valid) second⟩

def entry (p q : Program) : Site := ⟨⟨0,p⟩,⟨0,q⟩⟩

def Eligible (old new : Code) (p q : Program) (pc dst : Nat) : Prop :=
  ∃ u v, Path old new (entry p q) ⟨⟨pc,u⟩,⟨dst,v⟩⟩ ∧ normal u = normal v

/-- Read one committed offer directly from the installed graph. -/
def edge (g : Code) (pc : Nat) (a : Sequence.Action) (b : Bool) : Option Nat :=
  match g[pc]? with
  | some (.action actual i) => if actual = a then some i else none
  | some (.receive y n) => if a = .recv .bool then some (if b then y else n) else none
  | _ => none

def follow (g : Code) (pc : Nat) : List (Sequence.Action × Bool) → Option Nat
  | [] => some pc
  | (a,b)::rest => (edge g pc a b).bind fun dst => follow g dst rest

private theorem edge_iff {c : Cursor} (rep : Represents g c.pc c.body) :
    edge g c.pc a b = some i ↔ frontier c.body = .offered a ∧
      c.advance g b = some ⟨i,EndpointBehavior.next c.body b⟩ := by
  rcases c with ⟨pc,p⟩
  cases rep with
  | pure fetch => simp [edge,fetch,frontier]
  | seq fetch _ =>
    simp [edge,fetch,frontier,Cursor.advance,EndpointBehavior.next,RelocationTable.actionNext]
  | receive fetch _ _ =>
    cases b <;> simp [edge,fetch,frontier,Cursor.advance,EndpointBehavior.next,RelocationTable.arms,eq_comm]

private theorem Path.word (path : Path old new start dest)
    (left : Represents old start.old.pc start.old.body) (right : Represents new start.new.pc start.new.body) :
    ∃ word, follow old start.old.pc word = some dest.old.pc ∧ follow new start.new.pc word = some dest.new.pc := by
  induction path with
  | here => exact ⟨[],rfl,rfl⟩
  | @step s child z member _ ih =>
    obtain ⟨b,move⟩ := mem_children.mp member
    obtain ⟨same,l,r⟩ := hop_parts move
    obtain ⟨left',tail,a,offer,_⟩ := Cursor.checked left l
    obtain ⟨right',tail',_⟩ := Cursor.checked right r
    obtain ⟨xs,ok,ok'⟩ := ih left' right'
    have e : edge old s.old.pc a b = some child.old.pc := (edge_iff left).mpr ⟨offer,by simpa [←tail] using l⟩
    have e' : edge new s.new.pc a b = some child.new.pc := (edge_iff right).mpr ⟨same ▸ offer,by simpa [←tail'] using r⟩
    exact ⟨(a,b)::xs,by simp [follow,e,ok],by simp [follow,e',ok']⟩

private theorem path_of_word (word : List (Sequence.Action × Bool)) {start : Site}
    (left : Represents old start.old.pc start.old.body) (right : Represents new start.new.pc start.new.body)
    (l : follow old start.old.pc word = some pc) (r : follow new start.new.pc word = some dst) :
    ∃ u v, Path old new start ⟨⟨pc,u⟩,⟨dst,v⟩⟩ := by
  induction word generalizing start with
  | nil =>
    cases Option.some.inj l
    cases Option.some.inj r
    exact ⟨_,_,.here⟩
  | cons item xs ih =>
    obtain ⟨a,b⟩ := item
    obtain ⟨i,e,tail⟩ := Option.bind_eq_some_iff.mp l
    obtain ⟨j,e',tail'⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨f,move⟩ := (edge_iff left).mp e
    obtain ⟨f',move'⟩ := (edge_iff right).mp e'
    let child : Site := ⟨⟨i,EndpointBehavior.next start.old.body b⟩,⟨j,EndpointBehavior.next start.new.body b⟩⟩
    have member : child ∈ children old new start := mem_children.mpr ⟨b,by simp [hop,f,f',move,move',child]⟩
    obtain ⟨u,v,path⟩ := ih (start := child) (Cursor.checked left move).1
      (Cursor.checked right move').1 tail tail'
    exact ⟨u,v,.step member path⟩

/-- Exactness in terms independent of the table's traversal. A single
    committed word reaches both addresses, and every future offer test agrees. -/
theorem eligible_iff (left : Represents old 0 p) (right : Represents new 0 q) :
    Eligible old new p q pc dst ↔ ∃ word u v,
      follow old 0 word = some pc ∧ follow new 0 word = some dst ∧
      Represents old pc u ∧ Represents new dst v ∧
      ∀ bs, EndpointBehavior.observe u bs = EndpointBehavior.observe v bs := by
  constructor
  · rintro ⟨u,v,path,same⟩
    obtain ⟨w,l,r⟩ := path.word left right
    obtain ⟨a,b⟩ := path.cuts left right
    exact ⟨w,u,v,l,r,a,b,EndpointBehavior.normal_iff_tests.mp same⟩
  · rintro ⟨w,u,v,l,r,a,b,tests⟩
    obtain ⟨_,_,path⟩ := path_of_word w (start := entry p q) left right l r
    obtain ⟨a',b'⟩ := path.cuts left right
    cases EndpointReplacement.unique_residual a a'
    cases EndpointReplacement.unique_residual b b'
    exact ⟨_,_,path,EndpointBehavior.normal_iff_tests.mpr tests⟩

private def describe : Program → Nat × Program
  | .pure v => (0, .pure v)
  | .seq a p => let (d, rest) := describe p; (d+1, .seq a rest)
  | .receive p q =>
    let (d, left) := describe p
    if sameBody p q then (d+1, .seq (.recv .bool) left)
    else
      let (e, right) := describe q
      (max d e + 1, EndpointBehavior.choose left right)

private theorem describe_exact (p : Program) : describe p = (p.depth, normal p) := by
  induction p with
  | pure => rfl
  | seq a p ih => simp [describe, ih, Program.depth, normal]
  | receive p q ip iq =>
    by_cases eq : p = q
    · subst q; simp [describe, sameBody_eq, ip, Program.depth, normal, EndpointBehavior.choose]
    · simp [describe, sameBody_eq, eq, ip, iq, Program.depth, normal]

private def pairs (old new : Code) (p q : Program) : List (Nat × Nat) :=
  ((visits old new (describe p).1 (entry p q)).filter
    (fun s => (describe s.old.body).2 == (describe s.new.body).2)).map
    (fun s => (s.old.pc,s.new.pc))

private theorem mem_pairs : (pc,dst) ∈ pairs old new p q ↔ Eligible old new p q pc dst := by
  simp only [pairs, describe_exact]
  constructor
  · rintro h
    obtain ⟨⟨⟨i,u⟩,⟨j,v⟩⟩,filtered,eq⟩ := List.mem_map.mp h
    cases eq
    obtain ⟨visited,same⟩ := List.mem_filter.mp filtered
    exact ⟨u,v,(mem_visits (Nat.le_refl _)).mp visited,beq_iff_eq.mp same⟩
  · rintro ⟨u,v,path,same⟩
    exact List.mem_map.mpr ⟨⟨⟨pc,u⟩,⟨dst,v⟩⟩,List.mem_filter.mpr
      ⟨(mem_visits (Nat.le_refl _)).mpr path,beq_iff_eq.mpr same⟩,rfl⟩

def table (old new : Code) (p q : Program) : List (Option Nat) :=
  let candidates := pairs old new p q
  (List.range old.length).map fun pc => candidates.lookup pc

def destinationAt (pc : Nat) (s : Site) : Option Nat :=
  if s.old.pc = pc ∧ normal s.old.body = normal s.new.body then some s.new.pc else none

private theorem lookup_sites (xs : List Site) (pc : Nat) :
    (((xs.filter (fun s => normal s.old.body == normal s.new.body)).map
      (fun s => (s.old.pc, s.new.pc))).lookup pc) = xs.findSome? (destinationAt pc) := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    by_cases equal : normal s.old.body = normal s.new.body
    · rw [List.filter_cons_of_pos (by simpa using equal)]
      simp only [List.map_cons, List.lookup_cons, List.findSome?_cons, ih]
      by_cases atPC : pc = s.old.pc
      · simp [destinationAt, equal, atPC]
      · simp [destinationAt, equal, Bool.beq_eq_decide_eq, atPC, Ne.symm atPC]
    · rw [List.filter_cons_of_neg (by simpa using equal), ih, List.findSome?_cons]
      simp [destinationAt, equal]

/-- Sharing preserves the actual destination selected by the original
    ordered reply search, including its choice among several eligible rows. -/
theorem table_first (old new : Code) (p q : Program) (pc : Nat) (bound : pc < old.length) :
    (table old new p q)[pc]? =
      some (firstChoice old new (destinationAt pc) p.depth (entry p q)) := by
  simp [table, bound, pairs, describe_exact, lookup_sites, visits_first]

theorem selected (row : (table old new p q)[pc]? = some (some dst)) : Eligible old new p q pc dst := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp row
  simp only [table,List.length_map,List.length_range] at bound
  have hit : (pairs old new p q).lookup pc = some dst := by simpa [table,bound] using row
  obtain ⟨_,_,found⟩ := List.lookup_eq_some_iff.mp hit
  exact mem_pairs.mp (by simp [found])

theorem missing_iff (bound : pc < old.length) :
    (table old new p q)[pc]? = some none ↔ ∀ dst, ¬Eligible old new p q pc dst := by
  simp only [table,List.getElem?_map,List.getElem?_range,bound,Option.map_some,
    Option.some.injEq,List.lookup_eq_none_iff]
  constructor
  · intro absent dst h
    simpa using absent (pc,dst) (mem_pairs.mpr h)
  · rintro no ⟨i,dst⟩ h
    simp only [bne_iff_ne]
    intro eq
    cases eq
    exact no dst (mem_pairs.mp h)

theorem represented_cut (oldAt : Represents old 0 p) (newAt : Represents new 0 q)
    (row : (table old new p q)[pc]? = some (some dst)) :
    ∃ u v, Represents old pc u ∧ Represents new dst v ∧ normal u = normal v := by
  obtain ⟨u,v,path,eq⟩ := selected row
  obtain ⟨l,r⟩ := path.cuts oldAt newAt
  exact ⟨u,v,l,r,eq⟩

theorem common_arrival (oldAt : Represents old 0 p) (newAt : Represents new 0 q)
    (typed : Typed p s out) (row : (table old new p q)[pc]? = some (some dst)) :
    ∃ rs after, MachineRun old ⟨0,s⟩ rs ⟨pc,after⟩ ∧ MachineRun new ⟨0,s⟩ rs ⟨dst,after⟩ := by
  obtain ⟨_,_,path,_⟩ := selected row
  exact path.arrival oldAt newAt typed

theorem original_source (specialized : Surface.specialize src env = some p)
    (oldAt : Represents old 0 p) (newAt : Represents new 0 q) (row : (table old new p q)[pc]? = some (some dst))
    (pre : MachineRun old ⟨0,initial⟩ past ⟨pc,s⟩) (post : MachineRun new ⟨dst,s⟩ future last) :
    ∃ term names u v, Surface.Run ⟨src,env,initial⟩ (past ++ future) ⟨term,names,last.state⟩ ∧
      Surface.Specializes term names u ∧ Represents new last.position v ∧ normal u = normal v := by
  obtain ⟨_,_,l,r,same⟩ := represented_cut oldAt newAt row
  exact EndpointBehavior.original_source specialized oldAt l r same pre post

end Koto.BehavioralRelocation
