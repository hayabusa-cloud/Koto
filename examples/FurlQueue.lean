import FurlPack

/-! Ghost positions witness order. At runtime a port stores only
payloads. In particular repeated payloads need no equality test. -/
namespace Koto.FurlQueue
open FurlFlow FurlHead

variable {P X : Type} [DecidableEq P]
abbrev FIFO (P X : Type) := P → List X

def write (q : FIFO P X) (p : P) (x : X) : FIFO P X :=
  fun r => if p = r then q r ++ [x] else q r

def drop (q : FIFO P X) (p : P) : FIFO P X :=
  fun r => if p = r then (q r).tail else q r

variable {f : Flow} {p : Nat → P} {w : Nat → P → Prop}
  {x : Nat → X} {c : Cut} {q : FIFO P X}

structure Rep (f : Flow) (p : Nat → P) (x : Nat → X) (c : Cut) (q : FIFO P X) : Prop where
  legal : Legal f c
  fifo : ∀ r, ∃ l : List Nat, q r = l.map x ∧ l.Pairwise (· < ·) ∧
    ∀ j, j ∈ l ↔ pending c j ∧ p j = r

omit [DecidableEq P] in
theorem empty (k) : Rep f p x (beginAt k) (fun _ => []) := by
  refine ⟨initial _ _,fun r => ⟨[],rfl,.nil,?_⟩⟩
  intro j
  simp [pending,beginAt]
  omega

theorem enqueue (h : Safe f p w) (m : Rep f p x c q) (j : Nat) (a : Can f c j) :
    Rep f p x (push c j) (write q (p j) (x j)) := by
  have ge : c.next ≤ j := Nat.le_of_not_gt (fun e => a.1 (m.legal.consumed _ e))
  refine ⟨send _ _ m.legal _ a,?_⟩
  intro r
  obtain ⟨l,e,o,u⟩ := m.fifo r
  by_cases z : p j = r
  · subst r
    refine ⟨l ++ [j],by simp [write,e],List.pairwise_append.mpr ⟨o,by simp,?_⟩,?_⟩
    · intro i t k g
      obtain rfl := List.mem_singleton.mp g
      obtain ⟨b,d⟩ := (u _).mp t
      exact FurlHead.tail _ _ _ h _ m.legal _ a _ b.1 d
    intro i
    by_cases v : i = j
    · simp [v,pending,push,RippleCut.insert,ge]
    simp [v,u,pending,push,RippleCut.insert]
  refine ⟨l,by simp [write,z,e],o,?_⟩
  intro i
  by_cases v : i = j
  · simp [v,z,u]
  simp [v,u,pending,push,RippleCut.insert]

omit [DecidableEq P] in
theorem first (h : Safe f p w) (m : Rep f p x c q) (r) (listen : w c.next r)
    {l : List Nat} {i : Nat} (o : (i::l).Pairwise (· < ·))
    (u : ∀ j, j ∈ i::l ↔ pending c j ∧ p j = r) :
    i = c.next ∧ c.sent c.next ∧ p c.next = r := by
  obtain ⟨b,d⟩ := (u i).mp (by simp)
  obtain ⟨a,e⟩ := active _ _ _ h.2 _ m.legal _ b (d.symm ▸ listen)
  have z := e.trans d
  refine ⟨?_,a,z⟩
  rcases List.mem_cons.mp ((u _).mpr ⟨⟨a,Nat.le_refl _⟩,z⟩) with f|g
  · exact f.symm
  exact False.elim (Nat.not_le_of_gt ((List.pairwise_cons.mp o).1 _ g) b.2)

theorem dequeue (h : Safe f p w) (m : Rep f p x c q) (r) (listen : w c.next r)
    (v vs) (head : q r = v::vs) :
    c.sent c.next ∧ p c.next = r ∧ x c.next = v ∧ Rep f p x (pop c) (drop q r) := by
  obtain ⟨l,e,o,u⟩ := m.fifo r
  cases l with
  | nil => simp [e] at head
  | cons i l =>
    obtain ⟨eq,a,b⟩ := first h m r listen o u
    subst i
    have eq := List.cons.inj (e.symm.trans head)
    refine ⟨a,b,eq.1,take _ _ m.legal a,?_⟩
    intro s
    by_cases z : r = s
    · subst s
      obtain ⟨lt,t⟩ := List.pairwise_cons.mp o
      refine ⟨l,by simp [drop,e],t,?_⟩
      intro j
      constructor
      · intro d
        have f := (u j).mp (.tail _ d)
        exact ⟨⟨f.1.1,lt j d⟩,f.2⟩
      rintro ⟨⟨d,gt⟩,k⟩
      change c.next + 1 ≤ j at gt
      exact (List.mem_cons.mp ((u j).mpr ⟨⟨d,by omega⟩,k⟩)).resolve_left (by omega)
    obtain ⟨t,e',o',u'⟩ := m.fifo s
    refine ⟨t,by simp [drop,z,e'],o',?_⟩
    intro j
    by_cases v : j = c.next
    · simp [u',v,b,z]
    rw [u']
    simp only [pending,pop]
    have iff : c.next ≤ j ↔ c.next+1 ≤ j := by omega
    rw [iff]

theorem ready (h : Safe f p w) (m : Rep f p x c q) :
    c.sent c.next ↔ ∃ r v vs, w c.next r ∧ q r = v :: vs := by
  constructor
  · intro a
    obtain ⟨l,e,_,u⟩ := m.fifo (p c.next)
    have t := (u _).mpr ⟨⟨a,Nat.le_refl _⟩,rfl⟩
    cases l with
    | nil => cases t
    | cons i l => exact ⟨_,_,_,h.1 _,e⟩
  rintro ⟨_,_,_,l,e⟩
  exact (dequeue h m _ l _ _ e).1

theorem room (h : Safe f p w) (m : Rep f p x c q) (no : ¬ c.sent c.next) :
    q (p c.next) = [] ∧ Can f c c.next := by
  refine ⟨?_,no,fun _ e => m.legal.consumed _ (f.back e),fun _ e => f.back (f.post e)⟩
  cases e : q (p c.next) with
  | nil => rfl
  | cons v vs => exact False.elim (no ((ready h m).mpr ⟨_,_,_,h.1 _,e⟩))

end Koto.FurlQueue
