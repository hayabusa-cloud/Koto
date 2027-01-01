import BraidLower

namespace Koto.Braid
variable {S A V : Type}
variable {M : World S A V} {s q t : S} {a b : A} {u v w : List A}
variable {L R D E : Language A}

variable {I J : Type} {G : Menu I A} {H : Menu J A} {i : I} {j : J}

/-- Change from the first menu to the second on its first action.
No silent edges or products of menu states are needed. -/
def chain (G : Menu I A) (H : Menu J A) (j : J) : Menu (Sum I J) A
  | .inl i => (G i).map (fun (a,x) => (a,Sum.inl x)) ++
               (H j).map (fun (a,y) => (a,Sum.inr y))
  | .inr k => (H k).map (fun (a,y) => (a,Sum.inr y))

theorem firstLetter (G : Menu I A) (i : I) (a : A) (u : List A) :
    words G i (a::u) ↔ ∃ k, (a,k) ∈ G i ∧ words G k u := by
  constructor
  · rintro ⟨_,h⟩
    cases h with
    | cons p d => exact ⟨_,p,_,d⟩
  rintro ⟨k,p,_,d⟩
  exact ⟨_,.cons p d⟩

theorem secondMenu {k : J} :
    words (chain G H j) (.inr k) u ↔ words H k u := by
  induction u generalizing k with
  | nil => exact ⟨fun _ => ⟨_,.nil _⟩,fun _ => ⟨_,.nil _⟩⟩
  | cons a u ih =>
    rw [firstLetter,firstLetter]
    constructor
    · rintro ⟨x,m,z⟩
      obtain ⟨⟨b,q⟩,d,e⟩ := List.mem_map.mp m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨q,d,ih.mp z⟩
    rintro ⟨q,d,z⟩
    exact ⟨_,List.mem_map.mpr ⟨(a,q),d,rfl⟩,ih.mpr z⟩

theorem chainLanguage : words (chain G H j) (.inl i) = blocks (words G i) (words H j) := by
  funext w
  apply propext
  induction w generalizing i with
  | nil =>
    exact ⟨fun _ => ⟨[],[],⟨_,.nil _⟩,⟨_,.nil _⟩,rfl⟩,fun _ => ⟨_,.nil _⟩⟩
  | cons a w ih =>
    rw [firstLetter]
    constructor
    · rintro ⟨x,m,z⟩
      rcases List.mem_append.mp m with e|e
      · obtain ⟨⟨b,q⟩,p,e⟩ := List.mem_map.mp e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        obtain ⟨l,r,t,d,rfl⟩ := ih.mp z
        exact ⟨b::l,r,(firstLetter _ _ _ _).mpr ⟨q,p,t⟩,d,rfl⟩
      obtain ⟨⟨b,q⟩,p,e⟩ := List.mem_map.mp e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨[],b::w,⟨_,.nil _⟩,(firstLetter _ _ _ _).mpr ⟨q,p,secondMenu.mp z⟩,rfl⟩
    rintro ⟨l,r,t,d,e⟩
    cases l with
    | nil =>
      change a::w = r at e
      subst r
      obtain ⟨q,p,z⟩ := (firstLetter _ _ _ _).mp d
      exact ⟨_,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(a,q),p,rfl⟩)),secondMenu.mpr z⟩
    | cons b l =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      obtain ⟨q,p,z⟩ := (firstLetter _ _ _ _).mp t
      exact ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(_,q),p,rfl⟩)),ih.mpr ⟨_,_,z,d,rfl⟩⟩

structure Script (A : Type) where
  State : Type
  start : State
  eqv : DecidableEq State
  nodes : Cover State
  menu : Menu State A

def denotes (p : Script A) := words p.menu p.start

def thenRun (p r : Script A) : Script A :=
  letI := p.eqv
  letI := r.eqv
  ⟨Sum p.State r.State,.inl p.start,inferInstance,
    ⟨(p.nodes.items.map Sum.inl) ++ (r.nodes.items.map Sum.inr),by
      intro z
      cases z with
      | inl x => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,p.nodes.full _,rfl⟩))
      | inr y => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,r.nodes.full _,rfl⟩))⟩,
    chain p.menu r.menu r.start⟩

theorem denoteThen (p r : Script A) :
    denotes (thenRun p r) = blocks (denotes p) (denotes r) := chainLanguage

theorem nodeCost (p r : Script A) :
    (thenRun p r).nodes.items.length = p.nodes.items.length + r.nodes.items.length := by
  simp [thenRun]

end Koto.Braid
