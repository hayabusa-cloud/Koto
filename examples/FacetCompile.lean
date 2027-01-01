import FacetFamily

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {M : World S A V} {a b : A} {G : Graph Q E} {s : S}
  {row : Q → S} {p q r : Q} {u w : List E} {e : E}

variable {P : Labels E A V} {v : V} {g : Q → Prop}

variable {T : Type}

structure Network (Q E : Type) where
  root : Q
  nodes : Cover Q
  events : Cover E
  edge : Q → E → Q → Bool

def graph (d : Network Q E) : Graph Q E := ⟨d.root,fun q e r => d.edge q e r = true⟩

def adj (d : Network Q E) (q : Q) : List Q :=
  d.nodes.items.filter fun r => d.events.items.any fun e => d.edge q e r

variable {d : Network Q E}

theorem related : r ∈ adj d q ↔ ∃ e, (graph d).arc q e r := by
  simp only [adj,List.mem_filter,List.any_eq_true,graph]
  exact ⟨fun h => let ⟨e,_,t⟩ := h.2; ⟨e,t⟩,
    fun ⟨e,t⟩ => ⟨d.nodes.full _,e,d.events.full _,t⟩⟩

theorem visited [BEq Q] [LawfulBEq Q] :
    q ∈ search d.nodes (adj d) d.root ↔ Live (graph d) q := by
  rw [searched]
  constructor
  · intro h
    induction h with
    | start => exact initial _
    | more _ z ih =>
      obtain ⟨e,h⟩ := related.mp z
      exact ih.step h
  rintro ⟨u,x⟩
  induction x with
  | nil => exact .start
  | step _ h ih => exact .more ih (related.mpr ⟨_,h⟩)

theorem every {X : Type} {c : Cover X} {test : X → Bool} :
    c.items.all test = true ↔ ∀ x, test x = true := by
  rw [List.all_eq_true]
  exact ⟨fun h x => h x (c.full x),fun h x _ => h x⟩

variable [BEq S] [LawfulBEq S] [BEq V] [LawfulBEq V]
  {states : Cover S} {letters : Cover A}

def pass (M : World S A V) (d : Network Q E) (P : Labels E A V) (row : Q → S)
    (states : Cover S) (letters : Cover A) (b : A) (v : V) (q : Q) : Bool :=
  let t := M.next (row q) b
  M.answer (row q) b == v &&
    d.events.items.all fun e => d.nodes.items.all fun r =>
      !(d.edge q e r) || (M.answer t (P.op e) == P.emit e &&
        equivalent M states letters (M.next t (P.op e)) (M.next (row r) b))

theorem passes :
    pass M d P row states letters b v q = true ↔ Good M (graph d) P row b v q := by
  simp only [pass,Good,graph,Bool.and_eq_true,beq_iff_eq,every,Bool.or_eq_true,
    equivalent_iff]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,fun e r t => ?_⟩
    exact (k e r).resolve_left (by simp [t])
  rintro ⟨h,k⟩
  refine ⟨h,fun e r => ?_⟩
  cases t : d.edge q e r
  · exact .inl rfl
  exact .inr (k _ _ t)

variable [BEq Q] [LawfulBEq Q] {tokens : Cover T} {seen : Q → T → Bool}
  {request : T → Bool}

def meaning (u : T → Bool) : Bag T := fun t => u t = true

def accepted (tokens : Cover T) (seen : Q → T → Bool) (d : Network Q E)
    (test : Q → Bool) (request : T → Bool) : Bool :=
  (search d.nodes (adj d) d.root).all fun q =>
    test q || tokens.items.any fun t => request t && !(seen q t)

theorem acceptedIff {test : Q → Bool} :
    accepted tokens seen d test request = true ↔
    wins (missing (graph d) (meaning test) (fun q => meaning (seen q))) (meaning request) := by
  simp only [accepted,List.all_eq_true,visited,Bool.or_eq_true,List.any_eq_true,
    Bool.and_eq_true]
  constructor
  · intro h i
    obtain ⟨t,_,k,v⟩ := (h i.val i.property.1).resolve_left i.property.2
    exact ⟨t,by simpa [missing,meaning] using v,k⟩
  intro h q l
  by_cases p : test q = true
  · exact .inl p
  obtain ⟨t,v,k⟩ := h ⟨q,l,p⟩
  exact .inr ⟨t,tokens.full t,k,by simpa [missing,meaning] using v⟩

theorem compileWait (m : Model M s (graph d) P row)
    (h : Grows (graph d) (fun q => meaning (seen q))) :
    accepted tokens seen d (pass M d P row states letters b v) request = true ↔
    Contract M s (insert (graph d) (waitFor (fun q => meaning (seen q)) (meaning request)))
      (attach P b v) := by
  rw [acceptedIff,exactWait m h]
  have eq : meaning (pass M d P row states letters b v) = Good M (graph d) P row b v :=
    funext fun _ => propext passes
  rw [eq]

end Koto.Facet
