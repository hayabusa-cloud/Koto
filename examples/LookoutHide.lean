import LookoutLanguage

/-! Forgetting a visible choice. Ordinary instance optimality can survive
even as simultaneous optimality disappears. All other bits are arbitrary. -/
namespace Koto.Lookout

variable {W I R Y Z : Type} {P B : W → Prop} {a : W → I → R} {f : W → Y}
  {w v : W} {i : I} {xs ys : List I}

def mux (s l r : I) (u : Bits I) := if u s then u r else u l

def twoReads (s l r : I) : Machine I Bool Bool where
  State := Option (I ⊕ Bool)
  start := none
  step
    | none => .ask s fun b => some (.inl (if b then r else l))
    | some (.inl i) => .ask i fun b => some (.inr b)
    | some (.inr b) => .done b

theorem two (s l r : I) (u : Bits I) :
    Run (twoReads s l r) u (twoReads s l r).start [s,if u s then r else l] (mux s l r u) := by
  refine .ask (k:=fun b => some (Sum.inl (if b then r else l))) rfl ?_
  refine .ask (k:=fun b => some (Sum.inr b)) rfl (.done ?_)
  cases h : u s <;> simp [twoReads,mux,h]

variable {s l r : I}

theorem noOne (sl : s ≠ l) (sr : s ≠ r) (lr : l ≠ r) (u : Bits I) (j : I) :
    ¬ Cert (fun _ => True) (fun t => t) (mux s l r) u [j] := by
  classical
  intro c
  let y := mux s l r u
  have change (b : Bool) (h : j = s → b = u j) (d : (if b then r else l) ≠ j) : False := by
    let v (t : I) := if t = s then b else if t = j then u j else !y
    have e := c v trivial (by
      intro t m
      obtain rfl := List.mem_singleton.mp m
      change u _ = v _
      unfold v
      split
      next k => exact (h k).symm
      next => simp)
    have bad : mux s l r v = !y := by
      cases b
      · have ne : l ≠ j := d
        simp [mux,v,Ne.symm sl,ne]
      · have ne : r ≠ j := d
        simp [mux,v,Ne.symm sr,ne]
    have t : y = !y := e.trans bad
    simp at t
  by_cases k : j = s
  · exact change (u j) (fun _ => rfl) (by split <;> simp [k,Ne.symm sl,Ne.symm sr])
  by_cases t : j = l
  · exact change true (fun e => (k e).elim) (by simp [t,Ne.symm lr])
  exact change false (fun e => (k e).elim) (by simp [Ne.symm t])

theorem unitOptimal (sl : s ≠ l) (sr : s ≠ r) (lr : l ≠ r) (u : Bits I)
    (m : Machine I Bool Bool) (h : Correct (fun _ => True) (fun t => t) (mux s l r) m)
    (e : Run m u m.start xs (mux s l r u)) : 2 ≤ xs.length := by
  have c := Run.cert (a:=fun t => t) (w:=u) e h
  match xs with
  | [] => exact (noOne sl sr lr u s (c.more (by simp))).elim
  | [j] => exact (noOne sl sr lr u j c).elim
  | _::_::_ => simp

theorem hidden (sl : s ≠ l) (sr : s ≠ r) (lr : l ≠ r) :
    ¬ ∃ m, Best (fun _ => True) (fun t => t) (mux s l r) m := by
  rintro ⟨m,b⟩
  let x : Bits I := fun _ => false
  let y : Bits I := fun _ => true
  have d : mux s l r x ≠ mux s l r y := by simp [mux,x,y]
  obtain ⟨i,n,_⟩ := (least.mp b).separate (fun t => t = x ∨ t = y)
    (fun _ _ => trivial) ⟨x,y,.inl rfl,.inr rfl,d⟩
  have a := n x (.inl rfl) [s,l] (by
    intro t _ h
    have e : false = t s := h _ (by simp)
    have k : false = t l := h _ (by simp)
    simp [mux,x,← e,← k])
  have z := n x (.inl rfl) [l,r] (by
    intro t _ h
    have e : false = t l := h _ (by simp)
    have k : false = t r := h _ (by simp)
    simp [mux,x,← e,← k])
  have c := n y (.inr rfl) [s,r] (by
    intro t _ h
    have e : true = t s := h _ (by simp)
    have k : true = t r := h _ (by simp)
    simp [mux,y,← e,← k])
  simp at a z c
  rcases a with rfl|rfl
  · exact z.elim sl sr
  · exact c.elim (Ne.symm sl) lr

end Koto.Lookout
