import LoomMachine

/-! Open substitution. The context can pin visible outputs or observe
functions of finitely many shared cells, including cells already sent. -/
namespace Koto.Loom

open Chain Network

variable {I E W D E' W' D' J V : Type}

structure Open (I J V E W D : Type) where
  net : Network I E W D
  see : Code E W D → J → V
  finite : ∀ j v, Local (fun c => see c j = v)

namespace Open

variable (a : Open I J V E W D) (b : Open I J V E' W' D')

def joins (env : (J → V) → Family I → Prop) :=
  ∃ c s, a.net.Legal c ∧ sub s (a.net.service c) ∧ env (a.see c) s

def probes (l : List I) (k : List J) (v : J → V) :=
  ∃ c, a.net.Legal c ∧ sub (members l) (a.net.service c) ∧ ∀ j ∈ k, a.see c j = v j

def sim :=
  ∀ c, a.net.Legal c → ∃ d, b.net.Legal d ∧ sub (a.net.service c) (b.net.service d) ∧
    b.see d = a.see c

theorem transport : a.sim b ↔ ∀ env, a.joins env → b.joins env := by
  constructor
  · rintro h env ⟨c,s,g,u,w⟩
    obtain ⟨d,k,m,e⟩ := h c g
    exact ⟨d,s,k,trans u m,e.symm ▸ w⟩
  intro h c g
  obtain ⟨d,s,k,m,t,rfl⟩ := h (fun v s => v = a.see c ∧ s = a.net.service c)
    ⟨c,_,g,fun _ x => x,rfl,rfl⟩
  exact ⟨d,k,m,t⟩

def pin (s : Family I) (v : J → V) : Check I E W ⊕ J → Code E W D → Prop
  | .inl r => a.net.test s r
  | .inr j => fun c => a.see c j = v j

theorem assemble (s : Family I) (v : J → V)
    (ok : ∀ l k, sub (members l) s → a.probes l k v) :
    ∃ c, a.net.Legal c ∧ sub s (a.net.service c) ∧ a.see c = v := by
  have f : ∀ r, Local (a.pin s v r) := Sum.rec (a.net.support s) (fun j => a.finite j (v j))
  have sat := compact (a.pin s v) f (fun x => a.net.menu x.1)
    (fun x => ⟨.inl (.value x.1 x.2),fun _ h => h⟩)
  suffices ∃ c, ∀ r, a.pin s v r c by
    obtain ⟨c,g⟩ := this
    obtain ⟨u,t⟩ := (a.net.all_checks s c).mp fun r => g (.inl r)
    exact ⟨c,u,t,funext fun j => g (.inr j)⟩
  apply sat.mpr
  intro rs
  obtain ⟨l,inc,covers⟩ := project s (rs.filterMap Sum.getLeft?)
  obtain ⟨c,g,u,h⟩ := ok l (rs.filterMap Sum.getRight?) inc
  refine ⟨c,?_⟩
  rintro (r|j) m
  · cases r with
    | value e x => exact g.1 e x
    | send e x y => exact g.2.1 e x y
    | fixed q => exact g.2.2 q
    | future i q =>
      exact fun t => u i (covers i q (List.mem_filterMap.mpr ⟨_,m,rfl⟩) t) q
  exact h j (List.mem_filterMap.mpr ⟨_,m,rfl⟩)

/-- All environments, including infinite shared boundaries, are
distinguished by finite simultaneous requests and observations. -/
theorem full : (∀ env, a.joins env → b.joins env) ↔
    ∀ l k v, a.probes l k v → b.probes l k v := by
  rw [← transport]
  constructor
  · rintro h l k v ⟨c,g,m,u⟩
    obtain ⟨d,t,r,e⟩ := h c g
    exact ⟨d,t,trans m r,by rw [e]; exact u⟩
  intro h c g
  apply b.assemble
  intro l k m
  exact h l k _ ⟨c,g,m,fun _ _ => rfl⟩

def expose (n : Network I E W D) (atPort : J → E × W) : Open I J D E W D where
  net := n
  see c j := c (atPort j)
  finite j _ := ⟨[atPort j],fun _ _ h e => (h _ List.mem_cons_self).symm.trans e⟩

end Open
end Koto.Loom
