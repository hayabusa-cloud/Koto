import MastTree

/-! A fork can reconstruct both child replies from just their reports
and the parent's return, without ever recovering a private input. -/
namespace Koto.MastJoin
open MastTree MastCut

variable {X E Y O U D Z W L M R N : Type}

theorem tip {f : Task X E Y O} {u : X → U} (x₀ : X) (e₀ : E)
    (h : Fits f u D) : Possible (.tip X Y U D) f u := by
  obtain ⟨d,ok⟩ := (synth _ _).mp h.2
  obtain ⟨g,r⟩ := factor (fun p : X × E => (p.1,d (u p.1) p.2))
    (fun p => f.here p.1 p.2) (x₀,e₀) (by
      rintro ⟨x,e⟩ ⟨y,a⟩ eq
      obtain ⟨rfl,t⟩ := Prod.mk.inj eq
      exact ok _ _ _ t)
  exact ⟨fun x b => g (x,b),.tip _ _,h.1,d,fun x e => r (x,e)⟩

variable (f : Task (X × Z) E (Y × W) O) (u : X × Z → U)
  (a : X → L) (b : Z → R)
  (l : Out (left f u) a) (r : Out (right f u) b)

include l r in
theorem merge (x₀ : X) (z₀ : Z) (e₀ : E) :
    ∃ g : L → R → U, up a b g = u := by
  obtain ⟨m,h⟩ := factor (fun p : X × Z => (a p.1,b p.2)) u (x₀,z₀) (by
    rintro ⟨x,z⟩ ⟨y,w⟩ eq
    obtain ⟨e,t⟩ := Prod.mk.inj eq
    exact (Prod.mk.inj (congrFun (l x y e) (z,e₀))).1.trans
      (Prod.mk.inj (congrFun (r z w t) (y,e₀))).1)
  exact ⟨fun i j => m (i,j),funext h⟩

def key (d : U → E → D) (v : (X × Z) × E) :=
  (a v.1.1,b v.1.2,d (u v.1) v.2)

include l r in
theorem splice (d : U → E → D) (ok : In f u d) (x y : X) (z w : Z) (e t : E)
    (h : key u a b d ((x,z),e) = key u a b d ((y,w),t)) :
    (f.here (x,w) t).1 = (f.here (x,z) e).1 ∧
    (f.here (y,z) t).2 = (f.here (x,z) e).2 := by
  obtain ⟨ax,rest⟩ := Prod.mk.inj h
  obtain ⟨bz,word⟩ := Prod.mk.inj rest
  have l' := Prod.mk.inj (congrFun (l x y ax) (z,t))
  have r' := Prod.mk.inj (congrFun (r z w bz) (x,t))
  have same : u (x,z) = u (y,w) := l'.1.trans (Prod.mk.inj (congrFun (r z w bz) (y,t))).1
  have k := ok (x,z) e t (word.trans (congrArg (fun i => d i t) same.symm))
  exact ⟨r'.2.symm.trans (congrArg Prod.fst k.symm),l'.2.symm.trans (congrArg Prod.snd k.symm)⟩

theorem dispatch (x₀ : X) (z₀ : Z) (e₀ : E) (ok : Fits f u D)
    {p : X → M → Y} {q : Z → N → W}
    (hl : Meets (left f u) a p) (hr : Meets (right f u) b q) :
    ∃ fan : L → R → D → M × N, Meets f u (down a b p q fan) := by
  obtain ⟨lo,ld,pl⟩ := hl
  obtain ⟨ro,rd,pr⟩ := hr
  obtain ⟨d,good⟩ := (synth _ _).mp ok.2
  classical
  let pick (k : L × R × D) :=
    if h : ∃ v, key u a b d v = k then h.choose else ((x₀,z₀),e₀)
  have rep (v) : key u a b d v = key u a b d (pick (key u a b d v)) := by
    have h : ∃ w, key u a b d w = key u a b d v := ⟨v,rfl⟩
    simp only [pick,dite_eq_left h]
    exact h.choose_spec.symm
  let fan := fun i j c =>
    let w := pick (i,j,c)
    (ld i (w.1.2,w.2),rd j (w.1.1,w.2))
  refine ⟨fan,ok.1,d,?_⟩
  rintro ⟨x,z⟩ e
  let v := pick (key u a b d ((x,z),e))
  have swap := splice f u a b lo ro d good x v.1.1 z v.1.2 e v.2 (rep _)
  exact Prod.ext ((pl x (v.1.2,v.2)).trans swap.1) ((pr z (v.1.1,v.2)).trans swap.2)

theorem join {lt : Tree X Y L M} {rt : Tree Z W R N}
    (x₀ : X) (z₀ : Z) (e₀ : E) (ok : Fits f u D)
    (lc : Possible lt (left f u) a) (rc : Possible rt (right f u) b) :
    Possible (.fork U D lt rt) f u := by
  obtain ⟨p,bl,hl⟩ := lc
  obtain ⟨q,br,hr⟩ := rc
  obtain ⟨m,eq⟩ := merge f u a b hl.1 hr.1 x₀ z₀ e₀
  obtain ⟨fan,works⟩ := dispatch f u a b x₀ z₀ e₀ ok hl hr
  exact ⟨_,eq ▸ Built.fork bl br m fan,works⟩

theorem complete {t : Tree X Y U D} {s : Task X E Y O} {rep : X → U}
    (ok : Budget t s rep) (x₀ : X) (e₀ : E) : Possible t s rep := by
  induction ok with
  | tip h => exact tip x₀ e₀ h
  | fork h _ _ il ir =>
    exact join _ _ _ _ x₀.1 x₀.2 e₀ h (il x₀.1 (x₀.2,e₀)) (ir x₀.2 (x₀.1,e₀))

theorem exact (t : Tree X Y U D) (s : Task X E Y O) (rep : X → U)
    (x₀ : X) (e₀ : E) : Possible t s rep ↔ Budget t s rep :=
  ⟨sound,fun h => complete h x₀ e₀⟩

end Koto.MastJoin
