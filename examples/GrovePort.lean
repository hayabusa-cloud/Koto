import Init

/-! A bid travels up, a command comes back. Only the root sees the late request.
The type of a body records exactly which data its local computations can use. -/
namespace Koto.Grove

structure Port (X Y U D : Type) where
  ask : X → U
  Body : Type
  play : Body → X → D → Y

variable {X Z Y T U D A B C F Q : Type}

def leaf (a : X → U) (Y D : Type) : Port X Y U D :=
  ⟨a, X → D → Y, fun k => k⟩

def join (l : Port X Y A B) (r : Port Z T C F) (u : A → C → U) (D : Type) :
    Port (X × Z) (Y × T) U D where
  ask w := u (l.ask w.1) (r.ask w.2)
  Body := l.Body × r.Body × (A → C → D → B × F)
  play k w d :=
    let v := k.2.2 (l.ask w.1) (r.ask w.2) d
    (l.play k.1 w.1 v.1, r.play k.2.1 w.2 v.2)

structure Plan (p : Port X Y U D) (Q : Type) where
  reply : U → Q → D
  body : p.Body

variable {p : Port X Y U D} {l : Port X Y A B} {r : Port Z T C F}
  {u : A → C → U} {g : Q → X → Y} {h : Q → X × Z → Y × T}

def Works (g : Q → X → Y) (k : Plan p Q) :=
  ∀ q x, p.play k.body x (k.reply (p.ask x) q) = g q x

def Can (p : Port X Y U D) (g : Q → X → Y) := ∃ k : Plan p Q, Works g k

def Enough (a : X → U) (g : Q → X → Y) (e : U → Q → D) :=
  ∀ x q t, e (a x) q = e (a x) t → g q x = g t x

def Capacity (a : X → U) (g : Q → X → Y) (D : Type) :=
  ∃ e : U → Q → D, Enough a g e

theorem needed {k : Plan p Q} (ok : Works g k) : Enough p.ask g k.reply := by
  intro x q t eq
  rw [← ok q x, ← ok t x, eq]

def west (h : Q → X × Z → Y × T) (q : Q × Z) (x : X) := (h q.1 (x,q.2)).1
def east (h : Q → X × Z → Y × T) (q : Q × X) (z : Z) := (h q.1 (q.2,z)).2

def Cross (a : X → A) (c : Z → C) (h : Q → X × Z → Y × T) :=
  (∀ q x z z', c z = c z' → (h q (x,z)).1 = (h q (x,z')).1) ∧
  (∀ q z x x', a x = a x' → (h q (x,z)).2 = (h q (x',z)).2)

theorem split {k : Plan (join l r u D) Q} (ok : Works h k) :
    Cross l.ask r.ask h ∧ Can l (west h) ∧ Can r (east h) := by
  let both := fun a c q => k.body.2.2 a c (k.reply (u a c) q)
  have w : ∀ q x z, l.play k.body.1 x (both (l.ask x) (r.ask z) q).1 = (h q (x,z)).1 :=
    fun q x z => congrArg Prod.fst (ok q (x,z))
  have e : ∀ q x z, r.play k.body.2.1 z (both (l.ask x) (r.ask z) q).2 = (h q (x,z)).2 :=
    fun q x z => congrArg Prod.snd (ok q (x,z))
  refine ⟨⟨?_, ?_⟩, ⟨⟨fun a q => (both a (r.ask q.2) q.1).1, k.body.1⟩,
    fun q x => w q.1 x q.2⟩, ⟨⟨fun c q => (both (l.ask q.2) c q.1).2, k.body.2.1⟩,
    fun q z => e q.1 q.2 z⟩⟩
  · intro q x z t eq
    rw [← w, ← w, eq]
  · intro q z x t eq
    rw [← e, ← e, eq]

/-- A section is needed only on the image. Unreachable rows are unrestricted. -/
def Section {I K : Type} (key : I → K) (find : K → Option I) :=
  ∀ i, ∃ j, find (key i) = some j ∧ key j = key i

theorem sectionExists {I K : Type} (key : I → K) : ∃ f, Section key f := by
  classical
  refine ⟨fun k => if h : ∃ i, key i = k then some h.choose else none, fun i => ?_⟩
  have h : ∃ j, key j = key i := ⟨i,rfl⟩
  exact ⟨_, dite_eq_left h, h.choose_spec⟩

def terminal (a : X → U) (g : Q → X → Y) (e : U → Q → D)
    (find : X × D → Option (Q × X)) (fallback : Y) : Plan (leaf a Y D) Q :=
  ⟨e, fun x d => match find (x,d) with
    | none => fallback
    | some i => g i.1 x⟩

theorem terminalOK {a : X → U} {e : U → Q → D} {find : X × D → Option (Q × X)}
    {y : Y} (ok : Enough a g e)
    (s : Section (fun i : Q × X => (i.2,e (a i.2) i.1)) find) :
    Works g (terminal a g e find y) := by
  intro q x
  obtain ⟨⟨t,z⟩,v,w⟩ := s (q,x)
  change find (x,e (a x) q) = some (t,z) at v
  change (z,e (a z) t) = (x,e (a x) q) at w
  obtain ⟨rfl,d⟩ := Prod.mk.inj w
  simp only [terminal,leaf,v]
  exact ok _ _ _ d

def key (l : Port X Y A B) (r : Port Z T C F) (u : A → C → U)
    (e : U → Q → D) (i : Q × X × Z) :=
  (l.ask i.2.1, r.ask i.2.2, e (u (l.ask i.2.1) (r.ask i.2.2)) i.1)

def link (u : A → C → U) (e : U → Q → D) (k : Plan l (Q × Z)) (m : Plan r (Q × X))
    (find : A × C × D → Option (Q × X × Z)) (fallback : B × F) :
    Plan (join l r u D) Q :=
  ⟨e, k.body, m.body, fun a c d => match find (a,c,d) with
    | none => fallback
    | some (q,x,z) => (k.reply a (q,z),m.reply c (q,x))⟩

/-- Link arbitrary correct child implementations. The selected representative
may differ in all three coordinates from the history being executed. -/
theorem linkOK {e : U → Q → D} {k : Plan l (Q × Z)} {m : Plan r (Q × X)}
    {find : A × C × D → Option (Q × X × Z)} {v : B × F}
    (ok : Enough (join l r u D).ask h e) (compatible : Cross l.ask r.ask h)
    (wk : Works (west h) k) (em : Works (east h) m) (s : Section (key l r u e) find) :
    Works h (link u e k m find v) := by
  rintro q ⟨x,z⟩
  obtain ⟨⟨t,y,w⟩,f,eq⟩ := s (q,x,z)
  simp only [key] at f eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  obtain ⟨c,d⟩ := Prod.mk.inj b
  rw [a,c] at d
  have same := ok (x,z) t q d
  simp only [join,link,f]
  rw [← same]
  exact Prod.ext ((wk (t,w) x).trans (compatible.1 t x w z c))
    ((em (t,y) z).trans (compatible.2 t z y x a))

theorem leafLaw [Inhabited Y] {a : X → U} :
    Can (leaf a Y D) g ↔ Capacity a g D := by
  constructor
  · rintro ⟨k,w⟩
    exact ⟨k.reply, needed w⟩
  rintro ⟨e,w⟩
  obtain ⟨f,s⟩ := sectionExists (fun i : Q × X => (i.2,e (a i.2) i.1))
  exact ⟨terminal a g e f default, terminalOK w s⟩

theorem cut [Inhabited B] [Inhabited F] :
    Can (join l r u D) h ↔ Capacity (join l r u D).ask h D ∧ Cross l.ask r.ask h ∧
      Can l (west h) ∧ Can r (east h) := by
  constructor
  · rintro ⟨k,w⟩
    exact ⟨⟨k.reply, needed w⟩,split w⟩
  rintro ⟨⟨e,w⟩,c,⟨k,a⟩,⟨m,b⟩⟩
  obtain ⟨f,s⟩ := sectionExists (key l r u e)
  exact ⟨link u e k m f default, linkOK w c a b s⟩

end Koto.Grove
