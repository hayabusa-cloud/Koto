import GroveSynthesis

namespace Koto.Grove
variable {X Y Z T U D A B C F U' D' A' B' C' F' Q R M : Type}
  {p : Port X Y U D} {s : Port X Y U' D'} {t : Port X Y A B}

def Recover (a : X → U) (b : X → A) := ∃ f : A → U, ∀ x, f (b x) = a x

theorem chain {a : X → U} {b : X → A} {c : X → C} (i : Recover a b)
    (j : Recover b c) : Recover a c := by
  obtain ⟨f,w⟩ := i
  obtain ⟨g,v⟩ := j
  exact ⟨f ∘ g,fun x => by simp only [Function.comp_apply,w,v]⟩

def Outside (a : X → U) (r : Q → X → R) := ∃ f : U → Q → R, ∀ q x, f (a x) q = r q x

def Supports (p : Port X Y U D) (r : Q → X → R) (g : Q → X → Y) :=
  Outside p.ask r ∧ Can p g

def Substitute (p : Port X Y U D) (s : Port X Y U' D') :=
  ∀ {Q R : Type} (r : Q → X → R) (g : Q → X → Y), Supports p r g → Supports s r g

/-- One test per local body. It exports the old bid and challenges the new
implementation with every old return symbol, chosen after publication. -/
def Sim (p : Port X Y U D) (s : Port X Y U' D') :=
  Recover p.ask s.ask ∧ ∀ k : p.Body, ∃ j : s.Body, ∃ f : U' → D → D',
    ∀ x d, s.play j x (f (s.ask x) d) = p.play k x d

theorem sound (h : Sim p s) : Substitute p s := by
  obtain ⟨⟨back,w⟩,adapt⟩ := h
  rintro _ _ r g ⟨⟨a,v⟩,k,b⟩
  obtain ⟨j,f,e⟩ := adapt k.body
  refine ⟨⟨fun u => a (back u),fun q x => by simp only [w,v]⟩,
    ⟨⟨fun u q => f u (k.reply (back u) q),j⟩,?_⟩⟩
  intro q x
  exact (e x _).trans (by rw [w,b])

theorem complete [Nonempty p.Body] [Inhabited D] (h : Substitute p s) : Sim p s := by
  have test (k : p.Body) : Supports s (fun _ : D => p.ask) (fun d x => p.play k x d) :=
    h _ _ ⟨⟨fun u _ => u,fun _ _ => rfl⟩, ⟨⟨fun _ d => d,k⟩,fun _ _ => rfl⟩⟩
  constructor
  · obtain ⟨k⟩ := ‹Nonempty p.Body›
    obtain ⟨f,w⟩ := (test k).1
    exact ⟨fun u => f u default,w default⟩
  intro k
  obtain ⟨m,b⟩ := (test k).2
  exact ⟨m.body,m.reply,fun x d => b d x⟩

theorem full [Nonempty p.Body] [Inhabited D] : Substitute p s ↔ Sim p s :=
  ⟨complete,sound⟩

theorem trans (i : Sim p s) (j : Sim s t) : Sim p t := by
  refine ⟨chain i.1 j.1,fun k => ?_⟩
  obtain ⟨b,f,v⟩ := i.2 k
  obtain ⟨c,g,w⟩ := j.2 b
  obtain ⟨a,h⟩ := j.1
  exact ⟨c,fun u d => g u (f (a u) d),fun x d => by rw [w,h,v]⟩

variable {l : Port X Y A B} {l' : Port X Y A' B'} {r : Port Z T C F}
  {r' : Port Z T C' F'}

theorem congruent (i : Sim l l') (j : Sim r r') (u : A → C → U) (D : Type) :
    ∃ v : A' → C' → U, Sim (join l r u D) (join l' r' v D) := by
  obtain ⟨a,h⟩ := i.1
  obtain ⟨c,w⟩ := j.1
  refine ⟨fun x z => u (a x) (c z),⟨id,fun x => ?_⟩,fun k => ?_⟩
  · simp only [join,id,h,w]
  obtain ⟨b,f,e⟩ := i.2 k.1
  obtain ⟨d,g,y⟩ := j.2 k.2.1
  refine ⟨⟨b,d,fun x z t =>
    let both := k.2.2 (a x) (c z) t
    (f x both.1,g z both.2)⟩,fun _ m => m,fun x m => ?_⟩
  simp only [join,h,w,e,y]

/-- A coordinator must reconstruct the new bid from the retained record.
The leaf states used by play are still available inside the subtree. -/
def Live (p : Port X Y U D) (s : Port X Y U' D') (record : X → M) :=
  Recover s.ask record ∧ Substitute p s

theorem handoff [Nonempty p.Body] [Inhabited D] {record : X → M} :
    Live p s record ↔ Recover s.ask record ∧ Sim p s := by rw [Live,full]

theorem frozen [Nonempty p.Body] [Inhabited D] (h : Live p s p.ask) (x y : X) :
    p.ask x = p.ask y ↔ s.ask x = s.ask y := by
  obtain ⟨⟨f,w⟩,⟨g,v⟩,_⟩ := handoff.mp h
  constructor
  · intro e
    rw [← w x,← w y,e]
  · intro e
    rw [← v x,← v y,e]

theorem retained (i : Sim p s) (j : Sim s t) {m : X → M}
    (r : Recover t.ask m) : Live p t m := ⟨r,sound (trans i j)⟩

/-- A refined bid is always safe before publication if the old response
mechanism is kept. After retirement the distinction may have been lost. -/
def disclose (p : Port X Y U D) (extra : X → M) : Port X Y (U × M) D :=
  ⟨fun x => (p.ask x,extra x),p.Body,p.play⟩

theorem strict [Nonempty p.Body] [Inhabited D] {extra : X → M} {x y : X}
    (same : p.ask x = p.ask y) (diff : extra x ≠ extra y) :
    Substitute p (disclose p extra) ∧ ¬Live p (disclose p extra) p.ask := by
  refine ⟨sound ⟨⟨Prod.fst,fun _ => rfl⟩,fun k => ⟨k,fun _ d => d,fun _ _ => rfl⟩⟩,
    fun h => diff ?_⟩
  exact congrArg Prod.snd ((frozen h x y).mp same)

end Koto.Grove
