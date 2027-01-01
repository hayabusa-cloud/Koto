import LoomCompact

namespace Koto.Loom

open Chain

/-- A pair a local reader must tell apart using its timely inputs. -/
structure Ask (E W : Type) where
  inputs : List E
  left : W
  right : W

/-- An offer has a public stage and reads only strictly earlier offers.
Raw and hold are equal-view and required equal-release relations. -/
structure Network (I E W D : Type) where
  stage : E → Nat
  past : E → List E
  before : ∀ e a, a ∈ past e → stage a < stage e
  raw : E → W → W → Prop
  hold : E → W → W → Prop
  menu : E → List D
  fixed : Family (Ask E W)
  want : I → Family (Ask E W)

abbrev Code (E W D : Type) := E × W → D
abbrev Profile (I : Type) := Family (Family I)

variable {I E W D : Type}

def Sep (c : Code E W D) (q : Ask E W) :=
  ∃ a ∈ q.inputs, c (a,q.left) ≠ c (a,q.right)

namespace Network

variable (n : Network I E W D)

def Send (e : E) (x y : W) (c : Code E W D) :=
  (n.hold e x y ∨ (n.raw e x y ∧ ∀ a ∈ n.past e, c (a,x) = c (a,y))) →
    c (e,x) = c (e,y)

def Legal (c : Code E W D) :=
  (∀ e x, c (e,x) ∈ n.menu e) ∧ (∀ e x y, n.Send e x y c) ∧ ∀ q, n.fixed q → Sep c q

def service (c : Code E W D) : Family I := fun i => ∀ q, n.want i q → Sep c q

def admits : Profile I := fun s => ∃ c, n.Legal c ∧ sub s (n.service c)

inductive Check (I E W : Type) where
  | value (e : E) (x : W)
  | send (e : E) (x y : W)
  | fixed (q : Ask E W)
  | future (i : I) (q : Ask E W)

def test (s : Family I) : Check I E W → Code E W D → Prop
  | .value e x => fun c => c (e,x) ∈ n.menu e
  | .send e x y => n.Send e x y
  | .fixed q => fun c => n.fixed q → Sep c q
  | .future i q => fun c => s i → n.want i q → Sep c q

def cells (l : List E) (x y : W) := l.map (·,x) ++ l.map (·,y)

theorem agree {l : List E} {x y : W} {f g : Code E W D}
    (h : ∀ a ∈ cells l x y, f a = g a) {e : E} (m : e ∈ l) :
    f (e,x) = g (e,x) ∧ f (e,y) = g (e,y) :=
  ⟨h _ (List.mem_append_left _ (List.mem_map.mpr ⟨e,m,rfl⟩)),
   h _ (List.mem_append_right _ (List.mem_map.mpr ⟨e,m,rfl⟩))⟩

theorem sep_local (q : Ask E W) : Local fun c : Code E W D => Sep c q := by
  refine ⟨cells q.inputs q.left q.right,?_⟩
  rintro f g h ⟨e,m,d⟩
  obtain ⟨l,r⟩ := agree h m
  exact ⟨e,m,fun k => d (l.trans (k.trans r.symm))⟩

theorem support (s : Family I) (r : Check I E W) : Local (n.test s r) := by
  cases r with
  | value e x =>
    refine ⟨[(e,x)],?_⟩
    intro f g a k
    change g (e,x) ∈ n.menu e
    rw [← a (e,x) (by simp)]
    exact k
  | send e x y =>
    refine ⟨cells (e :: n.past e) x y,?_⟩
    intro f g h ok premise
    obtain ⟨l,r⟩ := agree h List.mem_cons_self
    refine l.symm.trans ((ok ?_).trans r)
    rcases premise with k|⟨k,b⟩
    · exact .inl k
    refine .inr ⟨k,?_⟩
    intro a m
    obtain ⟨u,v⟩ := agree h (.tail _ m)
    exact u.trans ((b a m).trans v.symm)
  | fixed q =>
    obtain ⟨l,h⟩ := sep_local (D := D) q
    exact ⟨l,fun f g a k b => h f g a (k b)⟩
  | future i q =>
    obtain ⟨l,h⟩ := sep_local (D := D) q
    exact ⟨l,fun f g a k b d => h f g a (k b d)⟩

theorem all_checks (s : Family I) (c : Code E W D) :
    (∀ r, n.test s r c) ↔ n.Legal c ∧ sub s (n.service c) := by
  constructor
  · intro h
    exact ⟨⟨fun e x => h (.value e x),fun e x y => h (.send e x y),
             fun q => h (.fixed q)⟩,fun i m q => h (.future i q) m⟩
  rintro ⟨⟨a,b,d⟩,h⟩ (_|_|_|_)
  · apply a
  · apply b
  · apply d
  · exact fun m => h _ m _

theorem finite_checks (s : Family I) :
    n.admits s ↔ ∀ l : List (Check I E W), ∃ c, ∀ r ∈ l, n.test s r c := by
  have h := compact (n.test s) (n.support s) (fun x => n.menu x.1)
    (fun x => ⟨.value x.1 x.2,fun _ k => k⟩)
  rw [← h]
  exact exists_congr fun c => (n.all_checks s c).symm

end Network

end Koto.Loom
