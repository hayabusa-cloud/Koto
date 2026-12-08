import Proof.EffectHandler

/-! Successful finite peer actions. A returned value remains available to the
next computation. A Boolean payload and a choice label have distinct kinds. -/
namespace Koto.SessionTrace

inductive Kind where | data | label
  deriving DecidableEq, Repr

inductive Event where
  | output (kind : Kind) (bit : Bool)
  | input (kind : Kind) (bit : Bool)
  | close
  deriving DecidableEq, Repr

def Event.dual : Event → Event
  | .output k b => .input k b
  | .input k b => .output k b
  | .close => .close

abbrev Word := List Event
def dualWord (w : Word) := w.map Event.dual

@[simp] theorem dual_twice (e : Event) : e.dual.dual = e := by cases e <;> rfl
@[simp] theorem dual_word_twice (w : Word) : dualWord (dualWord w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change a.dual.dual :: dualWord (dualWord w) = a :: w
    rw [dual_twice, ih]

inductive Behavior (A : Type) where
  | ret (value : A)
  | output (kind : Kind) (bit : Bool) (next : Behavior A)
  | input (kind : Kind) (yes no : Behavior A)
  | close (next : Behavior A)
  deriving DecidableEq, Repr

def Behavior.bind (p : Behavior A) (k : A → Behavior B) : Behavior B :=
  match p with
  | .ret a => k a
  | .output c b r => .output c b (r.bind k)
  | .input c l r => .input c (l.bind k) (r.bind k)
  | .close r => .close (r.bind k)

inductive Path : Behavior A → Word → A → Prop where
  | ret : Path (.ret a) [] a
  | output : Path p w a → Path (.output c b p) (.output c b :: w) a
  | yes : Path p w a → Path (.input c p q) (.input c true :: w) a
  | no : Path q w a → Path (.input c p q) (.input c false :: w) a
  | close : Path p w a → Path (.close p) (.close :: w) a

theorem Path.append (h : Path p u a) (t : Path (k a) v b) : Path (p.bind k) (u ++ v) b := by
  induction h with
  | ret => exact t
  | output _ ih => exact .output (ih t)
  | yes _ ih => exact .yes (ih t)
  | no _ ih => exact .no (ih t)
  | close _ ih => exact .close (ih t)

theorem bind_path (p : Behavior A) (k : A → Behavior B) (w : Word) (b : B) :
    Path (p.bind k) w b ↔ ∃ u a v, Path p u a ∧ Path (k a) v b ∧ w = u ++ v := by
  constructor
  · intro h
    induction p generalizing w with
    | ret a => exact ⟨[],a,w,.ret,h,rfl⟩
    | output c bit r ih =>
      cases h with
      | output tail =>
        obtain ⟨u,a,v,h₁,h₂,rfl⟩ := ih _ tail
        exact ⟨_,a,v,.output h₁,h₂,rfl⟩
    | input c l r hl hr =>
      cases h with
      | yes tail =>
        obtain ⟨u,a,v,h₁,h₂,rfl⟩ := hl _ tail
        exact ⟨_,a,v,.yes h₁,h₂,rfl⟩
      | no tail =>
        obtain ⟨u,a,v,h₁,h₂,rfl⟩ := hr _ tail
        exact ⟨_,a,v,.no h₁,h₂,rfl⟩
    | close p ih =>
      cases h with
      | close tail =>
        obtain ⟨u,a,v,h₁,h₂,rfl⟩ := ih _ tail
        exact ⟨_,a,v,.close h₁,h₂,rfl⟩
  · rintro ⟨_,_,_,u,v,rfl⟩
    exact u.append v

inductive Choice where | select (left : Bool) | offer
def Answer : Choice → Type
  | .select _ => Unit
  | .offer => Bool

/-- Interpret the session view in the same operation tree as a source
handler. Data use the product's send, receive and close constructors. -/
def Behavior.tree : Behavior A → EffectHandler.Tree Choice Answer A
  | .ret v => .ret v
  | .output .label b r => .ask (.select b) fun _ => r.tree
  | .input .label p q => .ask .offer fun b => bif b then p.tree else q.tree
  | .output .data b r => .act (.send (.bool b)) r.tree
  | .input .data p q => .recv fun b => bif b then p.tree else q.tree
  | .close r => .act .close r.tree

theorem tree_bind (p : Behavior A) (k : A → Behavior B) :
    (p.bind k).tree = p.tree.bind (fun a => (k a).tree) := by
  induction p with
  | ret => rfl
  | output c b r ih => cases c <;> simp_all [Behavior.bind, Behavior.tree, EffectHandler.Tree.bind]
  | input c p q hp hq =>
    cases c <;> simp only [Behavior.bind, Behavior.tree, EffectHandler.Tree.bind]
    all_goals congr 1; funext b; cases b <;> assumption
  | close _ ih => exact congrArg (EffectHandler.Tree.act .close) ih

/-- Each step records the event on the left. An input follows the actual
output of the other role. Close here is a logical observation at both ends. -/
inductive Joint : Behavior A → Behavior B → Word → A → B → Prop where
  | ret : Joint (.ret a) (.ret b) [] a b
  | sendYes : Joint p y w a b → Joint (.output c true p) (.input c y n) (.output c true :: w) a b
  | sendNo : Joint p n w a b → Joint (.output c false p) (.input c y n) (.output c false :: w) a b
  | recvYes : Joint y q w a b → Joint (.input c y n) (.output c true q) (.input c true :: w) a b
  | recvNo : Joint n q w a b → Joint (.input c y n) (.output c false q) (.input c false :: w) a b
  | close : Joint p q w a b → Joint (.close p) (.close q) (.close :: w) a b

theorem joint_paths : Joint p q w a b ↔ Path p w a ∧ Path q (dualWord w) b := by
  constructor
  · intro run
    induction run with
    | ret => exact ⟨.ret,.ret⟩
    | sendYes _ ih => exact ⟨.output ih.1,.yes ih.2⟩
    | sendNo _ ih => exact ⟨.output ih.1,.no ih.2⟩
    | recvYes _ ih => exact ⟨.yes ih.1,.output ih.2⟩
    | recvNo _ ih => exact ⟨.no ih.1,.output ih.2⟩
    | close _ ih => exact ⟨.close ih.1,.close ih.2⟩
  · rintro ⟨left,right⟩
    induction left generalizing q with
    | ret => cases right; exact .ret
    | @output p w a c bit h ih =>
      cases bit <;> cases right
      · exact .sendNo (ih ‹_›)
      · exact .sendYes (ih ‹_›)
    | yes h ih => cases right; exact .recvYes (ih ‹_›)
    | no h ih => cases right; exact .recvNo (ih ‹_›)
    | close h ih => cases right; exact .close (ih ‹_›)

theorem Joint.deterministic (h : Joint p q w a b) (h' : Joint p q v x y) :
    w = v ∧ a = x ∧ b = y := by
  induction h generalizing v x y with
  | ret => cases h'; exact ⟨rfl,rfl,rfl⟩
  | _ _ ih =>
    cases h'
    obtain ⟨rfl,rfl,rfl⟩ := ih ‹_›
    exact ⟨rfl,rfl,rfl⟩

private def prepend (e : Event) (r : Option (Word × A × B)) :=
  r.map fun (w,a,b) => (e :: w,a,b)

/-- Run the two finite peers directly. Each role supplies only its own
closing values when constructing its behavior. -/
def interact : Behavior A → Behavior B → Option (Word × A × B)
  | .ret a, .ret b => some ([],a,b)
  | .output c bit p, .input d yes no =>
    if c = d then prepend (.output c bit) (interact p (bif bit then yes else no)) else none
  | .input c yes no, .output d bit q =>
    if c = d then
      bif bit then prepend (.input c true) (interact yes q) else prepend (.input c false) (interact no q)
    else none
  | .close p, .close q => prepend .close (interact p q)
  | _, _ => none

theorem Joint.interacts (h : Joint p q w a b) : interact p q = some (w,a,b) := by
  induction h <;> simp_all [interact, prepend]

private theorem unprepend {r : Option (Word × A × B)} (h : prepend e r = some (w,a,b)) :
    ∃ v, w = e :: v ∧ r = some (v,a,b) := by
  rcases r with _ | ⟨v,x,y⟩
  · cases h
  · cases h; exact ⟨_,rfl,rfl⟩

theorem interact_sound (p : Behavior A) (q : Behavior B) (h : interact p q = some (w,a,b)) :
    Joint p q w a b := by
  induction p generalizing q w with
  | ret v => cases q <;> simp [interact] at h; rcases h with ⟨rfl,rfl,rfl⟩; exact .ret
  | output c bit p ih =>
    cases q <;> simp only [interact] at h <;> try contradiction
    split at h <;> try contradiction
    next eq =>
      subst eq
      obtain ⟨v,rfl,next⟩ := unprepend h
      cases bit <;> first | exact .sendNo (ih _ next) | exact .sendYes (ih _ next)
  | input c yes no hy hn =>
    cases q <;> simp only [interact] at h <;> try contradiction
    split at h <;> try contradiction
    next eq =>
      subst eq
      rename_i bit tail
      cases bit
      · obtain ⟨v,rfl,next⟩ := unprepend h
        exact .recvNo (hn _ next)
      · obtain ⟨v,rfl,next⟩ := unprepend h
        exact .recvYes (hy _ next)
  | close p ih =>
    cases q <;> simp only [interact] at h <;> try contradiction
    obtain ⟨v,rfl,next⟩ := unprepend h
    exact .close (ih _ next)

theorem interact_exact (p : Behavior A) (q : Behavior B) :
    interact p q = some (w,a,b) ↔ Path p w a ∧ Path q (dualWord w) b :=
  ⟨fun h => joint_paths.mp (interact_sound p q h), fun h => (joint_paths.mpr h).interacts⟩

/-- A cut answer can include a residual state when it is visible to the
continuation. An admissible probe must be able to observe what it tests. -/
abbrev Family (A L : Type) := A → List L → Prop

def Joined (p k : Family A L) (w : List L) : Prop :=
  ∃ a u v, p a u ∧ k a v ∧ w = u ++ v

def Independent (p k : Family A L) (w : List L) : Prop :=
  ∃ a b u v, p a u ∧ (∃ z, p b z) ∧ k b v ∧ w = u ++ v

def Rectangular (p : Family A L) : Prop :=
  ∀ a b u v, p a u → p b v → p b u

theorem observed_cut (p : Behavior A) (k : A → Behavior B) :
    Path (p.bind k) w b ↔ Joined (fun a u => Path p u a) (fun a v => Path (k a) v b) w := by
  rw [bind_path]
  constructor
  · rintro ⟨u,a,v,h,t,eq⟩; exact ⟨a,u,v,h,t,eq⟩
  · rintro ⟨a,u,v,h,t,eq⟩; exact ⟨u,a,v,h,t,eq⟩

def probe (mark : A → L) : Family A L := fun a w => w = [mark a]

def CanTest (allowed : Family A L → Prop) : Prop :=
  ∀ a, ∃ mark : A → L, allowed (probe mark) ∧ ∀ b, mark b = mark a → b = a

theorem read_result (p : Family A L) (a : A) (mark : A → L)
    (separate : ∀ b, mark b = mark a → b = a) (w : List L) :
    Joined p (probe mark) (w ++ [mark a]) ↔ p a w := by
  constructor
  · rintro ⟨b,u,v,member,test,eq⟩
    have suffix : v = [mark b] := test
    rw [suffix] at eq
    have ends := congrArg List.reverse eq
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.cons.injEq] at ends
    cases List.reverse_inj.mp ends.2
    cases separate b ends.1.symm
    exact member
  · exact fun h => ⟨a,w,[mark a],h,rfl,rfl⟩

theorem binary_tests [DecidableEq A] {allowed : Family A L → Prop} (hit miss : L)
    (diff : hit ≠ miss) (admit : ∀ a : A, allowed (probe fun b => if b = a then hit else miss)) :
    CanTest allowed := by
  intro a
  refine ⟨_,admit a,?_⟩
  intro b eq
  by_cases h : b = a
  · exact h
  · simp [h, Ne.symm diff] at eq

theorem continuation_equivalence {allowed : Family A L → Prop} (tests : CanTest allowed)
    (p q : Family A L) :
    (∀ k, allowed k → ∀ w, Joined p k w ↔ Joined q k w) ↔ ∀ a u, p a u ↔ q a u := by
  constructor
  · intro same a u
    obtain ⟨mark,ok,sep⟩ := tests a
    exact (read_result p a mark sep u).symm.trans <|
      (same (probe mark) ok (u ++ [mark a])).trans (read_result q a mark sep u)
  · intro same k _ w
    constructor <;> rintro ⟨a,u,v,h,t,eq⟩
    · exact ⟨a,u,v,(same a u).mp h,t,eq⟩
    · exact ⟨a,u,v,(same a u).mpr h,t,eq⟩

theorem independent_iff {allowed : Family A L → Prop} (tests : CanTest allowed) (p : Family A L) :
    (∀ k, allowed k → ∀ w, Independent p k w ↔ Joined p k w) ↔ Rectangular p := by
  constructor
  · intro exactFor a b u z ha hb
    obtain ⟨mark,ok,sep⟩ := tests b
    apply (read_result p b mark sep u).mp
    apply (exactFor (probe mark) ok (u ++ [mark b])).mp
    exact ⟨a,b,u,[mark b],ha,⟨z,hb⟩,rfl,rfl⟩
  · intro rect k _ w
    constructor
    · rintro ⟨a,b,u,v,ha,⟨z,hb⟩,tail,eq⟩
      exact ⟨b,u,v,rect a b u z ha hb,tail,eq⟩
    · rintro ⟨a,u,v,h,tail,eq⟩
      exact ⟨a,a,u,v,h,⟨u,h⟩,tail,eq⟩

end Koto.SessionTrace
