import Proof.KernelSubstitution

/-! Searching for a delimiter depends only on the code and operation.
    Inverting a derivation at the resulting cut recovers the stored
    context's type, including its state before and after resumption. -/
namespace Koto.Kernel
open Sequence (State Action)
variable {V : Type} {I : Interface V} {P : Program V}

inductive Frame (V : Type) where
  | bind (tail : Term V)
  | handler (name : Nat)

abbrev Stack (V : Type) := List (Frame V)

/-- Outermost frame first. The nearest matching delimiter is last to
    surround the captured code and first to be reinstated on the stack. -/
def plug : Stack V → Term V → Term V
  | [], p => p
  | .bind k :: ks, p => .bind (plug ks p) k
  | .handler h :: ks, p => .handle h (plug ks p)

def capture (m : Depth) (h : Nat) (ks : Stack V) : Stack V :=
  m.select ks (.handler h :: ks)

/-- The continuation is available only at a resume leaf. The prelude,
    branches' tests and suffixes have no reference to it. -/
def Clause.fill (ks : Stack V) : Clause V → Term V
  | .stop p => p
  | .resume a q => .bind (plug ks (.ret a)) q
  | .bind p q => .bind p (q.fill ks)
  | .branch test a p q => .branch test a (p.fill ks) (q.fill ks)

inductive Exposed (P : Program V) : Term V → Op → V → Stack V → Prop where
  | perform : a.read = some v → Exposed P (.perform o a) o v []
  | bind : Exposed P p o v ks → Exposed P (.bind p q) o v (.bind q :: ks)
  | forward : Exposed P p o v ks → (P.handler h).lookup o = none →
      Exposed P (.handle h p) o v (.handler h :: ks)

theorem Exposed.unique (a : Exposed P p o v ks) (b : Exposed P p op w fs) :
    o = op ∧ v = w ∧ ks = fs := by
  induction a generalizing op w fs with
  | perform x =>
    cases b with
    | perform y => exact ⟨rfl,Option.some.inj (x.symm.trans y),rfl⟩
  | bind _ ih =>
    cases b with
    | bind seen =>
      obtain ⟨rfl,rfl,rfl⟩ := ih seen
      exact ⟨rfl,rfl,rfl⟩
  | forward _ _ ih =>
    cases b with
    | forward seen _ =>
      obtain ⟨rfl,rfl,rfl⟩ := ih seen
      exact ⟨rfl,rfl,rfl⟩

/-- An open hole. This tests even an uninhabited type by putting a
    variable in Γ. Quantifying only over concrete answers loses that test. -/
def Hole (I : Interface V) (ks : Stack V) (input : SortOf V) (s : State) (Z : Port V) :=
  ∀ Γ a, Has Γ a input → Typed I Γ Z.effects s (plug ks (.ret a)) Z.result Z.finish

theorem Hole.formal (k : Hole I ks A s Z) :
    Typed I [A] Z.effects s (plug ks (.ret (.var 0))) Z.result Z.finish :=
  k _ _ (.var rfl)

theorem Hole.weaken {Z : Port V} (k : Hole I ks A s Z) (sub : Sub Z.effects d) :
    Hole I ks A s { Z with effects := d } := fun Γ a h => (k Γ a h).weaken sub

theorem Exposed.cut (checked : CheckedFor I P body) (occ : Exposed P p o v ks)
    (typed : Typed I [] d s p A t) :
    I.input o v ∧ d o s ∧ Hole I ks (I.answer o) s ⟨d,A,t⟩ := by
  induction occ generalizing d s A t with
  | perform read =>
    cases typed with
    | perform h row => exact ⟨h.read read,row,fun _ _ a => .ret a⟩
  | bind _ ih =>
    cases typed with
    | bind m n =>
      obtain ⟨arg,row,hole⟩ := ih m
      exact ⟨arg,row,fun Γ a ty => .bind (hole Γ a ty) (n.append Γ)⟩
  | @forward _ _ _ _ h _ pass ih =>
    cases typed with
    | handle m sub =>
      obtain ⟨arg,row,hole⟩ := ih m
      exact ⟨arg,sub _ _ ((checked.handler h).forward _ _ row pass),
        fun Γ a ty => .handle (hole Γ a ty) sub⟩

theorem captured {h : Nat} {m : Depth}
    (hole : Hole I ks A s (I.region h).inside)
    (forward : m = .shallow → Sub (I.region h).inside.effects (I.region h).outside.effects) :
    Hole I (capture m h ks) A s
      {m.select (I.region h).inside (I.region h).outside with effects := (I.region h).outside.effects} := by
  cases m with
  | shallow => exact hole.weaken (forward rfl)
  | deep => exact fun Γ a ty => .handle (hole Γ a ty) (.refl _)

theorem Arm.fill (arm : Arm I A s Z B Γ u c)
    (hole : Hole I ks A s {Z with effects := B.effects}) :
    Typed I Γ B.effects u (c.fill ks) B.result B.finish := by
  induction arm with
  | stop _ p => exact p
  | resume a q => exact .bind (hole _ _ a) q
  | bind p _ ih => exact .bind p ih
  | branch a _ _ ih jh => exact .branch a ih jh

theorem intercept (checked : CheckedFor I P body)
    (typed : Typed I [] d s (.handle h p) B t) (occ : Exposed P p o v ks)
    (found : (P.handler h).lookup o = some (m,c)) :
    Typed I [] d s ((c.sub (single v)).fill (capture m h ks)) B t := by
  cases typed with
  | handle body ext =>
    obtain ⟨arg,row,hole⟩ := occ.cut checked body
    obtain ⟨pass,arm⟩ := (checked.handler h).cuts o s m c row found
    exact ((arm.sub (assign_single arg)).fill (captured (h := h) hole pass)).weaken ext

end Koto.Kernel
