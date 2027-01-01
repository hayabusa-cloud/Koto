import Proof.KernelLayout

/-! Derive the observations of an open kernel client from its primitives.
    Values are unrestricted. Resources and the live owner remain in the
    indexed state and never become operands of these operations. -/
namespace Koto.Kernel

structure View (V : Type) where
  test : (V → Bool) → Prop
  unary : (V → V) → Prop
  binary : (V → V → V) → Prop

namespace View
open Relational

variable {V W B : Type} {S T : View V} {R : V → V → Prop}

/-- A one-hole observation. A literal may fill either argument of a binary
    operation. The hole need occur only once, even for clients that copy it. -/
inductive Probe (S : View V) : (V → Bool) → Prop where
  | ask : S.test t → Probe S t
  | map : S.unary f → Probe S t → Probe S (fun x => t (f x))
  | left : S.binary f → (v : V) → Probe S t → Probe S (fun x => t (f x v))
  | right : S.binary f → (v : V) → Probe S t → Probe S (fun x => t (f v x))

def Same (S : View V) (x y : V) := ∀ t, S.Probe t → t x = t y

theorem equivalence (S : View V) : Equivalence S.Same where
  refl _ _ _ := rfl
  symm h t p := (h t p).symm
  trans h k t p := (h t p).trans (k t p)

/-- A primitive contract for an arbitrary proposed representation relation. -/
structure Stable (S : View V) (R : V → V → Prop) : Prop where
  refl : ∀ x, R x x
  test : ∀ {t}, S.test t → ∀ x y, R x y → t x = t y
  unary : ∀ {f}, S.unary f → ∀ x y, R x y → R (f x) (f y)
  binary : ∀ {f}, S.binary f → ∀ x y u v, R x y → R u v → R (f x u) (f y v)

theorem stable (S : View V) : S.Stable S.Same where
  refl := S.equivalence.refl
  test h _ _ r := r _ (.ask h)
  unary h _ _ r _ p := r _ (.map h p)
  binary h _ y u _ r s _ p :=
    (r _ (.left h u p)).trans (s _ (.right h y p))

theorem Stable.le (h : S.Stable R) (r : R x y) : S.Same x y := by
  intro t p
  induction p generalizing x y with
  | ask a => exact h.test a x y r
  | map f _ ih => exact ih (h.unary f _ _ r)
  | left f v _ ih => exact ih (h.binary f _ _ _ _ r (h.refl v))
  | right f v _ ih => exact ih (h.binary f _ _ _ _ (h.refl v) r)

def link (S T : View V) : View V where
  test t := S.test t ∨ T.test t
  unary f := S.unary f ∨ T.unary f
  binary f := S.binary f ∨ T.binary f

theorem link_stable : (S.link T).Stable R ↔ S.Stable R ∧ T.Stable R := by
  constructor
  · intro h
    exact ⟨⟨h.refl, fun a => h.test (.inl a), fun a => h.unary (.inl a),
      fun a => h.binary (.inl a)⟩, ⟨h.refl, fun a => h.test (.inr a),
      fun a => h.unary (.inr a), fun a => h.binary (.inr a)⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨a.refl, fun h => Or.elim h a.test b.test, fun h => Or.elim h a.unary b.unary,
      fun h => Or.elim h a.binary b.binary⟩

/-- An extension preserves exactly the old distinctions iff its primitives
    individually respect the old view. Clients need no further analysis. -/
theorem link_iff : (S.link T).Same = S.Same ↔ T.Stable S.Same := by
  constructor
  · intro e
    have h := (link_stable.mp (S.link T).stable).2
    rwa [e] at h
  · intro ok
    have h := link_stable.mpr ⟨S.stable,ok⟩
    have k := (link_stable.mp (S.link T).stable).1
    exact funext fun _ => funext fun _ => propext ⟨k.le,h.le⟩

/-- A dispatch table, a readout or a gate may use any function of the
    observed values. The proof is local to the function. -/
def Public (S : View V) (f : V → B) := ∀ x y, S.Same x y → f x = f y

def atom (S : View V) : Atom V → Prop
  | .var _ | .lit _ => True
  | .map f a => S.unary f ∧ S.atom a
  | .pair f a b => S.binary f ∧ S.atom a ∧ S.atom b

def arguments (S : View V) : Arguments V → Prop
  | .nil => True
  | .cons a f xs => S.atom a ∧ S.Public f ∧ S.arguments xs

def term (S : View V) : Term V → Prop
  | .ret a | .perform _ a => S.atom a
  | .bind p q => S.term p ∧ S.term q
  | .branch t a p q => S.test t ∧ S.atom a ∧ S.term p ∧ S.term q
  | .handle _ p => S.term p
  | .call f a => S.Public f ∧ S.atom a
  | .runPure _ xs => S.arguments xs
  | .action _ => True

def arm (S : View V) : Clause V → Prop
  | .stop p => S.term p
  | .resume a p => S.atom a ∧ S.term p
  | .bind p q => S.term p ∧ S.arm q
  | .branch t a p q => S.test t ∧ S.atom a ∧ S.arm p ∧ S.arm q

def stack (S : View V) : Stack V → Prop
  | [] => True
  | .bind p :: ks => S.term p ∧ S.stack ks
  | .handler _ :: ks => S.stack ks

structure Admits (S : View V) (P : Program V) : Prop where
  code : ∀ i, S.term (P.code i)
  returns : ∀ h, S.term (P.handler h).onReturn
  cuts : ∀ h o m c, (P.handler h).lookup o = some (m,c) → S.arm c

structure Permits (S : View V) (g : Gate V W) : Prop where
  request : ∀ w o v, S.Public (fun x => g.permits w o x v)
  answer : ∀ w o x, S.Public (g.permits w o x)

theorem atoms (h : S.atom a) : Atoms S.Same a a := by
  induction a with
  | var => exact .var
  | lit => exact .lit (S.stable.refl _)
  | map _ _ ih => exact .map (S.stable.unary h.1) (ih h.2)
  | pair _ _ _ ih jh => exact .pair (S.stable.binary h.1) (ih h.2.1) (jh h.2.2)

theorem operands (h : S.arguments xs) : Operands S.Same xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ _ ih => exact .cons (atoms h.1) h.2.1 (ih h.2.2)

theorem terms (h : S.term p) : Terms S.Same p p := by
  induction p with
  | ret => exact .ret (atoms h)
  | bind _ _ ih jh => exact .bind (ih h.1) (jh h.2)
  | branch _ _ _ _ ih jh =>
    exact .branch (S.stable.test h.1) (atoms h.2.1) (ih h.2.2.1) (jh h.2.2.2)
  | perform => exact .perform (atoms h)
  | handle _ _ ih => exact .handle (ih h)
  | call => exact .call h.1 (atoms h.2)
  | runPure => exact .runPure (operands h)
  | action => exact .action

theorem arms (h : S.arm c) : Arms S.Same c c := by
  induction c with
  | stop => exact .stop (terms h)
  | resume => exact .resume (atoms h.1) (terms h.2)
  | bind _ _ ih => exact .bind (terms h.1) (ih h.2)
  | branch _ _ _ _ ih jh =>
    exact .branch (S.stable.test h.1) (atoms h.2.1) (ih h.2.2.1) (jh h.2.2.2)

theorem frames (h : S.stack ks) : Frames S.Same ks ks := by
  induction ks with
  | nil => exact .nil
  | cons a _ ih =>
    cases a with
    | bind => exact .bind (terms h.1) (ih h.2)
    | handler => exact .handler (ih h)

theorem Admits.programs {P : Program V} (h : S.Admits P) : Programs S.Same P P where
  code i := terms (h.code i)
  returns i := terms (h.returns i)
  cuts i o := by
    cases e : (P.handler i).lookup o with
    | none => exact .none
    | some pair =>
      obtain ⟨m,c⟩ := pair
      exact .some (arms (h.cuts i o m c e))
  pureValue _ := S.stable.refl _
  reply _ _ := S.stable.refl _

theorem Permits.gates {g : Gate V W} (h : S.Permits g) : Gates S.Same g g where
  world := rfl
  answer w o a b x y r s := (h.request w o x a b r).trans (h.answer w o b x y s)

variable {I : Interface V} {P : Program V} {g : Gate V W} {out : V → B}
  {t : Clock W} {h : Installed.Host} {loans : Lifetime.Loans} {A : SortOf V}

/-- Admission is orthogonal to the existing effect, session and resource
    indices. The same judgment applies under any number of binders. -/
structure Client (S : View V) (I : Interface V) (Γ : Context V)
    (s : Sequence.State) (Z : Port V) (p : Term V) : Prop where
  typed : Typed I Γ Z.effects s p Z.result Z.finish
  allowed : S.term p

/-- Open substitution, under an arbitrary admitted stack. Incoming values
    and resume answers may differ wherever the primitives cannot tell. -/
theorem fundamental {x y : Nat → V} (env : S.Admits P) (gate : S.Permits g)
    (body : S.Client I Γ s Z p) (context : S.stack ks)
    (args : ∀ i, S.Same (x i) (y i)) (events : History S.Same ls rs)
    (t : Clock W) (h : Installed.Host) (loans : Lifetime.Loans) :
    Match (Nodes S.Same)
      (execute P g loans ⟨.active (plug ks (p.sub fun i => .lit (x i))),t,h⟩ ls)
      (execute P g loans ⟨.active (plug ks (p.sub fun i => .lit (y i))),t,h⟩ rs) :=
  Relational.fundamental env.programs gate.gates (terms body.allowed)
    (fun i => .lit (args i)) (frames context) events t h loans

/-- Both residuals are safe to continue from the very same clock and owner.
    There is no assumption about the bodies being related or staying safe. -/
theorem sound (env : S.Admits P) (gate : S.Permits g) (readout : S.Public out)
    (code : Guarded word I P) (valid : g.Valid I world) (now : world t.world)
    (physical : Physical slots loans initial s h)
    (body : S.Client I [A] s Z p) (ax : A x) (ay : A y) (same : S.Same x y)
    (events : History S.Same ls rs) :
    let l : Node V W := ⟨.active (p.sub (single x)),t,h⟩
    let r : Node V W := ⟨.active (p.sub (single y)),t,h⟩
    (execute P g loans l ls = none ∧ execute P g loans r rs = none) ∨
    ∃ u v, Run P g loans l ls u ∧ Run P g loans r rs v ∧ Nodes S.Same u v ∧
      Safe I world slots loans initial Z u ∧ Safe I world slots loans initial Z v ∧
      Frontier P g loans Z u ∧ Frontier P g loans Z v ∧ read P out u = read P out v := by
  have left : Safe I world slots loans initial Z ⟨.active (p.sub (single x)),t,h⟩ :=
    ⟨now,s,physical,body.typed.beta ax⟩
  have right : Safe I world slots loans initial Z ⟨.active (p.sub (single y)),t,h⟩ :=
    ⟨now,s,physical,body.typed.beta ay⟩
  have rel := (terms body.allowed).sub (single_env same)
  rcases typed_cut env.programs gate.gates code code valid valid left right
      (.atCut (.active rel)) events with refused | ⟨u,v,l,r,n,a,b,f,k⟩
  · exact .inl refused
  · exact .inr ⟨u,v,l,r,n,a,b,f,k,n.read_eq env.programs readout⟩

theorem label (S : View V) (l : Label V W) : Labels S.Same l l := by
  cases l with
  | silent => exact .silent
  | save => exact .save
  | resume => exact .resume (S.stable.refl _)
  | io => exact .io

theorem history (S : View V) (ls : List (Label V W)) : History S.Same ls ls := by
  induction ls with
  | nil => exact .nil
  | cons l _ ih => exact .cons (S.label l) ih

/-- The same observer and the same schedule on both sides. Only the
    client's primitive admission rules depend on the view. -/
def Contextual (S : View V) (I : Interface V) (A : SortOf V)
    (P : Program V) (g : Gate V W) (out : V → B) (t : Clock W) (h : Installed.Host)
    (slots : Installed.Slots) (loans : Lifetime.Loans) (initial : List Sequence.Resource)
    (x y : Subtype A) :=
  ∀ s Z p, Physical slots loans initial s h → S.Client I [A] s Z p →
    ∀ ls, (execute P g loans ⟨.active (p.sub (single x)),t,h⟩ ls).map (read P out) =
      (execute P g loans ⟨.active (p.sub (single y)),t,h⟩ ls).map (read P out)

/-- A probe is implemented by a typed atom followed by one public branch.
    The atom accumulates the operations in their order of use. -/
private theorem realize {q : V → Bool} (probe : S.Probe q) {a : Atom V} {f : V → V}
    (allowed : S.atom a) (typed : Has [A] a D)
    (value : ∀ x, (a.sub (single x)).read = some (f x)) :
    ∃ b : Atom V, ∃ test E, S.test test ∧ S.atom b ∧ Has [A] b E ∧
      ∀ x, (b.sub (single x)).read.map test = some (q (f x)) := by
  induction probe generalizing a D f with
  | @ask test ok => exact ⟨a,test,D,ok,allowed,typed,by simp [value]⟩
  | @map op _ ok _ ih =>
    exact ih (a := .map op a) (D := fun _ => True) (f := fun x => op (f x))
      ⟨ok,allowed⟩ (.map typed (by simp)) (by simp [Atom.sub,Atom.read,value])
  | @left op _ ok v _ ih =>
    exact ih (a := .pair op a (.lit v)) (D := fun _ => True) (f := fun x => op (f x) v)
      ⟨ok,allowed,trivial⟩ (.pair typed (.lit (A := fun _ => True) trivial) (by simp))
      (by simp [Atom.sub,Atom.read,value])
  | @right op _ ok v _ ih =>
    exact ih (a := .pair op (.lit v) a) (D := fun _ => True) (f := fun x => op v (f x))
      ⟨ok,trivial,allowed⟩ (.pair (.lit (A := fun _ => True) trivial) typed (by simp))
      (by simp [Atom.sub,Atom.read,value])

/-- Every finite probe can actually be observed as a session offer after
    one internal step. The client is fixed before its input is supplied. -/
theorem witness {q : V → Bool} (probe : S.Probe q) (A : SortOf V)
    (uniform : I.reply (.send (.bool true)) = I.reply (.send (.bool false)))
    (rs : List Sequence.Resource) (k : Sequence.Session) (d : Row)
    (P : Program V) (g : Gate V W) (out : V → B)
    (t : Clock W) (h : Installed.Host) (loans : Lifetime.Loans) :
    ∃ p, S.Client I [A] ⟨rs,some (.send .bool k)⟩
        ⟨d,I.reply (.send (.bool false)),⟨rs,some k⟩⟩ p ∧
      ∀ x, (execute P g loans ⟨.active (p.sub (single x)),t,h⟩ [.silent]).map (read P out) =
        some (.offer (.send (.bool (q x))),t,h) := by
  obtain ⟨b,test,E,ok,allow,typed,compute⟩ :=
    realize probe (a := .var 0) (f := id) (A := A) (D := A) trivial (.var rfl) (fun _ => rfl)
  refine ⟨.branch test b (.action (.send (.bool true))) (.action (.send (.bool false))),
    ⟨.branch typed ?_ (.action .send),ok,allow,trivial,trivial⟩,?_⟩
  · change Typed I [A] d _ _ (I.reply (.send (.bool false))) _
    rw [← uniform]
    exact .action .send
  · intro x
    have e := compute x
    cases v : (b.sub (single x)).read with
    | none => simp [v] at e
    | some z =>
      have eq : test z = q x := Option.some.inj (by simpa [v] using e)
      cases bit : q x <;> simp [execute,advance,Term.sub,inspect,v,eq,bit,Relational.read]

/-- Exact characterization for any input sort, provided the common host
    permits entry at one Boolean send and its two replies share a sort.
    The observer of returned values can even be constant. -/
theorem contextual_iff (env : S.Admits P) (gate : S.Permits g)
    (readout : S.Public out) (A : SortOf V) (t : Clock W)
    (uniform : I.reply (.send (.bool true)) = I.reply (.send (.bool false)))
    (entry : Physical slots loans initial ⟨rs,some (.send .bool k)⟩ h) (x y : Subtype A) :
    S.Contextual I A P g out t h slots loans initial x y ↔ S.Same x y := by
  constructor
  · intro indistinguishable q probe
    obtain ⟨p,ok,run⟩ := witness probe A uniform rs k (fun _ _ => False) P g out t h loans
    have eq := indistinguishable _ _ p entry ok [.silent]
    rw [run,run] at eq
    simpa using eq
  · intro same s Z p _ client ls
    exact Relational.adequacy env.programs gate.gates readout (terms client.allowed)
      (single_env same) .nil (S.history ls) t h loans

end View
end Koto.Kernel
