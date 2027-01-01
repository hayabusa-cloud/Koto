import Proof.KernelUniform

/-! A client uses ordinary typing and concrete observations. Each change
    replaces a method table. The state at a switch still contains the
    active computation or saved stack from before the switch. -/
namespace Koto.Kernel
open Sequence (Resource)
open Installed (Slots)

variable {V W : Type}

/-- Select the table for each input, including internal steps. -/
def switching (g : Gate V W) (loans : Lifetime.Loans) :
    Node V W → List (Program V × Label V W) → Option (Node V W)
  | m, [] => some m
  | m, (Q,l) :: rest => (advance Q g loans m l).bind fun n => switching g loans n rest

/-- A client can stop at any prefix and read the result, clock and
    owner. The experiment mentions neither a value relation nor a
    simulation. It can use any ordinary well-typed caller. -/
def ClientAgreement (I : Interface V) (P : Program V) (family : Program V → Prop) : Prop :=
  ∀ {W : Type} {g : Gate V W} {ambient : W → Prop}
    {slots : Slots} {loans : Lifetime.Loans} {initial : List Resource} {t : Clock W}
    {Γ s p σ h before m} {Z : Port V},
    g.Valid I ambient → ambient t.world → Physical slots loans initial s h →
    Typed I Γ Z.effects s p Z.result Z.finish → Assign Γ [] σ →
    execute P g loans ⟨.active (p.sub σ),t,h⟩ before = some m →
    ∀ (edits : List (Program V × Label V W)) Q, (∀ e ∈ edits, family e.1) → family Q →
    (execute P g loans m (edits.map Prod.snd)).map (Relational.read P id) =
      (switching g loans m edits).map (Relational.read Q id)

namespace Joint

/-- Unchanged methods keep their original guarded entry. Only edited
    bodies require a new comparison, under their common formal input. -/
structure Update (I : Interface V) (P Q : Program V) : Prop where
  handlers : Q.handler = P.handler
  pureValue : Q.pureValue = P.pureValue
  reply : Q.reply = P.reply
  code : ∀ i, P.code i = Q.code i ∨
    Terms (uniform Eq I) [(graph Eq).sort (I.fn i).input] (I.fn i).effects (I.fn i).start
      (P.code i) (Q.code i) ((graph Eq).sort (I.fn i).result) (I.fn i).finish

variable {I : Interface V} {P Q : Program V} {g : Gate V W}
  {ambient : W → Prop} {slots : Slots} {loans : Lifetime.Loans}
  {initial : List Resource} {Z : Port V}

theorem Update.refl (I : Interface V) (P : Program V) : Update I P P :=
  ⟨rfl,rfl,rfl,fun _ => .inl rfl⟩

theorem Update.definitions (h : Update I P Q) (base : Guarded word I P) :
    Definitions word (uniform Eq I) P Q := by
  have self := uniform_definitions base (Relational.Programs.diagonal P)
  constructor
  · intro i j addr x y arg
    change i = j at addr
    subst j
    rcases h.code i with same | changed
    · rw [← same]
      exact self.code i i rfl x y arg
    · exact ⟨_,.same,.same,changed.beta arg⟩
  · intro i
    rw [h.handlers]
    exact self.returns i
  · intro i o s row
    rw [h.handlers]
    exact self.lookup i o s row
  · intro v ty val ok
    rw [h.pureValue]
    exact self.pureValue v ty val ok
  · intro a b
    rw [h.reply]
    exact self.reply a b

theorem gate_eq (ok : g.Valid I ambient) : Gates (uniform Eq I) ambient Eq g g :=
  uniform_gates ok ⟨rfl,by rintro _ _ _ _ _ _ rfl rfl; rfl⟩

theorem label_eq (l : Label V W) : Relational.Labels Eq l l := by
  cases l with
  | silent => exact .silent
  | save => exact .save
  | io => exact .io
  | resume => exact .resume rfl

/-- The old program reaches this very state. Start both executions
    there, even if it contains a pending operation or outstanding loan. -/
theorem restart {t : Clock W} (base : Guarded word I P) (gate : g.Valid I ambient)
    (world : ambient t.world) (phys : Physical slots loans initial s h)
    (caller : Typed I Γ Z.effects s p Z.result Z.finish) (args : Kernel.Assign Γ [] σ)
    (reached : execute P g loans ⟨.active (p.sub σ),t,h⟩ before = some m) :
    Cut (uniform Eq I) ambient slots loans initial ((graph Eq).port Z) m m := by
  have start : Cut (uniform Eq I) ambient slots loans initial ((graph Eq).port Z)
      ⟨.active (p.sub σ),t,h⟩ ⟨.active (p.sub σ),t,h⟩ :=
    .atCut world phys (.active (diagonal_iff.mpr (caller.sub args)))
  have same : Relational.History Eq before before := by
    clear reached
    induction before with
    | nil => exact .nil
    | cons l _ ih => exact .cons (label_eq l) ih
  have result := execution ((Update.refl I P).definitions base) (gate_eq gate) start same
  rw [reached] at result
  cases result with
  | both ok => exact ok.1

/-- Each table is compared only with the original. The proof never
    compares two successive implementations or enumerates transitions. -/
theorem switches (base : Guarded word I P) (gate : g.Valid I ambient)
    (cut : Cut (uniform Eq I) ambient slots loans initial ((graph Eq).port Z) m n)
    (edits : List (Program V × Label V W)) (ok : ∀ e ∈ edits, Update I P e.1) :
    Relational.Match (Cut (uniform Eq I) ambient slots loans initial ((graph Eq).port Z))
      (execute P g loans m (edits.map Prod.snd)) (switching g loans n edits) := by
  induction edits generalizing m n with
  | nil => exact .both cut
  | cons e rest ih =>
    obtain ⟨Q,l⟩ := e
    have change : Update I P Q := ok _ List.mem_cons_self
    have law := step (change.definitions base) (gate_eq gate) cut (label_eq l)
    simp only [List.map_cons,execute,switching]
    generalize advance P g loans m l = a, advance Q g loans n l = b at *
    cases law with
    | none => exact .none
    | both next => exact ih next fun e mem => ok e (List.mem_cons_of_mem _ mem)

/-- A local proof for each changed method suffices for all clients,
    switch points, finite schedules and choices of the final reader. -/
theorem clients (base : Guarded word I P) : ClientAgreement I P (Update I P) := by
  intro W g ambient slots loans initial t Γ s p σ h before m Z
    gate world phys caller args reached edits Q changes last
  have cut := restart (Z := Z) base gate world phys caller args reached
  have law := switches base gate cut edits changes
  generalize execute P g loans m (edits.map Prod.snd) = a, switching g loans m edits = b at *
  cases law with
  | none => rfl
  | both next =>
    exact congrArg some (next.read_eq (last.definitions base)
      ⟨fun _ _ h => h.2,fun _ _ _ _ _ h => h.2⟩)

end Joint
end Koto.Kernel
