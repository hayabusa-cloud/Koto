import Proof.KernelClients

/-! Two implementations of the same decision. A method can suspend
    while awaiting the decision. Its private bit has opposite encodings,
    while requests and the final public answer use equal Booleans. -/
namespace Koto.Kernel.Joint.Dispatch
open Sequence (State)

def publicBit : SortOf (Bool × Bool) := fun p => p.1 = p.2
def privateBit : SortOf (Bool × Bool) := fun p => p.1 = !p.2
def requests : Row := fun o _ => ∃ i, o = .user i
def port (s : State) : Port (Bool × Bool) := ⟨requests,publicBit,s⟩

def signature (s : State) : Signature Bool Bool where
  input _ := publicBit
  answer _ := publicBit
  fn _ := ⟨publicBit,s,requests,privateBit,s⟩
  region _ := ⟨port s,port s⟩
  eval _ := publicBit
  reply _ := publicBit
  left := id
  right i := i / 2

def worker (slot : Nat → Nat) (encode : Bool → Bool) : Program Bool where
  code i := .bind (.perform (.user (slot i)) (.var 0)) (.ret (.map encode (.var 0)))
  handler _ := ⟨.ret (.var 0),fun _ => none⟩
  pureValue _ := false
  reply _ b := b

def first := worker id id
def second := worker (· / 2) (!·)

theorem definitions (s : State) : Definitions none (signature s) first second := by
  constructor
  · intro i j same x y arg
    change i = j / 2 at same
    subst i
    refine ⟨s,.same,.same,.bind (.perform (.lit arg) ⟨_,rfl⟩) (.ret (.map (.var rfl) ?_))⟩
    intro a b h
    change a = b at h
    exact h.trans (Bool.not_not b).symm
  · exact fun _ => .ret (.var rfl)
  · exact fun _ _ _ row => .forward row
  · exact fun _ _ _ _ => rfl
  · exact fun _ _ => rfl

def reveal (decode : Bool → Bool) : Term Bool :=
  .branch decode (.var 0) (.ret (.lit true)) (.ret (.lit false))

theorem decode (s : State) :
    Terms (signature s) [privateBit] requests s (reveal id) (reveal (!·)) publicBit s :=
  .branch (.var rfl) (fun _ _ h => h) (.ret (.lit rfl)) (.ret (.lit rfl))

/-- A global relation must relate the two public true literals. Those
    same bits disagree as private arguments of the two branch tests. -/
theorem no_uniform (R : Bool → Bool → Prop) :
    ¬ Relational.Terms R (reveal id) (reveal (!·)) := by
  intro h
  cases h with
  | branch test _ yes _ =>
    cases yes with
    | ret lit =>
      cases lit with
      | lit r => exact Bool.noConfusion (test _ _ r)

/-- Reusing the first decoder on the other worker changes the public
    answer. Both decoders still return an ordinary Boolean. -/
theorem wrong_decoder (s : State) :
    ¬ Terms (signature s) [privateBit] requests s (reveal id) (reveal id) publicBit s := by
  intro h
  cases h with
  | branch a test _ _ =>
    cases a with
    | var h =>
      cases Option.some.inj (show some privateBit = _ from h)
      exact Bool.noConfusion (test false true rfl)

def client (locate : Bool → Nat) (decode : Bool → Bool) : Term Bool :=
  .bind (.call locate (.var 0)) (reveal decode)

theorem dispatch (s : State) (select : Bool → Nat) :
    Terms (signature s) [publicBit] requests s (client select id)
      (client (fun b => 2 * select b + 1) (!·)) publicBit s := by
  refine .bind (.call (.var rfl) ?_) ((decode s).append [publicBit])
  intro x y h
  change x = y at h
  subst y
  refine ⟨?_,rfl,rfl,.refl _,rfl,rfl⟩
  change select x = (2 * select x + 1) / 2
  omega

private theorem gates (s : State) (g : Gate Bool W) :
    Gates (signature s) (fun _ => True) Eq g g := by
  refine ⟨fun _ _ _ => rfl,fun _ _ _ _ => trivial,?_,?_⟩
  · rintro _ _ a b _ _ _ arg rfl
    rw [show a = b from arg]
  · exact fun _ _ _ _ _ _ _ _ raw _ => raw

/-- The reader sees identical requests and answers even when a prefix
    ends mid-call. The gate can refuse or delay a reply. -/
theorem visible {t : Clock W} {s : State} (g : Gate Bool W) (select : Bool → Nat)
    (x : Bool) (phys : Physical slots loans initial s h)
    (events : Relational.History Eq ls rs) :
    let a : Node Bool W := ⟨.active ((client select id).sub (single x)),t,h⟩
    let b : Node Bool W :=
      ⟨.active ((client (fun v => 2 * select v + 1) (!·)).sub (single x)),t,h⟩
    (execute first g loans a ls).map (Relational.read first id) =
      (execute second g loans b rs).map (Relational.read second id) := by
  have view : Observes (signature s) (port s) id id :=
    ⟨fun _ _ h => h,fun _ _ _ _ _ h => h⟩
  have ok := fundamental (t := t) (X := port s) (definitions s) (gates s g)
    (dispatch s select) (assign_single (x := x) (y := x) rfl) .nil trivial phys events view
  dsimp only [plug] at ok ⊢
  rcases ok with ⟨l,r⟩ | ⟨_,_,l,r,_,_,_,_,_,same⟩
  · rw [l,r]; rfl
  · rw [l,r]; exact congrArg some same

/-- Package the private computation and its decoder inside one method.
    Only the public Boolean crosses the method boundary. -/
def service (encode : Bool → Bool) : Program Bool :=
  { first with code := fun i => .bind ((worker id encode).code i) (reveal encode) }

def api (s : State) : Interface Bool where
  input _ _ := True
  answer _ _ := True
  fn _ := ⟨fun _ => True,s,requests,fun _ => True,s⟩
  region _ := let t : Port Bool := ⟨requests,fun _ => True,s⟩; ⟨t,t⟩
  eval _ _ := True
  reply _ _ := True

theorem change (s : State) : Update (api s) (service id) (service (!·)) := by
  refine ⟨rfl,rfl,rfl,fun i => .inr ?_⟩
  refine .bind (A := privateBit) (.bind (.perform (.var rfl) ⟨i,rfl⟩)
    (.ret (.map (.var rfl) ?_))) (.branch (.var rfl) (fun _ _ h => h)
      (.ret (.lit ⟨trivial,rfl⟩)) (.ret (.lit ⟨trivial,rfl⟩)))
  intro a b h
  exact h.2.trans (Bool.not_not b).symm

theorem checked (s : State) : Checked (api s) (service id) := by
  refine ⟨fun i => .bind (A := fun _ => True) (.bind (.perform (.var rfl) ⟨i,rfl⟩)
    (.ret (.map (.var rfl) (fun _ _ => trivial)))) (.branch (.var rfl)
      (.ret (.lit trivial)) (.ret (.lit trivial))),?_,fun _ _ _ _ => trivial,fun _ _ => trivial⟩
  exact fun _ => ⟨.ret (.var rfl),fun _ _ row _ => row,by simp [service,first,worker]⟩

theorem live (s : State) :
    ClientAgreement (api s) (service id) (fun q => q = service id ∨ q = service (!·)) := by
  have ok : ∀ q, q = service id ∨ q = service (!·) → Update (api s) (service id) q := by
    rintro _ (rfl | rfl)
    · exact Update.refl _ _
    · exact change s
  intro W g ambient slots loans initial t Γ state p σ h before m Z
    gate world phys caller args reached edits Q changes last
  exact clients (checked s).guarded (Z := Z) gate world phys caller args reached edits Q
    (fun e mem => ok _ (changes e mem)) (ok Q last)

/-- Two entry points originally share one body. The update changes
    only the private representation used by the second entry. -/
def shared : Program Bool := { service id with code := fun _ => (service id).code 0 }
def splitTable : Program Bool :=
  { shared with code := fun i => if i = 1 then (service (!·)).code 0 else shared.code 0 }

theorem split_valid (s : State) : Checked (api s) shared ∧ Update (api s) shared splitTable := by
  have ok := checked s
  refine ⟨⟨fun _ => ok.code 0,ok.handler,ok.pureValue,ok.reply⟩,rfl,rfl,rfl,?_⟩
  intro i
  by_cases atOne : i = 1
  · subst i
    exact (change s).code 0
  · exact .inl (by simp [splitTable,atOne,shared])

/-- Even with the two tables known, no function on the old cache can
    always recover a fresh inspection. The selected address is gone. -/
theorem no_refresh (s : State) (t : Clock W) (h : Installed.Host) :
    ¬ ∃ refresh : Sites.Worker Bool W → Sites.Worker Bool W, ∀ p,
      Typed (api s) [] requests s p (fun _ => True) s →
      refresh (Sites.compile shared ⟨.active p,t,h⟩).1 =
        (Sites.compile splitTable ⟨.active p,t,h⟩).1 := by
  rintro ⟨refresh,correct⟩
  have atSlot (i : Nat) : Typed (api s) [] requests s
      (.call (fun _ => i) (.lit true)) (fun _ => True) s :=
    .call (.lit (A := fun _ => True) trivial) (fun _ _ => ⟨trivial,rfl,.refl _,rfl,rfl⟩)
  have secondSlot := correct _ (atSlot 1)
  have equal := (correct _ (atSlot 0)).symm.trans secondSlot
  let bit : Sites.Worker Bool W → Bool := fun w =>
    match w.1 with
    | .ready (.next (.bind _ (.branch test _ _ _))) => test true
    | _ => false
  exact Bool.noConfusion (show true = false from congrArg bit equal)

end Koto.Kernel.Joint.Dispatch
