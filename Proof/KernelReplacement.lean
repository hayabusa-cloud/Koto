import Proof.KernelBind
import Proof.KernelClients

/-! A test of a changed method runs both bodies under the original
    table. All recursive calls in the test therefore use old code.
    Silence costs zero even at a recursive call. -/
namespace Koto.Kernel

theorem Term.sub_id {V : Type} (p : Term V) : p.sub Atom.var = p := by
  have atom (a : Atom V) : a.sub Atom.var = a := by
    induction a <;> simp_all only [Atom.sub]
  have args (xs : Arguments V) : xs.sub Atom.var = xs := by
    induction xs <;> simp_all only [Arguments.sub]
  have ident : under (V := V) Atom.var = Atom.var := by
    funext i; cases i <;> rfl
  induction p <;> simp_all only [Term.sub]

end Koto.Kernel

namespace Koto.Kernel.Replacement
open Relational (read Command)
open Relational.Sequencing (Agree)
open Sequence (Resource)
open Installed (Slots)

variable {V W : Type}

structure Environment (V W : Type) where
  api : Interface V
  gate : Gate V W
  ambient : W → Prop
  slots : Slots
  loans : Lifetime.Loans
  initial : List Resource
  valid : gate.Valid api ambient

abbrev Environment.safe (E : Environment V W) :=
  Safe E.api E.ambient E.slots E.loans E.initial

/-- A replacement shares the primitives and handlers. Its methods can
    have unrelated syntax and can call one another. -/
structure Table (word : Option Sequence.Session) (I : Interface V) (P Q : Program V) : Prop where
  checked : Guarded word I Q
  handlers : Q.handler = P.handler
  pureValue : Q.pureValue = P.pureValue
  reply : Q.reply = P.reply

def test (l : Label V W) : Command (@Eq V) W := ⟨l,l,Joint.label_eq l⟩

def price : List (Label V W) → Nat
  | [] => 0
  | l :: ls => (test l).charge + price ls

def compare (E : Environment V W) (P Q : Program V) :
    Relational.Sequencing.Comparison V V W V :=
  ⟨P,Q,E.gate,E.gate,E.loans,id,id,Eq⟩

variable {E : Environment V W} {P Q : Program V} {x y : Node V W} {n : Nat}

/-- The two projections of a script have exactly the same price.
    The observer may see different representations of an answer. -/
theorem histories {U B : Type} {S : Relational.Sequencing.Comparison V U W B}
    {z : Node U W} :
    Agree S n x z ↔ ∀ ls rs, Relational.History S.inputs ls rs → price ls ≤ n →
      (execute S.left S.gateL S.loans x ls).map (read S.left S.viewL) =
      (execute S.right S.gateR S.loans z rs).map (read S.right S.viewR) := by
  have cost (cs : Relational.Sequencing.Script S) :
      (Relational.Sequencing.test S).price cs = price (cs.map Command.left) := by
    induction cs with
    | nil => rfl
    | cons c _ ih => exact congrArg (c.charge + ·) ih
  rw [Agree,Relational.Sequencing.test,Relational.bounded_iff]
  constructor
  · intro h ls rs pair
    obtain ⟨cs,rfl,rfl⟩ : ∃ cs : Relational.Sequencing.Script S,
        cs.map Command.left = ls ∧ cs.map Command.right = rs := by
      induction pair with
      | nil => exact ⟨[],rfl,rfl⟩
      | cons h _ ih =>
        obtain ⟨cs,rfl,rfl⟩ := ih
        exact ⟨⟨_,_,h⟩ :: cs,rfl,rfl⟩
    exact fun b => h cs (Nat.le_trans (Nat.le_of_eq (cost cs)) b)
  · intro h cs b
    apply h _ _ _ (Nat.le_trans (Nat.le_of_eq (cost cs).symm) b)
    clear b
    induction cs with
    | nil => exact .nil
    | cons c _ ih => exact .cons c.pair ih

/-- At equality, one label list represents both scripts. -/
theorem agree_iff :
    Agree (compare E P Q) n x y ↔ ∀ ls, price ls ≤ n →
      (execute P E.gate E.loans x ls).map (read P id) =
      (execute Q E.gate E.loans y ls).map (read Q id) := by
  rw [histories]
  constructor
  · intro h ls
    apply h ls ls
    induction ls with
    | nil => exact .nil
    | cons l _ ih => exact .cons (Joint.label_eq l) ih
  · intro h ls rs pair
    change Relational.History Eq ls rs at pair
    have eq : ls = rs := by
      induction pair with
      | nil => rfl
      | cons l _ ih =>
        cases ih
        cases l with
        | resume e => cases e; rfl
        | _ => rfl
    subst rs
    exact h ls

def call (i : Nat) (v : V) : Term V := .call (fun _ => i) (.lit v)

def body (P : Program V) (i : Nat) (v : V) := (P.code i).sub (single v)

/-- Test a method with its actual argument and every typed caller
    stack, including intercepting handlers. No run to this cut is needed. -/
def Local (E : Environment V W) (P Q : Program V) (n : Nat) : Prop :=
  ∀ (i : Nat) (v : V) (ks : Stack V) (t : Clock W) h Z,
    E.safe Z ⟨.active (plug ks (call i v)),t,h⟩ →
    Agree (compare E P P) n ⟨.active (plug ks (body P i v)),t,h⟩
      ⟨.active (plug ks (body Q i v)),t,h⟩

/-- Every ordinary caller, at a running or suspended cut. -/
def Callers (E : Environment V W) (P Q : Program V) (n : Nat) : Prop :=
  ∀ ⦃Z m⦄, E.safe Z m → Agree (compare E P Q) n m m

private theorem lookup (P : Program V) (ks : Stack V) (i : Nat) (v : V) :
    inspect P (plug ks (call i v)) = .next (plug ks (body P i v)) := by
  induction ks with
  | nil => rfl
  | cons k _ ih => cases k <;> simp [plug,inspect,ih]

variable {I : Interface V} {word : Option Sequence.Session}

/-- If inspection distinguishes the tables, one method address has
    been resolved. Replacing the dispatch expression by that literal
    call preserves the typing of the entire surrounding term. -/
private theorem decompose (q : Table word I P Q) (ty : Typed I [] d s p A u) :
    inspect P p = inspect Q p ∨
    ∃ i v ks, Typed I [] d s (plug ks (call i v)) A u ∧
      inspect P p = .next (plug ks (body P i v)) ∧
      inspect Q p = .next (plug ks (body Q i v)) := by
  induction p generalizing d s A u with
  | call f a =>
    cases ty with
    | call arg accepts =>
      obtain ⟨v,r,h⟩ := arg.closed
      have ok := accepts v h
      refine .inr ⟨f v,v,[],.call (.lit (A := Eq v) rfl) ?_,?_,?_⟩
      · rintro _ rfl; exact ok
      · simp [inspect,r,plug,body]
      · simp [inspect,r,plug,body]
  | bind p k ih _ =>
    cases ty with
    | bind m b =>
      rcases ih m with same | ⟨i,v,ks,t,a,c⟩
      · exact .inl (by simp only [inspect,same])
      · exact .inr ⟨i,v,.bind k :: ks,.bind t b,by simp [inspect,a,plug],by simp [inspect,c,plug]⟩
  | handle h p ih =>
    cases ty with
    | handle m sub =>
      rcases ih m with same | ⟨i,v,ks,t,a,c⟩
      · exact .inl (by simp only [inspect,same,q.handlers])
      · exact .inr ⟨i,v,.handler h :: ks,.handle t sub,by simp [inspect,a,plug],by simp [inspect,c,plug]⟩
  | runPure => exact .inl (by simp only [inspect,q.pureValue])
  | _ => exact .inl rfl

theorem Table.read_eq (q : Table word E.api P Q) (ok : E.safe Z x) :
    read P id x = read Q id x := by
  rcases x with ⟨_|_,t,h⟩
  · obtain ⟨_,_,_,ty⟩ := ok
    rcases decompose q ty with same | ⟨_,_,_,_,a,b⟩
    · simp only [Relational.read,same]
    · simp only [Relational.read,a,b]
  · rfl

/-- The local rule is tested at the same index as its caller. -/
theorem Local.step (edits : Local E P Q n) (q : Table word E.api P Q)
    (ok : E.safe Z x) (l : Label V W) :
    advance P E.gate E.loans x l = advance Q E.gate E.loans x l ∨
    ∃ a b, advance P E.gate E.loans x l = some a ∧
      advance Q E.gate E.loans x l = some b ∧ Agree (compare E P P) n a b := by
  obtain ⟨f,t,h⟩ := x
  cases f with
  | parked => cases l with
    | io e => cases e <;> exact .inl rfl
    | resume => rcases t with ⟨_,_,_|_⟩ <;> exact .inl rfl
    | _ => exact .inl rfl
  | active p =>
    obtain ⟨w,s,phys,ty⟩ := ok
    rcases decompose q ty with same | ⟨i,v,ks,caller,a,b⟩
    · left
      cases l with
      | io e => cases e <;> simp [advance,same,deliver,q.reply]
      | _ => simp [advance,same]
    · cases l with
      | silent =>
        refine .inr ⟨_,_,?_,?_,edits i v ks t h Z ⟨w,s,phys,caller⟩⟩ <;>
          simp [advance,a,b]
      | io e => cases e <;> exact .inl (by simp [advance,a,b])
      | _ => exact .inl (by simp [advance,a,b])

/-- A caller test can expose the changed body with a free call step.
    Test the new body itself as a caller to return to the old table. -/
theorem Callers.local (all : Callers E P Q n) (q : Table word E.api P Q) :
    Local E P Q n := by
  intro i v ks t h Z ok
  let a : Node V W := ⟨.active (plug ks (body Q i v)),t,h⟩
  have step : advance Q E.gate E.loans ⟨.active (plug ks (call i v)),t,h⟩ .silent = some a := by
    simp [advance,lookup,a]
  have after := Move.preserves_guarded q.checked E.valid ok ((advance_iff ok).mp step)
  apply agree_iff.mpr
  intro ls bound
  have both := (agree_iff.mp (all ok)) (.silent :: ls) (by
    change 0 + price ls ≤ n
    simpa using bound)
  rw [execute,execute,step] at both
  simp only [advance,lookup,Option.bind_some] at both
  exact both.trans ((agree_iff.mp (all after)) ls bound).symm

variable {F : Program V → Prop}

/-- The table for the final inspection can differ from every earlier one. -/
def Switches (E : Environment V W) (P : Program V) (F : Program V → Prop) (n : Nat) : Prop :=
  ∀ ⦃Z m⦄, E.safe Z m → ∀ (edits : List (Program V × Label V W)) Q,
    (∀ e ∈ edits, F e.1) → F Q → price (edits.map Prod.snd) ≤ n →
    (execute P E.gate E.loans m (edits.map Prod.snd)).map (read P id) =
      (switching E.gate E.loans m edits).map (read Q id)

/-- Peel one actual input, even if its price is zero. After a change
    use the old interpretation on the new state before applying the
    induction hypothesis. The suffix can switch again immediately. -/
theorem switches (tables : ∀ Q, F Q → Table word E.api P Q)
    (methods : ∀ Q, F Q → Local E P Q n) : Switches E P F n := by
  intro Z m ok edits R all last bound
  induction edits generalizing m with
  | nil => exact congrArg some ((tables _ last).read_eq ok)
  | cons e rest ih =>
    obtain ⟨Q,l⟩ := e
    have mem : F Q := all _ List.mem_cons_self
    have q := tables Q mem
    have lim : price (rest.map Prod.snd) ≤ n :=
      Nat.le_trans (Nat.le_add_left _ _) bound
    have next := fun b (step : advance Q E.gate E.loans m l = some b) =>
      ih (Move.preserves_guarded q.checked E.valid ok ((advance_iff ok).mp step))
        (fun u hu => all u (List.mem_cons_of_mem _ hu)) lim
    simp only [List.map_cons,execute,switching]
    rcases (methods _ mem).step q ok l with same | ⟨a,b,p,r,eq⟩
    · rw [same]
      cases step : advance Q E.gate E.loans m l with
      | none => rfl
      | some b => exact next b step
    · rw [p,r]
      exact (agree_iff.mp eq _ lim).trans (next b r)

theorem constant (E : Environment V W) (Q : Program V) (ls : List (Label V W)) (m : Node V W) :
    switching E.gate E.loans m (ls.map (Prod.mk Q)) = execute Q E.gate E.loans m ls := by
  induction ls generalizing m with
  | nil => rfl
  | cons l ls ih => simp only [List.map_cons,switching,execute,ih]

theorem Switches.callers (all : Switches E P F n) (mem : F Q) : Callers E P Q n := by
  intro Z m ok
  apply agree_iff.mpr
  intro ls b
  have same : (ls.map (Prod.mk Q)).map Prod.snd = ls := by simp [Function.comp_def]
  have test := all ok (ls.map (Prod.mk Q)) Q (by
    intro e h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact mem) mem (by rwa [same])
  rwa [constant,same] at test

theorem local_iff (q : Table word E.api P Q) :
    Local E P Q n ↔ Callers E P Q n := by
  refine ⟨fun localTest => ?_,fun all => all.local q⟩
  have all : Switches E P (Eq Q) n :=
    switches (by rintro _ rfl; exact q) (by rintro _ rfl; exact localTest)
  exact all.callers rfl

theorem switches_iff (tables : ∀ Q, F Q → Table word E.api P Q) :
    Switches E P F n ↔ ∀ Q, F Q → Local E P Q n :=
  ⟨fun h Q mem => (h.callers mem).local (tables Q mem),switches tables⟩

/-- An ordinary closed client can choose the new definition at the
    call, then return immediately to the old table for the whole tail. -/
theorem of_client (clients : ClientAgreement E.api P F) (base : F P) (mem : F Q) :
    Local E P Q n := by
  intro i v ks t h Z ok
  obtain ⟨w,s,phys,ty⟩ := ok
  let p := plug ks (call i v)
  have caller : Typed E.api [] Z.effects s p Z.result Z.finish := ty
  have start : execute P E.gate E.loans ⟨.active (p.sub Atom.var),t,h⟩ [] =
      some ⟨.active p,t,h⟩ := by rw [Term.sub_id]; rfl
  apply agree_iff.mpr
  intro ls _
  have test := clients (Z := Z) E.valid w phys caller (fun _ _ eq => .var eq)
    start ((Q,.silent) :: ls.map (Prod.mk P)) P (by
      intro e h
      rcases List.mem_cons.mp h with rfl | tail
      · exact mem
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp tail
        exact base) base
  have ids : (ls.map (Prod.mk P)).map Prod.snd = ls := by simp [Function.comp_def]
  rw [List.map_cons,ids,execute,switching] at test
  simpa only [p,advance,lookup,Option.pure_def,Option.bind_some,constant] using test

/-- Local obligations cover clients already suspended after any
    accepted prefix, without assuming all safe states are reachable. -/
theorem clients {F : Program V → Prop} (tables : ∀ Q, F Q → Table word I P Q)
    (base : F P)
    (methods : ∀ {W : Type} (E : Environment V W), E.api = I →
      ∀ n Q, F Q → Local E P Q n) : ClientAgreement I P F := by
  intro W g ambient slots loans initial t Γ s p σ h before m Z
    gate world phys caller args reached edits Q valid last
  let E : Environment V W := ⟨I,g,ambient,slots,loans,initial,gate⟩
  have checked := (tables P base).checked
  have first : E.safe Z ⟨.active (p.sub σ),t,h⟩ := ⟨world,s,phys,caller.sub args⟩
  have ok := Run.preserves_guarded checked gate first
    ((checked.execute_iff gate first).mp reached)
  exact switches tables (methods E rfl (price (edits.map Prod.snd))) ok edits Q
    valid last (Nat.le_refl _)

end Koto.Kernel.Replacement

namespace Koto.Kernel.Joint

/-- A typed heterogeneous comparison inhabits the greatest relation
    used by the sequencing rule at every observation budget. -/
theorem Cut.bounded {V U W B : Type} {I : Signature V U}
    {P : Program V} {Q : Program U} {Z : Port (V × U)} {g : Gate V W} {f : Gate U W}
    {x : Node V W} {y : Node U W} {ambient : W → Prop}
    {left : V → B} {right : U → B} {R : V → U → Prop}
    (cut : Cut I ambient slots loans initial Z x y) (env : Definitions word I P Q)
    (gates : Gates I ambient R g f) (view : Observes I Z left right) (n : Nat) :
    Relational.Sequencing.Agree ⟨P,Q,g,f,loans,left,right,R⟩ n x y := by
  apply Replacement.histories.mpr
  intro ls rs history _
  have law := execution env gates cut history
  generalize execute P g loans x _ = a, execute Q f loans y _ = b at *
  cases law with
  | none => rfl
  | both next => exact congrArg some (next.1.read_eq env view)

end Koto.Kernel.Joint

namespace Koto.Kernel.Replacement
open Joint (Update uniform graph)

variable {V W : Type} {E : Environment V W} {P Q : Program V} {I : Interface V}

/-- Recover the safety premise on the replacement from the second
    projection of the existing paired typing derivation. -/
theorem table_of_update (base : Guarded word I P) (change : Update I P Q) :
    Table word I P Q := by
  have sort (A : SortOf V) : Joint.snd.sort ((graph Eq).sort A) = A := by
    funext x
    simp [Joint.snd,graph]
  have second : (uniform Eq I).second = I := by
    cases I
    simp [Joint.Signature.second,uniform,Image.signature,Image.port,sort]
  refine ⟨⟨?_,?_,?_,?_⟩,change.handlers,change.pureValue,change.reply⟩
  · intro i v ok
    rcases change.code i with same | different
    · rw [← same]
      exact base.code i v ok
    · refine ⟨_,.same,?_⟩
      simpa only [sort,second,List.map_nil] using
        (different.beta (x := v) (y := v) ⟨ok,rfl⟩).project.2
  · rw [change.handlers]; exact base.handler
  · rw [change.pureValue]; exact base.pureValue
  · rw [change.reply]; exact base.reply

/-- The structural rule is one way to discharge the local test. Use
    paired typing only at the call, then keep the old table on both sides. -/
theorem of_update (base : Guarded word E.api P) (change : Update E.api P Q) :
    Local E P Q n := by
  intro i v ks t h Z ok
  obtain ⟨world,s,phys,ty⟩ := ok
  let m : Node V W := ⟨.active (plug ks (call i v)),t,h⟩
  have cut : Joint.Cut (uniform Eq E.api) E.ambient E.slots E.loans E.initial
      ((graph Eq).port Z) m m := .atCut world phys (.active (Joint.diagonal_iff.mpr ty))
  have gates := Joint.gate_eq E.valid
  have step := Joint.step (change.definitions base) gates cut (Joint.label_eq .silent)
  simp only [m,advance,lookup] at step
  cases step with
  | both next =>
    exact next.bounded ((Update.refl _ _).definitions base) gates
      ⟨fun _ _ r => r.2,fun _ _ _ _ _ r => r.2⟩ n

end Koto.Kernel.Replacement
