import Proof.SourceSoundness
import Proof.CloseCut

/-! All inputs and declarations for the same question on opposite sides
    of a close. The two runs retain one named buffer and one caller fd. -/
namespace Koto.SourceEntry.Checks
open Kernel
open CloseCut (Timing argument schema bit signature waiting finished clock gate loans slots
  moved rest question program resume schedule untilClose)

def declarations (m : Depth) : Definitions Bool where
  method _ := .pure (.var 0) bit
  boundary _ := .handler m (.pure (.var 0) bit) fun _ =>
    some (.resume (.var 0) (.pure (.var 0) bit))
  pureValue _ := true
  reply _ b := b

theorem definitions (m : Depth) (i : Timing) : WellFormed (signature i) (declarations m) where
  method _ := ⟨empty,.pure (.var rfl),fun _ _ h => False.elim h⟩
  pureValue _ _ _ _ := trivial
  reply _ _ := trivial
  boundary _ := by
    refine .handler m _ _ ⟨empty,.pure (.var rfl),fun _ _ h => False.elim h⟩ ?_ ?_
    · exact fun _ _ row _ => row
    · rintro _ _ _ ⟨rfl,rfl⟩ hit
      cases hit
      cases m <;> exact ⟨fun _ => .refl _,.resume (.var rfl)
        ⟨empty,.pure (.var rfl),fun _ _ h => False.elim h⟩⟩

def request : Timing → Body Bool
  | .before => .bind (.perform .ask (.var 0)) (.action .close)
  | .after => .bind (.action .close) (.perform .ask (.var 1))

def source (i : Timing) (v : Bool) : Source Bool Bool Bool .fd :=
  ⟨argument,id,question v,fun xs => xs.headD false,request i,[.handle 0]⟩

def inputs : Inputs Bool Unit :=
  ⟨fun _ x => x,[(3,⟨.fd,3⟩)],fun i => .var i,clock⟩

theorem bad_arguments :
    (¬ ∃ out, Use schema (.pair (.get (k := .fd) 0) (.get (k := .fd) 0)) out) ∧
    (¬ ∃ out, Use schema (.bind (.handle (k := .fd) 2) (.get 0) .unit) out) := by
  simp [check_iff,CloseCut.lexical.2.1,CloseCut.lexical.2.2]

theorem judgment (i : Timing) (v : Bool) :
    Judgment (signature i) [] schema (some .end) (source i v) [(1,.buffer)] (CloseCut.port i) := by
  have sort : (source i v).sort = bit := by
    funext b
    exact propext ⟨fun _ => trivial,fun _ => ⟨[b],rfl⟩⟩
  refine .letOwner (check_iff.mpr ⟨rfl,rfl⟩) (.borrow fun _ => .move) ?_ rfl
  rw [sort]
  cases i
  · apply Derive.handle (h := 0) (.bind (.perform (.var rfl)) (.action .close)) _ rfl rfl
    exact fun _ _ h => h.elim id False.elim
  · apply Derive.handle (h := 0) (.bind (.action .close) (.perform (.var rfl))) _ rfl rfl
    exact fun _ _ h => h.elim False.elim id

theorem incompatible_join (v : Bool) :
    ¬ (Body.branch id (.lit v) (.action .close) (.pure (.lit true) bit)).check
      (signature .before) [] waiting := by
  intro ok
  obtain ⟨_,d⟩ := Body.derive _ ok
  cases d with
  | branch _ yes no =>
    cases no
    cases yes with
    | action close => cases close

/-- A reset can stop at a shift only if the saved session has no
    outstanding close. The same holds when More stops a retry policy. -/
def cutPort (i : Timing) (o : Op) : Port Bool :=
  ⟨one o (CloseCut.cut i),bit,finished⟩

def done : Port Bool := ⟨empty,bit,finished⟩

def stop : ClauseBody Bool := .stop (.pure (.var 0) bit)

theorem shift_stop (i : Timing) :
    Covers (signature i) (cutPort i (.shift 0)) done (.reset fun _ => stop) ↔ i = .after := by
  constructor
  · intro h
    have arm := h.arm (o := .shift 0) (s := CloseCut.cut i) (m := .deep) (c := stop)
      ⟨rfl,rfl⟩ rfl
    cases arm with
    | stop eq _ => cases i <;> first | rfl | cases eq
  · rintro rfl
    refine .reset _ rfl rfl (fun _ _ row pass => False.elim (pass 0 row.1)) ?_
    rintro _ _ ⟨_,rfl⟩
    exact .stop rfl ⟨empty,.pure (.var rfl),.refl _⟩

def front : Front Bool := ⟨id,id,id,false⟩

theorem more_stop (i : Timing) (r : Retry Bool) :
    Covers (signature i) (cutPort i .more) done (.policy r front) ↔ i = .after := by
  constructor
  · intro h
    have arm := h.arm (o := .more) (s := CloseCut.cut i) (m := .deep)
      (c := .stop (.pure (.map id (.var 0)) bit)) ⟨rfl,rfl⟩ rfl
    cases arm with
    | stop eq _ => cases i <;> first | rfl | cases eq
  · rintro rfl
    refine .policy r front rfl (fun _ _ => trivial)
      (fun _ _ row _ miss => False.elim (miss row.1)) ?_ ?_
    · rintro _ ⟨_,rfl⟩; exact ⟨rfl,fun _ _ => trivial⟩
    · rintro _ ⟨no,_⟩; cases no

theorem blocked_retry :
    let inner := cutPort .before .blocked
    let pause : Body Bool := .pure (.lit true) bit
    Covers (signature .before) inner done (.policy (.yieldTo pause) front) ∧
    Covers (signature .before) inner done (.policy (.backoff pause) front) ∧
    ¬ Covers (signature .before) inner done (.policy .report front) := by
  intro inner pause
  have retry (r : Retry Bool) (ok : r.accepts (signature .before) front waiting done) :
      Covers (signature .before) inner done (.policy r front) := by
    refine .policy r front rfl (fun _ _ => trivial)
      (fun _ _ row miss _ => False.elim (miss row.1)) ?_ ?_
    · rintro _ ⟨no,_⟩; cases no
    · rintro _ ⟨_,rfl⟩; exact ok
  have wait : AtPort (signature .before) [] waiting pause ⟨empty,bit,waiting⟩ :=
    (Derive.pure (.lit trivial)).atPort
  refine ⟨retry _ ⟨trivial,_,wait⟩,retry _ ⟨trivial,_,wait⟩,?_⟩
  intro bad
  have arm := bad.arm (o := .blocked) (s := waiting) (m := .deep)
    (c := .stop (.pure (.map id (.var 0)) bit)) ⟨rfl,rfl⟩ rfl
  cases arm with | stop eq _ => cases eq

theorem initial (i : Timing) (v : Bool) :
    Enter schema (source i v) inputs
      ⟨[v],moved,[(1,⟨.buffer,1⟩),(3,⟨.fd,3⟩)],CloseCut.first i v⟩ := by
  have ev := ((OwnershipPlan.compile_spec ..).mp CloseCut.lexical.1).forget_scope
  have hit : Observe (⟨id,moved⟩ : GuardRead.Guard Bool Bool Sequence.Resource)
      (question v) [v] ⟨id,moved⟩ := .borrow .move
  have h := Enter.intro (s := schema) (e := source i v) (u := inputs)
    (n := 0) (rest := [(1,⟨.buffer,1⟩)]) ev hit
  cases i <;> exact h

/-- The encoded body, program and chosen owner agree with the existing
    interpreter test. The accepted execution is a conclusion. -/
theorem close (m : Depth) (i : Timing) (v : Bool) :
    let first := CloseCut.first i v
    let final : Node Bool Unit :=
      ⟨.active (.ret (.lit true)),clock,⟨rest,{ retired := [moved] }⟩⟩
    let a : Start Bool Bool Unit :=
      ⟨[v],moved,[(1,⟨.buffer,1⟩),(3,⟨.fd,3⟩)],first⟩
    let runs := History ((signature i).frame a.inventory) (declarations m) gate loans
      (start (source i v) inputs a)
    (∃ z, runs (schedule m i) z ∧ z.lower = final ∧
      Linked (signature i) (declarations m) gate (fun _ => True) slots loans (CloseCut.port i) a z) ∧
    ¬ ∃ z, runs (untilClose i ++ [.io (.poll (.release moved) ⟨⟨0,.ok⟩,true⟩)]) z := by
  intro first final a
  have good : gate.Valid (signature i) (fun _ => True) :=
    ⟨by intros; trivial,by intros; trivial⟩
  have supplied : Supplies [] schema slots inputs :=
    ⟨by simp [Assign],by decide,by decide,Installed.fits_of_distinct (by decide)⟩
  obtain ⟨entry,eq,_,_,_,lower,ok⟩ :=
    soundness loans (judgment i v) (definitions m i) supplied good trivial
  have same : a = entry := (eq a).mp (initial i v)
  subst entry
  obtain ⟨ran,refuse⟩ := CloseCut.exercise m i v
  obtain ⟨z,steps,last⟩ := (ok.accepts (schedule m i) final).mp (by rw [lower]; exact ran)
  exact ⟨⟨z,steps,last,ok.after (definitions m i) good steps⟩,
    (ok.rejects _).mp (by rw [lower]; exact refuse)⟩

end Koto.SourceEntry.Checks
