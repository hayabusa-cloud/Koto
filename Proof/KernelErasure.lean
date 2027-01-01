import Proof.KernelView

/-! Change representation at a reachable cut. Keep only the data needed
    by the client, including the code waiting for a resumption. -/
namespace Koto.Kernel
open Relational

namespace Conversion
variable {V U W : Type} (C : Conversion V U)

/-- No command is run during conversion. In particular, a parked request
    keeps the original ticket, owner and outstanding loans. -/
def node (m : Node V W) : Node U W :=
  ⟨match m.focus with
    | .active p => .active (C.term p)
    | .parked o v ks => .parked o (C.encode v) (C.stack ks),m.time,m.host⟩

private theorem readable (a : Atom V) : (C.atom a).read.isSome = a.read.isSome := by
  induction a with
  | var | lit => rfl
  | map _ _ ih => simpa [atom,Atom.read] using ih
  | pair _ a _ ih jh =>
    cases x : a.read <;> cases u : (C.atom a).read <;> simp_all [atom,Atom.read]

/-- The converted stack can be recovered from an actual capture. This
    also types the hole when the answer sort has no inhabitant. -/
theorem exposed {P : Program V} (seen : Exposed P p o x ks) :
    ∃ y, Exposed (C.program P) (C.term p) o y (C.stack ks) := by
  induction seen with
  | @perform _ _ a e =>
    have is := C.readable a
    rw [e] at is
    cases h : (C.atom a).read with
    | none => simp [h] at is
    | some y => exact ⟨y,.perform h⟩
  | bind _ ih =>
    obtain ⟨y,r⟩ := ih
    exact ⟨y,.bind r⟩
  | forward _ missing ih =>
    obtain ⟨y,r⟩ := ih
    exact ⟨y,.forward r (by simp [program,missing])⟩

end Conversion

namespace View
variable {V U W B : Type} {S : View V} {P : Program V} {I : Interface V}
  {g : Gate V W} {out : V → B} {world : W → Prop} {slots : Installed.Slots}
  {initial : List Sequence.Resource} {loans : Lifetime.Loans} {Z : Port V}
  {C : Conversion V U}

/-- Even a lossy encoding suffices when restoring a value preserves its
    observations. No equality or decidability on either carrier is needed. -/
def Keeps (S : View V) (C : Conversion V U) :=
  ∀ x, S.Same x (C.decode (C.encode x))

def image (S : View V) (C : Conversion V U) : Image V U :=
  Image.direct (fun x y => S.Same x (C.decode y))

theorem Keeps.respects (ok : S.Keeps C) :
    C.Respects S.Same (S.image C).relates :=
  ⟨fun {_ y} h => S.equivalence.trans h (ok y),fun r => r⟩

theorem Keeps.separates (ok : S.Keeps C) (e : C.encode x = C.encode y) : S.Same x y := by
  have h := ok x
  rw [e] at h
  exact S.equivalence.trans h (S.equivalence.symm (ok y))

theorem Keeps.minimal (ok : S.Keeps C) (visible : S.Public C.encode) :
    C.encode x = C.encode y ↔ S.Same x y :=
  ⟨ok.separates,visible _ _⟩

/-- When the old representation retains exactly the observable information,
    the new primitives alone determine whether that representation survives. -/
theorem Keeps.reuse_iff (ok : S.Keeps C) (visible : S.Public C.encode) (T : View V) :
    (S.link T).Keeps C ↔ T.Stable S.Same := by
  rw [← link_iff]
  constructor
  · intro extended
    have h := (link_stable.mp (S.link T).stable).1
    exact funext fun x => funext fun y =>
      propext ⟨h.le,fun r => extended.separates (visible x y r)⟩
  · intro same
    unfold Keeps
    rwa [same]

/-- If reuse fails, a single finite client probe separates two values
    with the same stored bits. No decoder of those bits can repair this. -/
theorem Keeps.loss_iff (ok : S.Keeps C) (visible : S.Public C.encode) (T : View V) :
    ¬ T.Stable S.Same ↔
    ∃ x y, C.encode x = C.encode y ∧ ∃ t, (S.link T).Probe t ∧ t x ≠ t y := by
  rw [← ok.reuse_iff visible T]
  constructor
  · intro fail
    obtain ⟨x,bad⟩ := Classical.not_forall.mp fail
    obtain ⟨t,diff⟩ := Classical.not_forall.mp bad
    have p := Classical.byContradiction fun h => diff fun a => False.elim (h a)
    exact ⟨x,_,visible _ _ (ok x),t,p,fun eq => diff fun _ => eq⟩
  · rintro ⟨x,y,e,t,p,ne⟩ reused
    exact ne (reused.separates e t p)

theorem Keeps.related (ok : S.Keeps C) {m : Node V W} (rel : Nodes S.Same m m) :
    Nodes (S.image C).relates m (C.node m) := by
  rcases m with ⟨p,t,h⟩
  cases p with
  | active =>
    cases rel with
    | atCut pos => cases pos with | active r => exact .atCut (.active (ok.respects.terms r))
  | parked =>
    cases rel with
    | atCut pos => cases pos with
      | parked r f => exact .atCut (.parked (ok.respects.encode r) (ok.respects.frames f))

/-- The saved frames have an origin in a well-typed active computation.
    This witness is for the proof only. A host event can change the ledger
    during the wait, so the witness must apply to the current owner. -/
def Origin (S : View V) (I : Interface V) (P : Program V) (slots : Installed.Slots)
    (loans : Lifetime.Loans) (initial : List Sequence.Resource) (Z : Port V)
    (h : Installed.Host) : Focus V → Prop
  | .active _ => True
  | .parked o x ks => ∃ s p, Physical slots loans initial s h ∧
      Typed I [] Z.effects s p Z.result Z.finish ∧ Terms S.Same p p ∧ Exposed P p o x ks

theorem origin_step (safe : Safe I world slots loans initial Z m)
    (diag : Nodes S.Same m m) (fromCut : S.Origin I P slots loans initial Z m.host m.focus)
    (step : Move P g loans m l n) : S.Origin I P slots loans initial Z n.host n.focus := by
  cases step with
  | reduce | resume | poll => trivial
  | save seen =>
    obtain ⟨_,s,phys,body⟩ := safe
    cases diag with
    | atCut pos => cases pos with
      | active r => exact ⟨s,_,phys,body,r,seen⟩
  | @host _ _ _ f _ obs =>
    cases f with
    | active => trivial
    | parked =>
      obtain ⟨s,p,phys,body,r,seen⟩ := fromCut
      exact ⟨s,p,phys.host obs,body,r,seen⟩

theorem origin (env : S.Admits P) (gate : S.Permits g)
    (code : Guarded word I P) (valid : g.Valid I world)
    (safe : Safe I world slots loans initial Z m) (diag : Nodes S.Same m m)
    (fromCut : S.Origin I P slots loans initial Z m.host m.focus)
    (run : Run P g loans m ls n) :
    Safe I world slots loans initial Z n ∧ Nodes S.Same n n ∧
    S.Origin I P slots loans initial Z n.host n.focus := by
  induction run with
  | nil => exact ⟨safe,diag,fromCut⟩
  | @cons _ l _ _ _ move _ ih =>
    refine ih (move.preserves_guarded code valid safe) ?_ (origin_step safe diag fromCut move)
    have r := Relational.step (loans := loans) env.programs gate.gates diag (S.label l)
    rw [move.advance] at r
    cases r with | both h => exact h

theorem Keeps.safe (ok : S.Keeps C) (env : S.Admits P) (code : Guarded word I P)
    {m : Node V W} (alive : Safe I world slots loans initial Z m)
    (diag : Nodes S.Same m m) (fromCut : S.Origin I P slots loans initial Z m.host m.focus) :
    Safe ((S.image C).signature I) world slots loans initial ((S.image C).port Z) (C.node m) := by
  obtain ⟨now,s,phys,active⟩ := alive
  rcases m with ⟨focus,t,h⟩
  cases focus with
  | active =>
    cases diag with
    | atCut pos => cases pos with
      | active r =>
        exact ⟨now,s,phys,(S.image C).typed (Γ := []) (A := Z.result) active
          (ok.respects.terms r)⟩
  | parked =>
    obtain ⟨u,p,live,body,r,seen⟩ := fromCut
    obtain ⟨_,captured⟩ := C.exposed seen
    have target := (S.image C).typed body (ok.respects.terms r)
    have guarded := (S.image C).guarded code (ok.respects.programs env.programs)
    obtain ⟨_,row,hole⟩ := captured.cut guarded target
    have input := (seen.cut code body).1
    exact ⟨now,u,live,⟨_,input,ok _⟩,row,hole⟩

/-- A single theorem for compilation at entry (empty prefix) and conversion
    during execution. No target typing assumption or replay is needed. -/
theorem replace {t : Clock W} {A : SortOf V}
    (ok : S.Keeps C) (env : S.Admits P) (gate : S.Permits g)
    (readout : S.Public out) (code : Guarded word I P) (valid : g.Valid I world)
    (now : world t.world) (physical : Physical slots loans initial s h)
    (body : S.Client I [A] s Z p) (input : A x)
    (past : Run P g loans ⟨.active (p.sub (single x)),t,h⟩ prior m)
    (future : List (Label U W)) :
    let L := S.image C
    let Q := C.program P
    let f := C.gate g
    let readTarget := Relational.read Q (out ∘ C.decode)
    let ls := future.map C.decodeLabel
    let n := C.node m
    Safe (L.signature I) world slots loans initial (L.port Z) n ∧
    read P out m = readTarget n ∧
    ((execute P g loans m ls = none ∧ execute Q f loans n future = none) ∨
      ∃ u v, Run P g loans m ls u ∧ Run Q f loans n future v ∧
        Safe I world slots loans initial Z u ∧
        Safe (L.signature I) world slots loans initial (L.port Z) v ∧
        Frontier P g loans Z u ∧ Frontier Q f loans (L.port Z) v ∧
        Nodes L.relates u v ∧ read P out u = readTarget v) := by
  have start : Safe I world slots loans initial Z ⟨.active (p.sub (single x)),t,h⟩ :=
    ⟨now,s,physical,body.typed.beta input⟩
  have term := (terms body.allowed).sub (single_env (S.stable.refl x))
  obtain ⟨alive,diag,fromCut⟩ := origin env gate code valid start (.atCut (.active term))
    trivial past
  have target := ok.safe env code alive diag fromCut
  have rel := ok.related diag
  have prog := ok.respects.programs env.programs
  have gates := ok.respects.gates gate.gates
  have covers : ∀ v, (S.image C).relates (C.decode v) v := fun _ => S.stable.refl _
  have reads : ∀ a b, (S.image C).relates a b → out a = (out ∘ C.decode) b :=
    fun _ _ r => readout _ _ r
  refine ⟨target,rel.read_eq prog reads,?_⟩
  have checked := (S.image C).guarded code prog
  have law := (S.image C).valid (fun y => ⟨_,covers y⟩) gates valid
  rcases typed_cut prog gates code checked valid law alive target rel
      (C.history covers future) with refused | ⟨u,v,left,right,r,a,b,i,j⟩
  · exact .inl refused
  · exact .inr ⟨u,v,left,right,a,b,i,j,r,r.read_eq prog reads⟩

end View
end Koto.Kernel
