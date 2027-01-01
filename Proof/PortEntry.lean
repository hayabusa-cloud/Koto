import Proof.PortFrames

/-! The serialized owner can validate all incoming transfers against a
    single snapshot before consuming any. A worker sees only the installed
    words. The address of a provider slot never travels over the wire. -/
namespace Koto.Port.Native.Entry

structure Ticket where
  cell : Nat
  generation : Nat
  deriving DecidableEq

structure Offer where
  recipient : Nat
  generation : Nat
  word : UInt32
  deriving DecidableEq

/-- Only entries currently in transit are present. -/
abbrev Table := Nat → Option Offer

def clear (s : Table) (i : Nat) : Table := fun j => if j = i then none else s j

def Ready (s : Table) (role : Nat) (ts : List Ticket) : Prop :=
  (ts.map Ticket.cell).Nodup ∧
    ∀ t ∈ ts, ∃ w, s t.cell = some ⟨role,t.generation,w⟩

/-- Sequential acceptance invalidates every copy with the same cell
    before processing the tail, even if its generation differs. -/
inductive Take (role : Nat) : Table → List Ticket → List UInt32 → Table → Prop where
  | nil : Take role s [] [] s
  | cons (offer : s t.cell = some ⟨role,t.generation,w⟩)
      (tail : Take role (clear s t.cell) ts ws u) :
      Take role s (t :: ts) (w :: ws) u

private theorem head {s : Table} {role t ts} :
    Ready s role (t :: ts) ↔
      (∃ w, s t.cell = some ⟨role,t.generation,w⟩) ∧ Ready (clear s t.cell) role ts := by
  simp only [Ready,List.map_cons,List.nodup_cons,List.forall_mem_cons]
  constructor
  · rintro ⟨⟨fresh,once⟩,h,rest⟩
    refine ⟨h,once,fun a member => ?_⟩
    have ne : a.cell ≠ t.cell := fun eq => fresh (List.mem_map.mpr ⟨a,member,eq⟩)
    simpa [clear,ne] using rest a member
  · rintro ⟨h,once,rest⟩
    refine ⟨⟨?_,once⟩,h,?_⟩
    · intro m
      obtain ⟨a,member,eq⟩ := List.mem_map.mp m
      simpa [clear,eq] using rest a member
    · intro a member
      by_cases eq : a.cell = t.cell <;> simpa [clear,eq] using rest a member

theorem ready_iff (s : Table) (role : Nat) (ts : List Ticket) :
    Ready s role ts ↔ ∃ ws u, Take role s ts ws u := by
  induction ts generalizing s with
  | nil => exact ⟨fun _ => ⟨[],s,.nil⟩,fun _ => by simp [Ready]⟩
  | cons t ts ih =>
    rw [head,ih]
    constructor
    · rintro ⟨⟨w,offer⟩,ws,u,tail⟩
      exact ⟨w::ws,u,.cons offer tail⟩
    · rintro ⟨_,_,h⟩
      cases h with
      | cons offer tail => exact ⟨⟨_,offer⟩,_,_,tail⟩

theorem Take.consumed {s role ts ws u} (h : Take role s ts ws u) (i : Nat) :
    u i = if i ∈ ts.map Ticket.cell then none else s i := by
  induction h with
  | nil => simp
  | @cons s ts ws u t w _ _ ih =>
    rw [ih]
    by_cases eq : i = t.cell <;> simp [clear,eq]

theorem Take.position {s role ts ws u} (h : Take role s ts ws u)
    {i : Nat} {t : Ticket} (ticket : ts[i]? = some t) :
    ∃ w, ws[i]? = some w ∧ s t.cell = some ⟨role,t.generation,w⟩ := by
  induction h generalizing i with
  | nil => simp at ticket
  | @cons s ts ws u a w offer _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at ticket
      subst t
      exact ⟨w,rfl,offer⟩
    | succ i =>
      obtain ⟨v,get,eq⟩ := ih (i := i) ticket
      simp only [clear] at eq
      split at eq
      · contradiction
      · exact ⟨v,get,eq⟩

/-- Entry uses declaration order. In particular an input cannot silently
    be optimized into a draft with no acquire instruction. -/
def valid (rs : List Row) (p : Interface) : Bool :=
  p.inputs.all (fun r => r.kind == .buffer && (loan rs r).isNone) &&
    p.inputs.map Sequence.Resource.name == List.range p.inputs.length

theorem install {s role ts ws u} (moved : Take role s ts ws u)
    {rs : List Row} {p : Interface} (checked : valid rs p)
    (size : ts.length = p.inputs.length)
    {width : Nat} (cs : List Call) (fits : p.inputs.length ≤ width)
    {i : Nat} {r : Sequence.Resource} (slot : p.inputs[i]? = some r) :
    let bank := Frames.layout width cs p.inputs.length
    bank.addr r.name < width ∧ ∃ (t : Ticket) (w : UInt32), ts[i]? = some t ∧ s t.cell = some ⟨role,t.generation,w⟩ ∧
      ws[bank.addr r.name]? = some w ∧ u t.cell = none ∧ loan rs r = none := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at checked
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp slot
  have eq := congrArg (fun a => a[i]?) checked.2
  simp only [List.getElem?_map,slot,Option.map_some,List.getElem?_range lt,Option.some.injEq] at eq
  have enough : i < ts.length := by rwa [size]
  let t := ts[i]
  have ticket : ts[i]? = some t := List.getElem?_eq_getElem enough
  obtain ⟨w,get,offer⟩ := moved.position ticket
  have addr : (Frames.layout width cs p.inputs.length).addr r.name = i := by
    simp [Frames.layout,Target.Layout.addr,eq,List.getElem?_append_left
      (show i < (List.range p.inputs.length).length by simpa using lt),List.getElem?_range lt]
  dsimp only
  rw [addr]
  refine ⟨Nat.lt_of_lt_of_le lt fits,t,w,ticket,offer,get,?_,(checked.1 r (List.mem_of_getElem? slot)).2⟩
  rw [moved.consumed,ite_eq_left (List.mem_map_of_mem (List.mem_of_getElem? ticket))]


/-- Replay derives both the destination role and arity from the linked
    interface, including the transfer loop that fills the initial cells. -/
def render (index count : Nat) : String :=
  "const Recipient = " ++ toString (index + 1) ++ "\n" ++ r#"
// Inputs holds one addressed transfer per buffer in declaration order.
type Inputs ["# ++ toString count ++ r#"]custody.Transfer[uint32]

// Open binds the named peers, then takes all inputs on the owner goroutine.
// Keep ctx alive through Shutdown. A listen:// address invokes announce
// before waiting for peers. A failed Open consumes no transfers.
func Open(ctx context.Context, addresses map[string]string, announce func(string) error, in Inputs) (Session, Worker, error) {
	if !custody.CanTakeAll(Recipient, in[:]) {
		return Session{}, Worker{}, urex.ErrInvalidParam
	}
	h, err := openSession(ctx, addresses, announce)
	if err != nil {
		return Session{}, Worker{}, err
	}
	// Setup can call host code. Revalidate before moving the first word.
	var words [len(in)]uint32
	if !custody.TakeAll(Recipient, in[:], words[:]) {
		return Session{}, Worker{}, errors.Join(urex.ErrInvalidParam, h.shutdown())
	}
	for i, word := range words {
		h.frames[i].word = word
	}
	return Session{h}, Worker{h.current}, nil
}
"#

end Koto.Port.Native.Entry
