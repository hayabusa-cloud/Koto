import RipplePolicy

/-! Compiling a stream of local reactions. A receiver knows its next
load address, and each producer directly writes the chosen word. No
generation or retirement message appears on the wire. -/
namespace Koto.RipplePorts
open RippleCut RippleClock RippleClock.Event RippleBank

structure Program (A V W R : Type) [DecidableEq A] where
  src : Nat → A → A
  dst : Nat → A → A
  back : ∀ r i, src r (dst r i) = i
  forth : ∀ r i, dst r (src r i) = i
  guaranteed : A → Nat → Nat
  sound : ∀ i r, guaranteed i r ≤ left src i r
  /-- A certified binding may change while a word is pending.
  Ordinary static programs use the canonical online allocator. -/
  binding : ∀ i, { a : Nat → Nat // ∀ n, Separate (guaranteed i) n a } :=
    fun i => ⟨pick (guaranteed i),separates _⟩
  initial : A → V
  send : Nat → A → V → W
  apply : Nat → A → V → W → V × R

variable {A V W R : Type} [DecidableEq A] (p : Program A V W R)

/-- The application computes in simultaneous waves. A sender can
react to all previously installed local state. -/
def value : Nat → A → V
  | 0 => p.initial
  | r+1 => fun i =>
    let v := value r
    let j := p.src r i
    (p.apply r i (v i) (p.send r j (v j))).1

def frame (r : Nat) (i : A) := p.send r i (value p r i)
def result (r : Nat) (i : A) := p.apply r i (value p r i) (frame p r (p.src r i))
def reply : Event A → Option R
  | post _ _ => none
  | take r i => some (result p r i).2

structure State (A V W : Type) where
  pc : A → Nat
  localVal : A → V
  inbox : A → Nat → Option W

def start : State A V W := ⟨fun _ => 0,p.initial,fun _ _ => none⟩

def site : Event A → A
  | post _ i | take _ i => i

def address (i : A) := (p.binding i).val

def put {X : Type} (f : A → X) (i : A) (x : X) : A → X :=
  fun j => if j = i then x else f j

def write (m : A → Nat → Option W) (i : A) (a : Nat) (v : Option W) :=
  fun j b => if j = i ∧ b = a then v else m j b

variable (x : State A V W)

/-- Firing is based on a local program counter and occupancy alone.
In particular the producer never checks the previous occupant. -/
def Enabled : Event A → Prop
  | post r i => x.pc i = 2*r
  | take r i => x.pc i = 2*r+1 ∧ (x.inbox i (address p i r)).isSome

def increment (i : A) := put x.pc i (x.pc i+1)

def postAt (r : Nat) (i : A) : State A V W :=
  let j := p.dst r i
  ⟨increment x i,x.localVal,
    write x.inbox j (address p j r) (some (p.send r i (x.localVal i)))⟩

def takeAt (r : Nat) (i : A) (word : W) : State A V W :=
  ⟨increment x i,put x.localVal i (p.apply r i (x.localVal i) word).1,
    write x.inbox i (address p i r) none⟩

/-- An actual receive carries only its data. -/
inductive Step : Event A → State A V W → Option R → Prop where
  | send (r i) : x.pc i = 2*r → Step (post r i) (postAt p x r i) none
  | recv (r i w) : x.pc i = 2*r+1 → x.inbox i (address p i r) = some w →
      Step (take r i) (takeAt p x r i w) (some (p.apply r i (x.localVal i) w).2)

inductive Exec : State A V W → List (Event A) → State A V W → List (Option R) → Prop where
  | nil (t) : Exec t [] t []
  | cons {a t y o as z os} : Step p t a y o → Exec y as z os → Exec t (a::as) z (o::os)

variable (s : Seen (Event A))

def Holds := ∀ i a w, x.inbox i a = some w ↔
  ∃ r, pending p.src i s r ∧ address p i r = a ∧ frame p r (p.src r i) = w

structure Related : Prop where
  closed : Closed (Dep p.src) s
  cursor : ∀ e, s e ↔ rank e < x.pc (site e)
  memory : Holds p x s
  state : ∀ i, x.localVal i = value p (x.pc i / 2) i

theorem initial : Related p (start p) empty := by
  constructor
  · exact fun _ _ h => False.elim h
  · intro e; simp [start,empty]
  · intro i a w; simp [start,pending,empty]
  intro i; simp [start,value]

theorem apart (cl : Closed (Dep p.src) s) (i r : Nat) (j : A)
    (old : ¬ s (take i j)) (later : i < r)
    (issued : s (post r (p.src r j))) : address p j i ≠ address p j r := by
  have le : left p.src j r ≤ i := Nat.le_of_not_gt fun lt =>
    old (forced _ _ _ cl issued i lt)
  exact (p.binding j).property (r+1) _ _ later (Nat.lt_succ_self _)
    (Nat.le_trans (p.sound j r) le)


theorem noAlias (cl : Closed (Dep p.src) s) (i : A) (r q : Nat)
    (a : pending p.src i s r) (b : pending p.src i s q)
    (same : address p i r = address p i q) : r = q := by
  rcases Nat.lt_trichotomy r q with h|h|h
  · exact False.elim (apart p s cl r q i a.2 h b.1 same)
  · exact h
  exact False.elim (apart p s cl q r i b.2 h a.1 same.symm)

theorem readAt (rel : Related p x s) (r : Nat) (i : A)
    (atTake : x.pc i = 2*r+1) (w : W) :
    x.inbox i (address p i r) = some w ↔
      s (post r (p.src r i)) ∧ frame p r (p.src r i) = w := by
  have openCell : ¬ s (take r i) := by simp [rel.cursor,rank,site,atTake]
  rw [rel.memory]
  constructor
  · rintro ⟨q,a,same,eq⟩
    have e : q = r := by
      rcases Nat.lt_trichotomy q r with lt|e|lt
      · have missing := a.2
        simp only [rel.cursor,rank,site,atTake] at missing
        omega
      · exact e
      exact False.elim (apart p s rel.closed r q i openCell lt a.1 same.symm)
    subst q
    exact ⟨a.1,eq⟩
  rintro ⟨sent,eq⟩
  exact ⟨r,⟨sent,openCell⟩,rfl,eq⟩

theorem freeAt (rel : Related p x s) (r : Nat) (i : A)
    (go : Ready (Dep p.src) s (post r i)) :
    x.inbox (p.dst r i) (address p (p.dst r i) r) = none := by
  cases h : x.inbox (p.dst r i) (address p (p.dst r i) r) with
  | none => rfl
  | some w =>
    obtain ⟨q,a,eq,_⟩ := (rel.memory _ _ _).mp h
    let u := RippleCut.insert s (post r i)
    have now : pending p.src (p.dst r i) u r := by
      rw [pending,p.back]
      exact ⟨.inl rfl,by
        rintro (e|got)
        · contradiction
        apply go.1
        simpa only [p.back] using rel.closed _ _ got (.remote _ _)⟩
    have thenLive : pending p.src (p.dst r i) u q :=
      ⟨.inr a.1,by rintro (e|e); contradiction; exact a.2 e⟩
    have e := noAlias p u (extend rel.closed go) _ _ _ thenLive now eq
    subst q
    exact False.elim (go.1 (by simpa only [p.back] using a.1))

theorem postMemory (rel : Related p x s) (r : Nat) (i : A)
    (go : Ready (Dep p.src) s (post r i)) (pc : x.pc i = 2*r) :
    Holds p (postAt p x r i) (RippleCut.insert s (post r i)) := by
  let j := p.dst r i
  have notYet : ¬ s (take r j) := by
    intro h
    apply go.1
    simpa only [j,p.back] using rel.closed _ _ h (.remote _ _)
  intro d a w
  have fresh := freeAt p x s rel r i go
  have val : p.send r i (x.localVal i) = frame p r i := by
    simp [rel.state,pc,frame]
  simp only [postAt,write,val]
  constructor
  · split
    next h =>
      obtain ⟨rfl,rfl⟩ := h
      intro eq
      refine ⟨r,?_,rfl,?_⟩
      · simpa [pending,RippleCut.insert,p.back] using notYet
      simpa [p.back] using eq
    intro eq
    obtain ⟨q,b,u,v⟩ := (rel.memory _ _ _).mp eq
    exact ⟨q,⟨.inr b.1,by rintro (e|e); contradiction; exact b.2 e⟩,u,v⟩
  rintro ⟨q,⟨(e|sent),unread⟩,rfl,eq⟩
  · cases e
    simp [p.forth,eq]
  have old := (rel.memory _ _ _).mpr ⟨q,⟨sent,fun h => unread (.inr h)⟩,rfl,eq⟩
  split
  next h =>
    obtain ⟨rfl,u⟩ := h
    rw [u,fresh] at old
    contradiction
  exact old


theorem takeMemory (rel : Related p x s) (r : Nat) (i : A) (w : W)
    (go : Ready (Dep p.src) s (take r i)) :
    Holds p (takeAt p x r i w) (RippleCut.insert s (take r i)) := by
  have now : pending p.src i s r := ⟨go.2 _ (.remote _ _),go.1⟩
  intro d a v
  simp only [takeAt,write]
  constructor
  · split
    · intro e; contradiction
    next miss =>
      intro h
      obtain ⟨q,b,u,e⟩ := (rel.memory _ _ _).mp h
      refine ⟨q,⟨.inr b.1,?_⟩,u,e⟩
      rintro (g|g)
      · cases g; exact miss ⟨rfl,u.symm⟩
      exact b.2 g
  rintro ⟨q,⟨(h|sent),unread⟩,rfl,eq⟩
  · contradiction
  have old : pending p.src d s q := ⟨sent,fun h => unread (.inr h)⟩
  split
  next h =>
    obtain ⟨rfl,u⟩ := h
    have e := noAlias p s rel.closed _ _ _ old now u
    subst q
    exact False.elim (unread (.inl rfl))
  exact (rel.memory _ _ _).mpr ⟨q,old,rfl,eq⟩

theorem ready (rel : Related p x s) (e) :
    Enabled p x e ↔ Ready (Dep p.src) s e := by
  cases e with
  | post r i =>
    constructor
    · intro pc
      simp only [Enabled] at pc
      refine ⟨by simp [rel.cursor,rank,site,pc],?_⟩
      intro a edge
      cases edge
      simp only [rel.cursor,rank,site,pc]
      omega
    rintro ⟨miss,next⟩
    simp only [rel.cursor,rank,site] at miss
    unfold Enabled
    cases r with
    | zero => omega
    | succ r =>
      have old := next _ (.next _ _)
      simp only [rel.cursor,rank,site] at old
      omega
  | take r i =>
    constructor
    · rintro ⟨pc,h⟩
      obtain ⟨w,u⟩ := Option.isSome_iff_exists.mp h
      refine ⟨by simp [rel.cursor,rank,site,pc],?_⟩
      intro a edge
      cases edge with
      | own => simp [rel.cursor,rank,site,pc]
      | remote => exact ((readAt _ _ _ rel r i pc w).mp u).1
    rintro ⟨miss,next⟩
    have prev := next _ (.own _ _)
    simp only [rel.cursor,rank,site] at miss prev
    have pc : x.pc i = 2*r+1 := by omega
    exact ⟨pc,Option.isSome_iff_exists.mpr
      ⟨_,(readAt _ _ _ rel r i pc _).mpr ⟨next _ (.remote _ _),rfl⟩⟩⟩


section
open RipplePolicy
variable {C O : Type} (o : Observation C O) (family : C → Program A V W R)
  (low : A → C → Nat → Nat)
  (e : ∀ i, Envelope o (fun c => (family c).src) i (low i))

/-- Recompile a family to the information actually available for
addressing. Route selection and application reactions are unchanged. -/
def specialize (c : C) : Program A V W R :=
  {family c with
    guaranteed := fun i => low i c
    sound := fun i r => (e i).least c c r rfl
    binding := fun i => ⟨pick (low i c),separates _⟩}

theorem localAddress (i : A) :
    Adapted o (fun c => address (specialize o family low e c) i) :=
  causal _ _ (visible _ _ _ (e i))

theorem unchanged (c : C) (r : Nat) :
    value (specialize o family low e c) r = value (family c) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [value,value,ih];rfl

theorem sameReply (c : C) (a : Event A) :
    reply (specialize o family low e c) a = reply (family c) a := by
  cases a with
  | post => rfl
  | take r i => simp only [reply,result,frame,unchanged];rfl

end

end Koto.RipplePorts
