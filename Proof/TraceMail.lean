import Init

/-! Positive evidence for recurrent publication. A local rule receives
only a view and an ordered list of tokens. Different occurrences, old
messages and different modes may have the same representation. -/
namespace Koto.TraceMail

variable {P X M N Y A W I : Type}

abbrev Rule (X M Y : Type) := X → List M → Y → Prop
abbrev Law (P Y : Type) := P → Y → Prop

structure Sensor (P X M : Type) where
  view : P → X
  low : P → M → Prop
  high : P → M → Prop
  sub : ∀ p z, low p z → high p z

def From (s : M → Prop) (m : List M) := ∀ z ∈ m, s z

variable {d : Sensor P X M} {f g : Law P Y} {r : Rule X M Y}
  {v u : P → Prop} {p q : P} {x : X} {m l : List M} {y : Y}

/-- A low token is available for a witness. A high token could arrive.
Neither absence nor multiplicity can be used as a reliable test. -/
def Fits (v : P → Prop) (f : Law P Y) (d : Sensor P X M) (r : Rule X M Y) :=
  ∀ p, v p → ∀ y,
    (f p y → ∃ m, From (d.low p) m ∧ r (d.view p) m y) ∧
    (∀ m, From (d.high p) m → r (d.view p) m y → f p y)

def allow (v : P → Prop) (f : Law P Y) (d : Sensor P X M) : Rule X M Y :=
  fun x m y => ∀ q, v q → d.view q = x → From (d.high q) m → f q y

def Separate (v : P → Prop) (f : Law P Y) (d : Sensor P X M) :=
  ∀ p, v p → ∀ y, f p y → ∃ m, From (d.low p) m ∧
    ∀ q, v q → d.view q = d.view p → ¬f q y → ∃ z ∈ m, ¬d.high q z

theorem upward (inc : m ⊆ l) (ok : allow v f d x m y) : allow v f d x l y :=
  fun q a eq h => ok q a eq (fun z t => h z (inc t))

theorem greatest (h : Fits v f d r) (act : r x m y) : allow v f d x m y :=
  fun q a e t => (h q a y).2 m t (e.symm ▸ act)

theorem necessary (h : Fits v f d r) : Separate v f d := by
  intro p a y t
  obtain ⟨m,w,act⟩ := (h p a y).1 t
  refine ⟨m,w,fun q b eq no => ?_⟩
  apply Classical.byContradiction
  intro miss
  exact no (greatest h act q b eq (fun z i => Classical.byContradiction
    (fun bad => miss ⟨z,i,bad⟩)))

theorem realize (s : Separate v f d) : Fits v f d (allow v f d) := by
  intro p a y
  refine ⟨fun t => ?_,fun _ h act => act p a rfl h⟩
  obtain ⟨m,w,hit⟩ := s p a y t
  refine ⟨m,w,fun q b eq old => ?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨z,i,miss⟩ := hit q b eq no
  exact miss (old z i)

theorem synthesis : (∃ r, Fits v f d r) ↔ Separate v f d :=
  ⟨fun ⟨_,h⟩ => necessary h,fun s => ⟨_,realize s⟩⟩

/-- A finite basis at each position suffices. The space of alternative
histories can still be infinite. -/
def Basis (v : P → Prop) (d : Sensor P X M) :=
  ∀ p, v p → ∃ m : List M, ∀ z, z ∈ m ↔ d.low p z

def Distinguishes (v : P → Prop) (f : Law P Y) (d : Sensor P X M) :=
  ∀ p q, v p → v q → d.view q = d.view p → ∀ y, f p y → ¬f q y →
    ∃ z, d.low p z ∧ ¬d.high q z

theorem pairwise (s : Separate v f d) : Distinguishes v f d := by
  intro p q a b eq y yes no
  obtain ⟨m,w,h⟩ := s p a y yes
  obtain ⟨z,i,t⟩ := h q b eq no
  exact ⟨z,w z i,t⟩

theorem finite (cover : Basis v d) :
    (∃ r, Fits v f d r) ↔ Distinguishes v f d := by
  rw [synthesis]
  refine ⟨pairwise,fun h p a y yes => ?_⟩
  obtain ⟨m,t⟩ := cover p a
  refine ⟨m,fun z e => (t z).mp e,fun q b eq no => ?_⟩
  obtain ⟨z,i,w⟩ := h p q a b eq y yes no
  exact ⟨z,(t z).mpr i,w⟩

/-- The compiler may combine two independently synthesized controllers.
Both consume the same delivered prefix. -/
theorem meet (s : Separate v f d) (t : Separate u g d)
    {w : P → Prop} (sub : ∀ p, w p → v p ∧ u p) :
    Fits w (fun p y => f p y ∧ g p y) d
      (fun x m y => allow v f d x m y ∧ allow u g d x m y) := by
  intro p a y
  have h := realize s p (sub p a).1 y
  have k := realize t p (sub p a).2 y
  refine ⟨fun z => ?_,fun m l z => ⟨h.2 m l z.1,k.2 m l z.2⟩⟩
  obtain ⟨m,j,e⟩ := h.1 z.1
  obtain ⟨l,i,b⟩ := k.1 z.2
  exact ⟨m ++ l,fun x r => (List.mem_append.mp r).elim (j x) (i x),
    upward (fun _ => List.mem_append_left _) e,upward (fun _ => List.mem_append_right _) b⟩

/-- A shared physical representation may conflate different messages. -/
def encode (d : Sensor P X M) (code : M → N) : Sensor P X N where
  view := d.view
  low p z := ∃ a, d.low p a ∧ code a = z
  high p z := ∃ a, d.high p a ∧ code a = z
  sub p _ := fun ⟨a,t,e⟩ => ⟨a,d.sub p a t,e⟩

theorem coded (cover : Basis v d) (code : M → N) :
    (∃ r, Fits v f (encode d code) r) ↔
      ∀ p q, v p → v q → d.view q = d.view p → ∀ y, f p y → ¬f q y →
        ∃ a, d.low p a ∧ ∀ b, d.high q b → code b ≠ code a := by
  have base : Basis v (encode d code) := by
    intro p h
    obtain ⟨m,t⟩ := cover p h
    exact ⟨m.map code,fun z => by simp [encode,t]⟩
  rw [finite base]
  constructor
  · intro h p q a b eq y yes no
    obtain ⟨_,⟨x,z,rfl⟩,miss⟩ := h p q a b eq y yes no
    exact ⟨x,z,fun k t e => miss ⟨k,t,e⟩⟩
  intro h p q a b eq y yes no
  obtain ⟨x,z,miss⟩ := h p q a b eq y yes no
  exact ⟨code x,⟨x,z,rfl⟩,fun ⟨k,t,e⟩ => miss k t e⟩

section Service

/-- A family of invocations can be held while the mode changes. A
finite stock of token types covers it if every mode has a witness from
that stock. Different modes need not use the same witness. -/
def Covers (Q : P → Prop) (d : Sensor P X M) (r : Rule X M Y) (y : Y) :=
  ∃ stock : List M, ∀ p, Q p → ∃ m, m ⊆ stock ∧ From (d.low p) m ∧ r (d.view p) m y

/-- Eventually each fixed finite sample is available whenever promised
in the current mode. There need be no common bound over all tokens. -/
def Service (d : Sensor P X M) (mode : Nat → P) (mail : Nat → List M) :=
  ∀ z, ∃ n, ∀ t, n ≤ t → d.low (mode t) z → z ∈ mail t

def Settles (Q : P → Prop) (d : Sensor P X M) (r : Rule X M Y) (y : Y) :=
  ∀ mode mail, (∀ t, Q (mode t)) → Service d mode mail →
    ∃ n, ∀ t, n ≤ t → ∃ m, m ⊆ mail t ∧ r (d.view (mode t)) m y

variable {Q : P → Prop}

theorem eventually_ready (h : Covers Q d r y) : Settles Q d r y := by
  obtain ⟨stock,test⟩ := h
  intro mode mail fixed served
  have collect : ∀ l : List M, ∃ n, ∀ t, n ≤ t → ∀ z ∈ l,
      d.low (mode t) z → z ∈ mail t := by
    intro l
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons z l ih =>
      obtain ⟨n,a⟩ := served z
      obtain ⟨k,b⟩ := ih
      refine ⟨max n k,fun t le x mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl|u
      · exact a t (Nat.le_trans (Nat.le_max_left _ _) le)
      exact b t (Nat.le_trans (Nat.le_max_right _ _) le) _ u
  obtain ⟨n,u⟩ := collect stock
  refine ⟨n,fun t le => ?_⟩
  obtain ⟨m,sub,w,act⟩ := test _ (fixed t)
  exact ⟨m,fun z i => u t le z (sub i) (w z i),act⟩

/-- Diagonal necessity uses only an exhaustion of tokens promised
somewhere in Q. It places no cardinality condition on modes. -/
theorem service_iff (scan : Nat → List M)
    (exhaust : ∀ p, Q p → ∀ z, d.low p z → ∃ n, ∀ t, n ≤ t → z ∈ scan t) :
    Settles Q d r y ↔ Covers Q d r y := by
  classical
  refine ⟨fun settles => ?_,eventually_ready⟩
  apply Classical.byContradiction
  intro bad
  have fail : ∀ n, ∃ p, Q p ∧ ¬∃ m, m ⊆ scan n ∧ From (d.low p) m ∧ r (d.view p) m y := by
    intro n
    apply Classical.byContradiction
    intro no
    apply bad
    refine ⟨scan n,fun p h => ?_⟩
    apply Classical.byContradiction
    intro block
    exact no ⟨p,h,block⟩
  obtain ⟨mode,stuck⟩ := Classical.axiomOfChoice fail
  let mail (t : Nat) := (scan t).filter (fun z => decide (d.low (mode t) z))
  have serves : Service d mode mail := by
    intro z
    by_cases used : ∃ p, Q p ∧ d.low p z
    · obtain ⟨p,h,need⟩ := used
      obtain ⟨n,a⟩ := exhaust p h z need
      exact ⟨n,fun t le u => List.mem_filter.mpr ⟨a t le,decide_eq_true u⟩⟩
    exact ⟨0,fun t _ need => (used ⟨_,(stuck t).1,need⟩).elim⟩
  obtain ⟨n,b⟩ := settles mode mail (fun t => (stuck t).1) serves
  obtain ⟨m,sub,act⟩ := b n (Nat.le_refl n)
  exact (stuck n).2 ⟨m,fun _ i => (List.mem_filter.mp (sub i)).1,
    fun _ i => of_decide_eq_true (List.mem_filter.mp (sub i)).2,act⟩

theorem finite_modes (h : Fits v f d r) (modes : List P)
    (all : ∀ p, Q p → p ∈ modes ∧ v p ∧ f p y) : Settles Q d r y := by
  apply eventually_ready
  have stocks : ∀ ps : List P, ∃ stock : List M, ∀ p ∈ ps, Q p →
      ∃ m, m ⊆ stock ∧ From (d.low p) m ∧ r (d.view p) m y := by
    intro ps
    induction ps with
    | nil => exact ⟨[],by simp⟩
    | cons p ps ih =>
      obtain ⟨l,t⟩ := ih
      by_cases a : Q p
      · obtain ⟨m,w,act⟩ := (h p (all p a).2.1 y).1 (all p a).2.2
        refine ⟨m ++ l,fun q u b => ?_⟩
        rcases List.mem_cons.mp u with rfl|i
        · exact ⟨m,fun _ => List.mem_append_left _,w,act⟩
        obtain ⟨k,sub,c⟩ := t _ i b
        exact ⟨k,fun _ z => List.mem_append_right _ (sub z),c⟩
      exact ⟨l,fun q u b => t _ ((List.mem_cons.mp u).resolve_left
        (fun e => a (e ▸ b))) b⟩
  obtain ⟨l,t⟩ := stocks modes
  exact ⟨l,fun p a => t p (all p a).1 a⟩

end Service

section Histories

structure Position (W I Y : Type) where
  input : W
  history : List (I × Y)
  owner : I

abbrev Step (W I Y : Type) := Law (Position W I Y) Y

/-- An opportunity is an external invocation, independent of the
proposed answer. Occurrences and even complete answers can repeat. -/
inductive Run (openAt : Position W I Y → Prop) (s : Step W I Y) (w : W) :
    List (I × Y) → Prop
  | start : Run openAt s w []
  | send {l i y} : Run openAt s w l → openAt ⟨w,l,i⟩ → s ⟨w,l,i⟩ y →
      Run openAt s w ((i,y)::l)

variable {o : Position W I Y → Prop} {s t : Step W I Y}
  {sensor : Sensor (Position W I Y × A) X M}

def active (o : Position W I Y → Prop) (s : Step W I Y) (p : Position W I Y × A) :=
  Run o s p.1.input p.1.history ∧ o p.1

def demand (s : Step W I Y) : Law (Position W I Y × A) Y := fun p => s p.1

theorem run_iff :
    (∀ w l, Run o s w l ↔ Run o t w l) ↔
    ∀ p, Run o s p.input p.history → o p → ∀ y, s p y ↔ t p y := by
  constructor
  · intro eq p run offer y
    obtain ⟨w,l,i⟩ := p
    constructor
    · intro a
      have h := (eq _ _).mp (.send run offer a)
      cases h with | send _ _ act => exact act
    intro a
    have h := (eq _ _).mpr (.send ((eq w l).mp run) offer a)
    cases h with | send _ _ act => exact act
  intro h w l
  constructor
  · intro r
    induction r with
    | start => exact .start
    | send r a z ih => exact .send ih a ((h _ r a _).mp z)
  intro r
  induction r with
  | start => exact .start
  | send _ a z ih => exact .send ih a ((h _ ih a _).mpr z)

def execute (sensor : Sensor (Position W I Y × A) X M)
    (pick : Position W I Y → A) (pool : Position W I Y → M → Prop)
    (rule : Position W I Y → Rule X M Y) : Step W I Y :=
  fun p y => ∃ m, From (pool p) m ∧ rule p (sensor.view (p,pick p)) m y

def Between (sensor : Sensor (Position W I Y × A) X M)
    (pick : Position W I Y → A) (pool : Position W I Y → M → Prop) :=
  ∀ p z, (sensor.low (p,pick p) z → pool p z) ∧ (pool p z → sensor.high (p,pick p) z)

def Exact (o : Position W I Y → Prop) (s : Step W I Y)
    (sensor : Sensor (Position W I Y × A) X M) (r : Rule X M Y) :=
  ∀ pick pool, Between sensor pick pool → ∀ w l,
    Run o s w l ↔ Run o (execute sensor pick pool (fun _ => r)) w l

theorem switching {rule : Position W I Y → Rule X M Y}
    (h : ∀ p, Fits (active o s) (demand s) sensor (rule p))
    {pick pool} (range : Between sensor pick pool) :
    ∀ w l, Run o s w l ↔ Run o (execute sensor pick pool rule) w l := by
  rw [run_iff]
  intro p run offer y
  have both := h p (p,pick p) ⟨run,offer⟩ y
  constructor
  · intro yes
    obtain ⟨m,t,b⟩ := both.1 yes
    exact ⟨m,fun z i => (range p z).1 (t z i),b⟩
  rintro ⟨m,t,b⟩
  exact both.2 m (fun z i => (range p z).2 (t z i)) b

theorem exact_iff :
    Exact o s sensor r ↔ Fits (active o s) (demand s) sensor r := by
  refine ⟨fun h => ?_,fun h _ _ => switching (rule := fun _ => r) (fun _ => h)⟩
  rintro ⟨p,a⟩ ⟨run,offer⟩ y
  have lo := run_iff.mp (h (fun _ => a) (fun q => sensor.low (q,a))
    (fun q z => ⟨id,sensor.sub _ z⟩)) p run offer y
  have hi := run_iff.mp (h (fun _ => a) (fun q => sensor.high (q,a))
    (fun q z => ⟨sensor.sub _ z,id⟩)) p run offer y
  exact ⟨lo.mp,fun m z act => hi.mpr ⟨m,z,act⟩⟩

theorem trace_synthesis :
    (∃ r, Exact o s sensor r) ↔ Separate (active o s) (demand s) sensor :=
  (exists_congr fun _ => exact_iff).trans synthesis

theorem inclusion (sub : ∀ p y, s p y → t p y) {w l} (h : Run o s w l) :
    Run o t w l := by
  induction h with
  | start => exact .start
  | send _ a b ih => exact .send ih a (sub _ _ b)

theorem composition (left : Separate (active o s) (demand s) sensor)
    (right : Separate (active o t) (demand t) sensor) :
    Exact o (fun p y => s p y ∧ t p y) sensor
      (fun x m y => allow (active o s) (demand s) sensor x m y ∧
        allow (active o t) (demand t) sensor x m y) := by
  apply exact_iff.mpr
  apply meet left right
  exact fun _ a => ⟨⟨inclusion (fun _ _ z => z.1) a.1,a.2⟩,
    ⟨inclusion (fun _ _ z => z.2) a.1,a.2⟩⟩

end Histories
end Koto.TraceMail
