import Participation

/-! When does a single bit suffice with a three-letter disclosure?
The answers at different slots and omissions are independent.
The encoder knows the scheduled slot. The observer sees only its letter. -/
namespace Koto.Participation.Order

variable {A : Type} {p : List (Slot A)}

def removable (s : Slot A) : Prop := s.2 = .optional

/-- Count scheduled successors, including those that may disappear. -/
def Aligned : List (Slot A) → Prop
  | [] => True
  | s :: t => (removable s → 3 ≤ t.length ∧ t.length % 2 = 1) ∧ Aligned t

abbrev Machine := Observer Bool (Fin 3)

def Fits (p : List (Slot A)) :=
  ∃ (m : Machine) (f : Event A → Fin 3), Exact (m.on f) p

private def Good (m : Observer Bool (Event A)) (p : List (Slot A)) (q : Bool) :=
  ∀ {w d}, Play p w d → m.run (.inl q) w = .inr d

private def Lost (m : Observer Bool (Event A)) (p : List (Slot A)) (x : Bool ⊕ Bool) :=
  ∀ {w d}, Play p w d → m.run x w = .inr false

private theorem positive (p : List (Slot A)) : ∃ w, Play p w true := by
  induction p with
  | nil => exact ⟨_,.nil⟩
  | cons s _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.vote s true h⟩

private theorem apart {m : Observer Bool (Event A)} {q} (h : Good m p q) :
    ¬ Lost m p (.inl q) := by
  obtain ⟨_,play⟩ := positive p
  intro bad
  exact Bool.false_ne_true (Sum.inr.inj ((bad play).symm.trans (h play)))

private theorem negate {u v : Bool} (ne : u ≠ v) : (!u) = v := by
  cases u <;> cases v <;> first | rfl | contradiction

private theorem reject {m : Observer Bool (Event A)} {q x}
    (h : Good m p q) (bad : Lost m p x) (clear : ¬ Lost m p (.inl (!q))) :
    x = .inr false := by
  cases x with
  | inr b =>
    obtain ⟨_,play⟩ := positive p
    simpa using bad play
  | inl r =>
    by_cases eq : r = q
    · subst r
      exact False.elim (apart h bad)
    · have : r = !q := (negate (Ne.symm eq)).symm
      subst r
      contradiction

private theorem skip {m : Observer Bool (Event A)} {s : Slot A} {x}
    (opt : removable s) (lose : ∀ {w}, Play (s :: p) w false → m.run x w = .inr false) :
    Lost m p x := by
  rcases s with ⟨a,k⟩
  change k = .optional at opt
  subst k
  exact fun h => lose (.omit a h)

/-- Follow the all-yes trace. At a cut q must recognize every legal
suffix. The proposition d says the other state must reject all of them.
Only a transition that discharges this obligation needs both letters. -/
private structure Edge (m : Machine) (s : Slot A) (q r : Bool) (d e : Prop) : Prop where
  flip : removable s → q ≠ r
  free : removable s → ¬ d
  missing : removable s → e
  letters : ∃ y n : Fin 3, m.step q y = .inl r ∧
    (d → m.step (!q) y ≠ .inr true) ∧
    (d → ¬ e → m.step q n = .inr false ∧ m.step (!q) n = .inr false ∧
      m.step (!q) y = .inr false)

private inductive Path (m : Machine) : List (Slot A) → Bool → Prop → Prop
  | last {s q d} (req : ¬ removable s) (y : Fin 3) (accept : m.step q y = .inr true)
      (other : d → m.step (!q) y = .inr false) : Path m [s] q d
  | more {s p q r d e} (edge : Edge m s q r d e) (tail : Path m p r e) :
      Path m (s :: p) q d

variable {m : Machine} {q : Bool} {d : Prop}

private theorem trace (f : Event A → Fin 3) (h : Good (m.on f) p q) :
    Path m p q (Lost (m.on f) p (.inl (!q))) := by
  induction p generalizing q with
  | nil => exact absurd (h .nil) (by simp [Observer.run])
  | cons s p ih =>
    have yes : ∀ {w b}, Play p w b →
        (m.on f).run (m.step q (f (s,true))) w = .inr b := fun play => h (.vote s true play)
    have other : Lost (m.on f) (s :: p) (.inl (!q)) → ∀ b,
        Lost (m.on f) p (m.step (!q) (f (s,b))) :=
      fun lost b {_ _} play => lost (.vote s b play)
    by_cases empty : p = []
    · subst p
      refine .last ?_ (f (s,true)) (yes .nil) (fun lost => other lost true .nil)
      intro opt
      have bad : Lost (m.on f) [] (.inl q) := skip opt (fun play => h play)
      exact absurd (bad .nil) (by simp [Observer.run])
    have next : ∃ r, m.step q (f (s,true)) = .inl r := by
      cases eq : m.step q (f (s,true)) with
      | inl r => exact ⟨r,rfl⟩
      | inr b =>
        rw [eq] at yes
        obtain ⟨_,pos⟩ := positive p
        cases p with
        | nil => contradiction
        | cons a t =>
          obtain ⟨_,rest⟩ := positive t
          have y := yes pos
          have n := yes (.vote a false rest)
          simp_all only [Observer.done,Sum.inr.injEq,Bool.false_and,Bool.true_eq_false]
    obtain ⟨r,live⟩ := next
    rw [live] at yes
    have cont : Good (m.on f) p r := yes
    have omitted (opt : removable s) : Lost (m.on f) p (.inl q) :=
      skip opt (fun play => h play)
    have flip (opt : removable s) : q ≠ r := by
      rintro rfl
      exact apart cont (omitted opt)
    have opposite (opt : removable s) : (!q) = r := by
      exact negate (flip opt)
    have no : Lost (m.on f) p (m.step q (f (s,false))) := fun play => h (.vote s false play)
    refine .more ⟨flip,?_,?_,f (s,true),f (s,false),live,?_,?_⟩ (ih cont)
    · intro opt lost
      have bad : Lost (m.on f) p (.inl (!q)) := skip opt (fun play => lost play)
      rw [opposite opt] at bad
      exact apart cont bad
    · intro opt
      rw [← opposite opt,Bool.not_not]
      exact omitted opt
    · intro lost eq
      obtain ⟨_,pos⟩ := positive p
      have bad := other lost true pos
      simp [eq] at bad
    · intro lost clear
      exact ⟨reject cont no clear, reject cont (other lost false) clear,
        reject cont (other lost true) clear⟩

private theorem fixed {s : Slot A} (req : ¬ removable s) :
    guests (s :: p) = guests p := by
  rcases s with ⟨a,_|_⟩
  · exact absurd rfl req
  · rfl

private theorem drop_one (s : Slot A) (t : List (Slot A)) :
    guests (s :: t) ≤ guests t + 1 := by
  rcases s with ⟨a,_|_⟩ <;> simp [guests]

private def Switch (m : Machine) (q : Bool) := ∃ x, m.step q x = .inl (!q)

private theorem Path.switch (h : Path m p q d) (one : 0 < guests p) : Switch m q := by
  induction h with
  | last req => simp [fixed req,guests] at one
  | @more s p q r _ _ edge _ ih =>
    by_cases eq : q = r
    · subst r
      rw [fixed (fun opt => edge.flip opt rfl)] at one
      exact ih one
    · obtain ⟨y,_,live,_⟩ := edge.letters
      exact ⟨y, by rw [negate eq,live]⟩

private theorem Path.both (h : Path m p q d) (two : 2 ≤ guests p) (b : Bool) :
    Switch m b := by
  induction h with
  | last req => simp [fixed req,guests] at two
  | @more s p q r _ _ edge tail ih =>
    by_cases eq : q = r
    · subst r
      rw [fixed (fun opt => edge.flip opt rfl)] at two
      exact ih two
    · have := drop_one s p
      by_cases br : b = r
      · subst b
        exact tail.switch (by omega)
      have bq : b = q := (negate (Ne.symm br)).symm.trans (negate (Ne.symm eq))
      obtain ⟨y,_,live,_⟩ := edge.letters
      exact ⟨y, by rw [bq,negate eq,live]⟩

private theorem Path.accepts (h : Path m p q d) : ∃ b x, m.step b x = .inr true := by
  induction h with
  | last _ y acc => exact ⟨_,y,acc⟩
  | more _ _ ih => exact ih

/-- Between two optional slots some read discharges the obligation to
reject a skipped vote. On that read a negative vote stops both states. -/
private def Reset (m : Machine) :=
  ∃ a b y n, m.step a y = .inl b ∧ m.step a n = .inr false ∧
    m.step (!a) n = .inr false ∧ m.step (!a) y = .inr false

private theorem Path.clear (h : Path m p q d) (prior : d) (one : 0 < guests p) :
    Reset m := by
  induction h with
  | last req => simp [fixed req,guests] at one
  | @more s p q r d e edge _ ih =>
    by_cases next : e
    · rw [fixed (fun opt => edge.free opt prior)] at one
      exact ih next one
    obtain ⟨y,n,live,_,reset⟩ := edge.letters
    exact ⟨q,r,y,n,live,reset prior next⟩

private theorem Path.reset (h : Path m p q d) (two : 2 ≤ guests p) : Reset m := by
  induction h with
  | last req => simp [fixed req,guests] at two
  | @more s p q r d e edge tail ih =>
    by_cases opt : removable s
    · have := drop_one s p
      exact tail.clear (edge.missing opt) (by omega)
    rw [fixed opt] at two
    exact ih two

/-- The only possible table up to renaming. Column n rejects both
states. The surviving transitions alternate, with z accepting at a. -/
def Rigid (m : Machine) (a : Bool) :=
  ∃ y n z, y ≠ n ∧ y ≠ z ∧ n ≠ z ∧
    m.step a y = .inl (!a) ∧ m.step (!a) y = .inr false ∧
    m.step a n = .inr false ∧ m.step (!a) n = .inr false ∧
    m.step a z = .inr true ∧ m.step (!a) z = .inl a

private theorem letters {y n z : Fin 3} (yn : y ≠ n) (yz : y ≠ z) (nz : n ≠ z)
    (x : Fin 3) : x = y ∨ x = n ∨ x = z := by omega

theorem rigidity (f : Event A → Fin 3) (ok : Exact (m.on f) p)
    (two : 2 ≤ guests p) : ∃ a, Rigid m a := by
  have h := trace (m := m) (q := m.start) f (p := p) ok
  obtain ⟨a,b,y,n,live,no,other,stop⟩ := h.reset two
  obtain ⟨z,back⟩ := h.both two (!a)
  rw [Bool.not_not] at back
  have yn : y ≠ n := by rintro rfl; simp [live] at no
  have yz : y ≠ z := by rintro rfl; simp [stop] at back
  have nz : n ≠ z := by rintro rfl; simp [other] at back
  have win : m.step a z = .inr true := by
    obtain ⟨c,x,acc⟩ := h.accepts
    by_cases eq : a = c
    · subst c
      rcases letters yn yz nz x with rfl|rfl|rfl <;> simp_all
    rw [← negate eq] at acc
    rcases letters yn yz nz x with rfl|rfl|rfl <;> simp_all
  refine ⟨a,y,n,z,yn,yz,nz,?_,stop,no,other,win,back⟩
  obtain ⟨x,go⟩ := h.both two a
  rcases letters yn yz nz x with rfl|rfl|rfl <;> simp_all

#koto_audit rigidity

private theorem Rigid.wait {a r x} (rigid : Rigid m a) (go : m.step q x = .inl r) :
    r = (!q) ∧ (m.step (!q) x ≠ .inr true → q = a) := by
  obtain ⟨y,n,z,yn,yz,nz,next,stop,no,other,win,back⟩ := rigid
  by_cases eq : a = q
  · subst q
    rcases letters yn yz nz x with rfl|rfl|rfl <;> simp_all
  rw [← negate eq] at go ⊢
  rcases letters yn yz nz x with rfl|rfl|rfl <;> simp_all

private theorem Rigid.win {a x} (rigid : Rigid m a) (yes : m.step q x = .inr true) :
    q = a ∧ m.step (!q) x ≠ .inr false := by
  obtain ⟨y,n,z,yn,yz,nz,next,stop,no,other,win,back⟩ := rigid
  by_cases eq : a = q
  · subst q
    rcases letters yn yz nz x with rfl|rfl|rfl <;> simp_all
  rw [← negate eq] at yes
  rcases letters yn yz nz x with rfl|rfl|rfl <;> simp_all

private theorem Path.obeys {a} (h : Path m p q d) (rigid : Rigid m a) :
    Aligned p ∧ (q = a ↔ p.length % 2 = 1) ∧ (d → q = a ∧ 1 < p.length) := by
  induction h with
  | last req y accept other =>
    obtain ⟨eq,ne⟩ := rigid.win accept
    exact ⟨⟨fun opt => absurd opt req,trivial⟩, by simp [eq],
      fun prior => False.elim (ne (other prior))⟩
  | @more s p q r d e edge tail ih =>
    obtain ⟨y,_,live,safe,_⟩ := edge.letters
    obtain ⟨flip,forced⟩ := rigid.wait live
    obtain ⟨ok,parity,prior⟩ := ih
    refine ⟨⟨?_,ok⟩,?_,?_⟩
    · intro opt
      obtain ⟨eq,_⟩ := prior (edge.missing opt)
      have := parity.mp eq
      omega
    · have opp : q = a ↔ r ≠ a := by
        subst r
        cases q <;> cases a <;> decide
      rw [opp,ne_eq,parity,List.length_cons]
      omega
    · intro bad
      exact ⟨forced (safe bad), by cases tail <;> simp⟩

theorem necessary (two : 2 ≤ guests p) (ok : Fits p) : Aligned p := by
  obtain ⟨m,f,h⟩ := ok
  obtain ⟨_,rigid⟩ := rigidity f h two
  exact ((trace (m := m) (q := m.start) f (p := p) h).obeys rigid).1

#koto_audit necessary

def phase (size : Nat) := decide (size % 2 = 1)

def machine (size : Nat) : Machine where
  start := phase size
  step q letter :=
    if letter = 0 then if q then .inr true else .inl true
    else if letter = 2 && q then .inl false else .inr false

/-- Each sender has a fixed position in the planned order. Its label
does not change when another sender is absent. -/
def disclose (rank : A → Nat) (x : Event A) : Fin 3 :=
  if !x.2 then 1
  else if rank x.1.1 = 0 ∨ rank x.1.1 % 2 = 1 then 0 else 2

def Ranked (rank : A → Nat) : List (Slot A) → Prop
  | [] => True
  | s :: t => rank s.1 = t.length ∧ Ranked rank t

private theorem advance {rank : A → Nat} {s : Slot A} {k n : Nat}
    (pos : rank s.1 = n) (more : 0 < n) :
    ((machine k).on (disclose rank)).step (phase (n+1)) (s,true) = .inl (phase n) := by
  by_cases odd : n % 2 = 1
  · have even : (n+1)%2 ≠ 1 := by omega
    simp [phase,Observer.on,machine,disclose,pos,odd,even]
  · have even : (n+1)%2 = 1 := by omega
    simp [phase,Observer.on,machine,disclose,pos,odd,even,Nat.ne_of_gt more]

/-- Immediately after a missing vote the next slot is required and
its positive letter also rejects the wrong phase. -/
private theorem after_skip {rank : A → Nat} {k : Nat} {w b}
    (pos : Ranked rank p) (align : Aligned p) (size : 3 ≤ p.length)
    (odd : p.length % 2 = 1) (play : Play p w b) :
    ((machine k).on (disclose rank)).run (.inl (phase (p.length+1))) w = .inr false := by
  cases play with
  | nil => simp at size
  | @«omit» t _ _ _ _ =>
    rw [Aligned] at align
    have := align.1 rfl
    simp only [List.length_cons] at odd
    omega
  | @vote t _ _ s v _ =>
    simp only [List.length_cons] at size odd
    have even : t.length % 2 ≠ 1 := by omega
    have before : (t.length+1+1) % 2 ≠ 1 := by omega
    have nz : t.length ≠ 0 := by omega
    rw [Ranked] at pos
    cases v <;> simp [Observer.run,Observer.on,machine,disclose,pos.1,phase,even,before,nz]

private theorem simulate {rank : A → Nat} {k : Nat} {w b} (nonempty : p ≠ [])
    (pos : Ranked rank p) (align : Aligned p) (play : Play p w b) :
    ((machine k).on (disclose rank)).run (.inl (phase p.length)) w = .inr b := by
  induction play with
  | nil => contradiction
  | @«omit» t _ _ _ h _ =>
    rw [Ranked] at pos
    rw [Aligned] at align
    exact after_skip pos.2 align.2 (align.1 rfl).1 (align.1 rfl).2 h
  | @vote t _ _ s v h ih =>
    rw [Ranked] at pos
    rw [Aligned] at align
    cases v with
    | false => simp [Observer.run,Observer.on,machine,disclose]
    | true =>
      by_cases empty : t = []
      · subst t
        cases h
        simp [Observer.run,Observer.on,machine,disclose,pos.1,phase]
      rw [Observer.run,List.length_cons,advance pos.1 (List.length_pos_iff.mpr empty)]
      exact ih empty pos.2 align.2

theorem realizes {rank : A → Nat} (nonempty : p ≠ []) (pos : Ranked rank p)
    (align : Aligned p) : Exact ((machine p.length).on (disclose rank)) p :=
  fun play => simulate nonempty pos align play

def distance [DecidableEq A] (p : List (Slot A)) (a : A) :=
  (p.map Prod.fst).reverse.idxOf a

theorem ranked [DecidableEq A] (names : (p.map Prod.fst).Nodup) :
    Ranked (distance p) p := by
  suffices ∀ f, (∀ a ∈ p.map Prod.fst, f a = distance p a) → Ranked f p from
    this _ (by intros; rfl)
  induction p with
  | nil => exact fun _ _ => trivial
  | cons s t ih =>
    rw [List.map_cons,List.nodup_cons] at names
    intro f eq
    rw [Ranked]
    constructor
    · rw [eq _ (by simp)]
      simp [distance,List.idxOf_append,names.1]
    · apply ih names.2
      intro a mem
      rw [eq _ (by simp [mem])]
      simp [distance,List.idxOf_append,mem]

/-- Complete characterization for distinct planned slots. There is
no bound on the length of the receive sequence. -/
theorem fits_iff [DecidableEq A] (names : (p.map Prod.fst).Nodup)
    (two : 2 ≤ guests p) : Fits p ↔ Aligned p := by
  refine ⟨necessary two,fun ok => ⟨_,_,realizes ?_ (ranked names) ok⟩⟩
  rintro rfl
  simp [guests] at two

#koto_audit realizes
#koto_audit fits_iff

end Koto.Participation.Order
