import Proof.Audit

/-! An observer of one ordered receive stream. No end marker, roster
lookup, clock or event index is available. A decision stops observation.

`budget_iff` and `placement_iff` determine the cost in waiting states.
`binary_impossible` and `three` determine the alphabet cost separately.
`tradeoff` and `packed` show when these minima conflict. -/
namespace Koto.Participation

variable {A S X : Type}

structure Observer (S X : Type) where
  start : S
  step : S → X → S ⊕ Bool

namespace Observer
variable (m : Observer S X)

def run : S ⊕ Bool → List X → S ⊕ Bool
  | state, [] => state
  | .inr b, _ :: _ => .inr b
  | .inl q, x :: xs => run (m.step q x) xs

@[simp] theorem done (b : Bool) (xs : List X) : m.run (.inr b) xs = .inr b := by
  cases xs <;> rfl

theorem append (p q : List X) (state : S ⊕ Bool) :
    m.run state (p ++ q) = m.run (m.run state p) q := by
  induction p generalizing state with
  | nil => rfl
  | cons a as ih =>
    cases state with
    | inr => simp
    | inl => exact ih _

def decideOn (xs : List X) := m.run (.inl m.start) xs

theorem persistent {p q : List X} {d} (prefixOf : p <+: q)
    (out : m.decideOn p = .inr d) : m.decideOn q = .inr d := by
  obtain ⟨rest,rfl⟩ := prefixOf
  unfold decideOn at *
  rw [append,out,done]

end Observer

/-- Each block contains removable votes followed by one required vote. -/
structure Block (A : Type) where
  guests : List A
  host : A

inductive Kind where
  | optional
  | required (width : Nat) (last : Bool)

abbrev Slot (A : Type) := A × Kind
abbrev Event (A : Type) := Slot A × Bool

def optional (xs : List A) : List (Slot A) := xs.map (·, .optional)

def schedule : List (Block A) → List (Slot A)
  | [] => []
  | b :: bs => optional b.guests ++ (b.host,.required b.guests.length bs.isEmpty) :: schedule bs

/-- A missing vote rules out unanimity. All subsets of optional voters
and both values for each present voter are possible. -/
inductive Play : List (Slot A) → List (Event A) → Bool → Prop where
  | nil : Play [] [] true
  | vote {p w d} (s : Slot A) (b : Bool) : Play p w d → Play (s::p) ((s,b)::w) (b && d)
  | omit {p w d} (a : A) : Play p w d → Play ((a,.optional)::p) w false

def Exact (m : Observer S (Event A)) (p : List (Slot A)) :=
  ∀ {w d}, Play p w d → m.decideOn w = .inr d

private def yes (p : List (Slot A)) : List (Event A) := p.map (·,true)

private theorem prepend {t : List (Slot A)} {w d} (p : List (Slot A)) (h : Play t w d) :
    Play (p ++ t) (yes p ++ w) d := by
  induction p with
  | nil => exact h
  | cons a p ih => exact .vote a true ih

private theorem full (p : List (Slot A)) : Play p (yes p) true := by
  simpa using prepend p (.nil : Play [] [] true)

private theorem missing {p : List A} (h : p ≠ []) (t : List (Slot A)) :
    Play (optional p ++ t) (yes t) false := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => exact .omit a (full t)
    | cons => exact .omit a (ih (by simp))

/-- Silence after the final required voter can last forever in one
room and through the decision in another. -/
theorem last_optional (p : List (Slot A)) (a : A) (m : Observer S (Event A)) :
    ¬ Exact m (p ++ [(a,.optional)]) := by
  intro h
  have absent := h (prepend p (.omit a .nil))
  have present := h (full _)
  have pre : yes p ++ [] <+: yes (p ++ [(a,.optional)]) := by simp [yes]
  exact Bool.false_ne_true (Sum.inr.inj ((m.persistent pre absent).symm.trans present))

private theorem enough {n k : Nat} (f : Fin n → Fin k) (inj : ∀ i j, f i = f j → i = j) :
    n ≤ k := by
  have nodup : ((List.finRange n).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange n).imp fun {i j} ne eq => ne (inj i j eq))
  simpa using nodup.length_le_of_subset (l₂ := List.finRange k) (fun _ _ => List.mem_finRange _)

variable {k : Nat}

private theorem cuts (p : List (Slot A)) (xs : List A) (s : Slot A) (rest : List (Slot A))
    (m : Observer (Fin k) (Event A)) (ok : Exact m (p ++ optional xs ++ s :: rest)) :
    ∃ f : Fin (xs.length+1) → Fin k, (∀ i j, f i = f j → i = j) ∧
      ∀ i, m.decideOn (yes (p ++ optional (xs.take i.val))) = .inl (f i) := by
  let front := fun i => p ++ optional (xs.take i)
  let back := fun i => optional (xs.drop i) ++ s :: rest
  let atCut := fun i => m.decideOn (yes (front i))
  have decomp (i) : p ++ optional xs ++ s :: rest = front i ++ back i := by
    have e : optional (xs.take i) ++ optional (xs.drop i) = optional xs := by
      rw [optional,optional,optional,← List.map_append,List.take_append_drop]
    rw [← e]
    simp only [front,back,List.append_assoc]
  have pass (i) : m.run (atCut i) (yes (back i)) = .inr true := by
    have h := ok (full _)
    rw [decomp i,show yes (front i ++ back i) = yes (front i) ++ yes (back i) by
      simp [yes],Observer.decideOn,Observer.append] at h
    exact h
  have running (i) : ∃ q, atCut i = .inl q := by
    cases e : atCut i with
    | inl q => exact ⟨q,rfl⟩
    | inr d =>
      have yesRun := pass i
      rw [e,Observer.done] at yesRun
      have st : Play (back i) (yes (optional (xs.drop i)) ++ (s,false) :: yes rest) false :=
        prepend _ (.vote s false (full rest))
      rw [decomp i] at ok
      have noRun := ok (prepend (front i) st)
      rw [Observer.decideOn,Observer.append] at noRun
      unfold atCut Observer.decideOn at e
      rw [e,Observer.done] at noRun
      cases noRun.symm.trans yesRun
  have distinct (i j : Fin (xs.length+1)) (lt : i.val < j.val) : atCut i.val ≠ atCut j.val := by
    let lost := (xs.drop i.val).take (j.val - i.val)
    have nz : lost ≠ [] := by
      intro no
      have len := congrArg List.length no
      simp [lost] at len
      omega
    have cut : back i.val = optional lost ++ back j.val := by
      have de : lost ++ xs.drop j.val = xs.drop i.val := by
        simpa [lost,List.drop_drop,show i.val + (j.val-i.val) = j.val by omega] using
          List.take_append_drop (j.val-i.val) (xs.drop i.val)
      simp only [back,optional]
      rw [← de,List.map_append,List.append_assoc]
    rw [decomp i.val,cut] at ok
    have reject := ok (prepend (front i.val) (missing nz _))
    intro same
    unfold atCut Observer.decideOn at same
    rw [Observer.decideOn,Observer.append,same] at reject
    cases reject.symm.trans (pass j.val)
  let pick (i : Fin (xs.length+1)) := (running i.val).choose
  refine ⟨pick,?_,fun i => (running i.val).choose_spec⟩
  intro i j eq
  have same : atCut i.val = atCut j.val :=
    (running i.val).choose_spec.trans ((congrArg Sum.inl eq).trans (running j.val).choose_spec.symm)
  apply Fin.ext
  by_cases l : i.val < j.val
  · exact (distinct i j l same).elim
  by_cases r : j.val < i.val
  · exact (distinct j i r same.symm).elim
  omega

/-- Even if every actor is identified, a repeated waiting state inside
an optional block would allow deleting a nonempty interval of voters. -/
theorem block_bound (p : List (Slot A)) (xs : List A) (s : Slot A) (rest : List (Slot A))
    (m : Observer (Fin k) (Event A)) (ok : Exact m (p ++ optional xs ++ s :: rest)) :
    xs.length + 1 ≤ k := by
  obtain ⟨f,inj,_⟩ := cuts p xs s rest m ok
  exact enough f inj

theorem necessary {bs : List (Block A)} {m : Observer (Fin k) (Event A)} (ok : Exact m (schedule bs)) :
    ∀ b ∈ bs, b.guests.length + 1 ≤ k := by
  have locate (b : Block A) (mem : b ∈ bs) :
      ∃ p s t, schedule bs = p ++ optional b.guests ++ s :: t := by
    clear ok
    induction bs with
    | nil => simp at mem
    | cons a rest ih =>
      rcases List.mem_cons.mp mem with rfl|later
      · exact ⟨[],_,_,rfl⟩
      obtain ⟨p,s,t,e⟩ := ih later
      exact ⟨optional a.guests ++ (a.host,.required a.guests.length rest.isEmpty) :: p,s,t,
        by simp [schedule,e,List.append_assoc]⟩
  intro b mem
  obtain ⟨p,s,t,e⟩ := locate b mem
  rw [e] at ok
  exact block_bound p _ s t m ok

/-- A required vote checks the number of surviving optional voters in
its block. The width and final flag belong to the static receive plan. -/
def counter (k : Nat) : Observer (Fin (k+1)) (Event A) where
  start := 0
  step q e :=
    if !e.2 then .inr false else
    match e.1.2 with
    | .optional => if h : q.val < k then .inl ⟨q.val+1,by omega⟩ else .inr false
    | .required n last =>
      if q.val ≠ n then .inr false else if last then .inr true else .inl 0

private theorem segment (tail : List (Block A)) (next : tail ≠ [] → Exact (counter k) (schedule tail))
    (xs : List A) (host : A) (n : Nat) (bound : n ≤ k) (q : Fin (k+1))
    (left : q.val + xs.length ≤ n) {w d}
    (play : Play (optional xs ++ (host,.required n tail.isEmpty) :: schedule tail) w d) :
    (counter k).run (.inl q) w = .inr (decide (q.val + xs.length = n) && d) := by
  induction xs generalizing q w d with
  | nil =>
    cases play with
    | @vote _ w d _ b after =>
      cases b
      · simp [Observer.run,counter]
      by_cases eq : q.val = n
      · cases tail with
        | nil =>
          cases after
          simp [Observer.run,counter,eq]
        | cons a bs =>
          have h := next (by simp) after
          simp [Observer.run,counter,eq]
          simpa [Observer.decideOn,counter] using h
      · simp [Observer.run,counter,eq]
  | cons x xs ih =>
    simp only [List.length_cons] at left ⊢
    cases play with
    | vote _ b after =>
      cases b
      · simp [Observer.run,counter]
      have lt : q.val < k := by omega
      have h := ih ⟨q.val+1,by omega⟩ (by simp; omega) after
      simp [Observer.run,counter,lt]
      simpa [counter,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    | «omit» _ after =>
      have h := ih q (by omega) after
      simpa [show q.val + xs.length ≠ n by omega] using h

theorem sufficient {bs : List (Block A)} (live : bs ≠ [])
    (fit : ∀ b ∈ bs, b.guests.length ≤ k) : Exact (counter k) (schedule bs) := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    intro w d play
    have next : bs ≠ [] → Exact (counter k) (schedule bs) :=
      fun h => ih h (fun c hc => fit c (by simp [hc]))
    have h := segment bs next b.guests b.host _ (fit b List.mem_cons_self) 0 (by simp) play
    simpa [Observer.decideOn,counter] using h

/-- Exact memory cost, measured in live states before a verdict.
The result is independent of the number of earlier blocks. -/
theorem budget_iff (bs : List (Block A)) (live : bs ≠ []) (k : Nat) :
    (∃ m : Observer (Fin (k+1)) (Event A), Exact m (schedule bs)) ↔
      ∀ b ∈ bs, b.guests.length ≤ k :=
  ⟨fun ⟨_,ok⟩ b h => Nat.le_of_succ_le_succ (necessary ok b h),
    fun fit => ⟨_,sufficient live fit⟩⟩

#koto_audit last_optional
#koto_audit budget_iff

/-- Keep the earliest required votes in place by filling later blocks first. -/
def place (k : Nat) (xs : List A) : List A → List (Block A)
  | [] => []
  | h :: hs =>
    let n := xs.length - hs.length * k
    ⟨xs.take n,h⟩ :: place k (xs.drop n) hs

def Realizes (bs : List (Block A)) (xs hs : List A) (k : Nat) :=
  bs.flatMap Block.guests = xs ∧ bs.map Block.host = hs ∧
    ∃ m : Observer (Fin (k+1)) (Event A), Exact m (schedule bs)

private theorem total (bs : List (Block A)) (fit : ∀ b ∈ bs, b.guests.length ≤ k) :
    (bs.flatMap Block.guests).length ≤ bs.length * k := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have here := fit b List.mem_cons_self
    have rest := ih (fun a ha => fit a (by simp [ha]))
    simp only [List.flatMap_cons,List.length_cons,List.length_append,Nat.succ_mul]
    omega

private theorem allocated (k : Nat) (xs hs : List A) (room : xs.length ≤ hs.length*k) :
    (place k xs hs).flatMap Block.guests = xs ∧ (place k xs hs).map Block.host = hs ∧
      ∀ b ∈ place k xs hs, b.guests.length ≤ k := by
  induction hs generalizing xs with
  | nil =>
    simp at room
    simp [place,room]
  | cons h hs ih =>
    rw [List.length_cons,Nat.succ_mul] at room
    obtain ⟨gs,hosts,fit⟩ := ih (xs.drop (xs.length - hs.length * k)) (by rw [List.length_drop]; omega)
    simp only [place,List.flatMap_cons,List.map_cons,gs,hosts,List.take_append_drop]
    refine ⟨trivial,trivial,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|later
    · simp only [List.length_take]; omega
    · exact fit b later

theorem placed (xs hs : List A) (live : hs ≠ []) (k : Nat)
    (room : xs.length ≤ hs.length * k) : Realizes (place k xs hs) xs hs k := by
  obtain ⟨gs,hosts,fit⟩ := allocated k xs hs room
  refine ⟨gs,hosts,counter k,sufficient ?_ fit⟩
  intro nil
  rw [nil] at hosts
  exact live hosts.symm

/-- When both voter lists may be interleaved freely, a memory budget
determines feasibility without enumerating the interleavings. -/
theorem placement_iff (xs hs : List A) (live : hs ≠ []) (k : Nat) :
    (∃ bs, Realizes bs xs hs k) ↔ xs.length ≤ hs.length * k := by
  constructor
  · rintro ⟨bs,rfl,rfl,_,ok⟩
    rw [List.length_map]
    exact total bs fun b hb => Nat.le_of_succ_le_succ (necessary ok b hb)
  · exact fun room => ⟨_, placed xs hs live k room⟩

#koto_audit placed
#koto_audit placement_iff

namespace Observer

def on (m : Observer S X) (f : A → X) : Observer S A :=
  ⟨m.start,fun q a => m.step q (f a)⟩

theorem mapped (m : Observer S X) (f : A → X) (w : List A) :
    (m.on f).decideOn w = m.decideOn (w.map f) := by
  suffices ∀ s, (m.on f).run s w = m.run s (w.map f) from this _
  induction w with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    rintro (q|b)
    · exact ih (m.step q (f x))
    · simp

end Observer

private theorem imitate (f : Event A → Bool) (p : List (Slot A))
    (sep : ∀ a ∈ p, f (a,true) ≠ f (a,false)) (xs : List Bool) (len : xs.length = p.length) :
    ∃ w d, Play p w d ∧ w.map f = xs := by
  induction p generalizing xs with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at len
    exact ⟨[],true,.nil,len.symm⟩
  | cons a p ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨w,d,play,eq⟩ := ih (fun b h => sep b (by simp [h])) xs (by simpa using len)
      have surj : ∃ b, f (a,b) = x := by
        have diff := sep a List.mem_cons_self
        cases x <;> cases ht : f (a,true) <;> cases hf : f (a,false) <;>
          first | exact ⟨true,ht⟩ | exact ⟨false,hf⟩ | simp_all
      obtain ⟨b,hb⟩ := surj
      exact ⟨_,_,.vote a b play,by simp [hb,eq]⟩

/-- Two symbols cannot suffice, regardless of how much history the
receiver keeps. Each vote must distinguish yes from no, so a shorter
roster can imitate the beginning of a successful transmission. -/
theorem binary_impossible (p z : List (Slot A)) (a : A)
    (f : Event A → Bool) (m : Observer S Bool) :
    ¬ Exact (m.on f) (p ++ (a,.optional) :: z) := by
  intro ok
  let all := p ++ (a,.optional) :: z
  have pass := ok (full _)
  rw [Observer.mapped] at pass
  have sep : ∀ b ∈ all, f (b,true) ≠ f (b,false) := by
    intro b hb eq
    obtain ⟨x,y,e⟩ := List.mem_iff_append.mp hb
    change p ++ (a,.optional) :: z = _ at e
    rw [e] at ok pass
    have fail := ok (prepend x (.vote b false (full y)))
    rw [Observer.mapped] at fail
    simp only [yes,List.map_append,List.map_cons,eq] at fail pass
    cases fail.symm.trans pass
  let tail := (yes ((a,.optional) :: z)).map f
  obtain ⟨w,d,play,eq⟩ := imitate f z (fun b h => sep b (by simp [all,h]))
    (tail.take z.length) (by simp [tail,yes])
  have fail := ok (prepend p (.omit a play))
  rw [Observer.mapped,List.map_append,eq] at fail
  have pre : (yes p).map f ++ tail.take z.length <+: (yes all).map f := by
    change _ <+: (yes (p ++ (a,.optional) :: z)).map f
    simp only [yes,List.map_append]
    exact ⟨tail.drop z.length, by rw [List.append_assoc,List.take_append_drop]; rfl⟩
  cases (m.persistent pre fail).symm.trans pass

#koto_audit binary_impossible

/-- A negative, an ordinary positive, or the final required positive. -/
def letter (last vote : Bool) : Fin 3 :=
  if !vote then 0 else if last then 2 else 1

def mark : Event A → Fin 3
  | ((_,.required _ last),b) => letter last b
  | ((_,.optional),b) => letter false b

def guests : List (Slot A) → Nat
  | [] => 0
  | (_, .optional) :: p => guests p + 1
  | (_, .required ..) :: p => guests p

/-- Count positive votes modulo g+1, where g bounds the number
of omissions. Expect n votes before the last required one. -/
def modular (g n : Nat) : Observer (Fin (g+1)) (Fin 3) where
  start := 0
  step q x :=
    if x = 0 then .inr false
    else if x = 1 then .inl ⟨(q.val+1)%(g+1),Nat.mod_lt _ (by omega)⟩
    else .inr (decide (q.val = n%(g+1)))

private theorem residue {i n g : Nat} (lo : i ≤ n) (hi : n ≤ i + g) :
    i % (g+1) = n % (g+1) ↔ i = n := by
  refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
  have a := Nat.mod_add_div i (g+1)
  have b := Nat.mod_add_div n (g+1)
  by_cases le : n/(g+1) ≤ i/(g+1)
  · have := Nat.mul_le_mul_left (g+1) le
    omega
  · have := Nat.mul_le_mul_left (g+1) (show i/(g+1)+1 ≤ n/(g+1) by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega

private theorem traverse (p : List (Slot A)) (a : A) (width n g i : Nat)
    (ordinary : ∀ s ∈ p, mark (s,true) = 1) (lo : i + p.length ≤ n)
    (hi : n + guests p ≤ i + p.length + g) {w d}
    (play : Play (p ++ [(a,.required width true)]) w d) :
    ((modular g n).on mark).run (.inl ⟨i%(g+1),Nat.mod_lt _ (by omega)⟩) w =
      .inr (decide (i+p.length = n) && d) := by
  induction p generalizing i w d with
  | nil =>
    simp only [guests,List.length_nil,Nat.add_zero] at lo hi ⊢
    cases play with
    | vote _ b after =>
      cases after
      cases b <;> simp [Observer.run,Observer.on,modular,mark,letter,residue lo hi]
  | cons s p ih =>
    have rest := fun t (ht : t ∈ p) => ordinary t (List.mem_cons_of_mem s ht)
    simp only [List.length_cons] at lo hi ⊢
    cases play with
    | vote _ b after =>
      cases b
      · have no : mark (s,false) = 0 := by rcases s with ⟨_,_ | ⟨_,_⟩⟩ <;> rfl
        simp only [Observer.run,Observer.on,no,modular,ite_true,Bool.false_and,Bool.and_false]
        simp
      have ok : guests p ≤ guests (s::p) := by
        rcases s with ⟨_,_ | ⟨_,_⟩⟩ <;> simp [guests]
      have h := ih (i+1) rest (by omega) (by omega) after
      have add : (i%(g+1)+1)%(g+1) = (i+1)%(g+1) := Nat.mod_add_mod _ _ _
      rw [Observer.run]
      simp only [Observer.on,ordinary s List.mem_cons_self,modular,add,
        show i+1+p.length = i+(p.length+1) by omega] at h ⊢
      exact h
    | «omit» _ after =>
      rw [guests] at hi
      simpa [show i+p.length ≠ n by omega] using ih i rest (by omega) (by omega) after

/-- Three symbols suffice. This bound charges all optional slots
together, while the full-label counter only charges the longest block. -/
theorem three (p : List (Slot A)) (a : A) (width : Nat)
    (ordinary : ∀ s ∈ p, mark (s,true) = 1) :
    Exact ((modular (guests p) p.length).on mark) (p ++ [(a,.required width true)]) := by
  intro w d h
  simpa [Observer.decideOn,Observer.on,modular] using
    traverse p a width p.length (guests p) 0 ordinary (by simp) (by simp) h

#koto_audit three

private theorem onto {n} (f : Fin n → Fin n) (inj : ∀ i j, f i = f j → i = j) (q : Fin n) :
    ∃ i, f i = q := by
  have nodup : ((List.finRange n).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange n).imp fun {i j} ne eq => ne (inj i j eq))
  by_cases h : q ∈ (List.finRange n).map f
  · obtain ⟨i,_,e⟩ := List.mem_map.mp h
    exact ⟨i,e⟩
  have more := List.nodup_cons.mpr ⟨h,nodup⟩
  have len := more.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  simp at len
  omega

private theorem skip {t : List (Slot A)} {w d} (xs : List A) (h : Play t w d) :
    ∃ b, Play (optional xs ++ t) w b := by
  induction xs with
  | nil => exact ⟨_,h⟩
  | cons a xs ih =>
    obtain ⟨_,rest⟩ := ih
    exact ⟨false,.omit a rest⟩

/-- At the minimum memory budget for the final block, every state
has a path to success on some suffix of the block. From any such
state the last vote alone must also terminate observation. -/
private theorem saturated (p : List (Slot A)) (xs : List A) (s : Slot A)
    (m : Observer (Fin (xs.length+1)) (Event A))
    (ok : Exact m (p ++ optional xs ++ [s])) (q) :
    (∃ w d, Play (optional xs ++ [s]) w d ∧ m.run (.inl q) w = .inr true) ∧
    ∀ b, ∃ d, m.step q (s,b) = .inr d := by
  obtain ⟨f,inj,path⟩ := cuts p xs s [] m ok
  obtain ⟨i,rfl⟩ := onto f inj q
  have eq : optional xs = optional (xs.take i.val) ++ optional (xs.drop i.val) := by
    rw [optional,optional,optional,← List.map_append,List.take_append_drop]
  let t := optional (xs.drop i.val) ++ [s]
  have all {w d} (h : Play t w d) : m.run (.inl (f i)) w = .inr d := by
    rw [eq,← List.append_assoc p,List.append_assoc (p ++ optional (xs.take i.val))] at ok
    have r := ok (prepend _ h)
    have hit := path i
    unfold Observer.decideOn at r hit
    rw [Observer.append,hit] at r
    exact r
  constructor
  · obtain ⟨b,h⟩ := skip (xs.take i.val) (full t)
    exact ⟨_,b,by rw [eq,List.append_assoc]; exact h,all (full t)⟩
  · intro b
    obtain ⟨d,h⟩ := skip (xs.drop i.val) (.vote s b .nil)
    exact ⟨d,all h⟩

private theorem wait_before (m : Observer S (Event A)) (p : List (Slot A)) (s : Slot A)
    (ok : Exact m (p ++ [s])) {w} (pre : w <+: yes p) :
    ∃ q, m.decideOn w = .inl q := by
  cases h : m.decideOn w with
  | inl q => exact ⟨q,rfl⟩
  | inr d =>
    have test (b : Bool) : d = b := by
      have ht := ok (prepend p (.vote s b .nil))
      have eq := m.persistent (pre.trans (List.prefix_append _ [(s,b)])) h
      simpa using Sum.inr.inj (eq.symm.trans ht)
    cases (test false).symm.trans (test true)

/-- If an earlier voter is optional and the last block needs all
available waiting states, no three-symbol interface can suffice. -/
theorem tradeoff (left right : List (Slot A)) (a : A) (xs : List A) (s : Slot A)
    (f : Event A → Fin 3) (m : Observer (Fin (xs.length+1)) (Fin 3)) :
    ¬ Exact (m.on f) ((left ++ (a,.optional) :: right) ++ optional xs ++ [s]) := by
  intro ok
  let p := left ++ (a,.optional) :: right
  let n := m.on f
  have sat := saturated p xs s n ok
  have wait {w} (h : w <+: yes p) : ∃ q, n.decideOn w = .inl q := by
    apply wait_before n (p ++ optional xs) s ok
    apply h.trans
    simp [yes]
  have diff : f (s,true) ≠ f (s,false) := by
    intro eq
    have pos := ok (prepend _ (.vote s true .nil))
    have neg := ok (prepend _ (.vote s false .nil))
    simp only [Observer.mapped,List.map_append,List.map_cons,eq] at pos neg
    cases pos.symm.trans neg
  have ordinary (z) (hz : z ∈ p) (b) : f (z,true) ≠ f (s,b) := by
    obtain ⟨u,v,h⟩ := List.mem_iff_append.mp hz
    have pre : yes u ++ [(z,true)] <+: yes p := by
      exact ⟨yes v,by simp [h,yes]⟩
    obtain ⟨q,first⟩ := wait ((List.prefix_append _ _).trans pre)
    obtain ⟨r,second⟩ := wait pre
    obtain ⟨d,last⟩ := (sat q).2 b
    unfold Observer.decideOn at first second
    rw [Observer.append,first] at second
    change m.step q (f (z,true)) = .inl r at second
    intro eq
    rw [eq] at second
    cases second.symm.trans last
  have one (z) (hz : z ∈ p) : f (z,true) = f ((a,.optional),true) := by
    have only : ∀ i j u v : Fin 3, i ≠ j → u ≠ i → u ≠ j → v ≠ i → v ≠ j → u = v := by decide
    have here : (a,.optional) ∈ p := by simp [p]
    exact only _ _ _ _ diff (ordinary z hz _) (ordinary z hz _) (ordinary _ here _) (ordinary _ here _)
  let shorter := left ++ right
  have same (l : List (Slot A)) (sub : l ⊆ p) :
      (yes l).map f = List.replicate l.length (f ((a,.optional),true)) := by
    rw [yes,List.map_map]
    exact List.map_eq_replicate_iff.mpr (fun z h => one z (sub h))
  have sub : shorter ⊆ p := by
    intro z h
    simp [shorter] at h
    simp only [p,List.mem_append,List.mem_cons]
    exact h.imp_right Or.inr
  have pre : (yes shorter).map f <+: (yes p).map f := by
    rw [same shorter sub,same p (fun _ h => h)]
    rw [List.prefix_iff_eq_take]
    simp [shorter,p,List.take_replicate]
  obtain ⟨q,hit⟩ : ∃ q, n.decideOn (yes shorter) = .inl q := by
    obtain ⟨q,fullHit⟩ := wait (List.prefix_refl _)
    unfold n at fullHit ⊢
    rw [Observer.mapped] at fullHit ⊢
    cases eq : m.decideOn ((yes shorter).map f) with
    | inl r => exact ⟨r,rfl⟩
    | inr d => cases fullHit.symm.trans (m.persistent pre eq)
  obtain ⟨w,d,play,pass⟩ := (sat q).1
  have miss : Play ((left ++ (a,.optional) :: right) ++ optional xs ++ [s])
      (yes shorter ++ w) false := by
    simpa [shorter,yes,List.append_assoc] using prepend left (.omit a (prepend right play))
  have fail : n.decideOn (yes shorter ++ w) = .inr false := ok miss
  unfold Observer.decideOn at fail hit
  rw [Observer.append,hit,pass] at fail
  cases fail

#koto_audit tradeoff

def fourLetters : Event A → Fin 4
  | (_,false) => 0
  | ((_,.optional),true) => 1
  | ((_,.required _ false),true) => 2
  | ((_,.required _ true),true) => 3

/-- With equally sized blocks a single width in the static program
suffices. The fourth symbol marks a successful intermediate check. -/
def uniform (k : Nat) : Observer (Fin (k+1)) (Fin 4) :=
  (counter k).on fun e =>
    (((),if e = 1 then .optional else .required k (e == 3)),e != 0)

private theorem agree {p : List (Slot A)} {w d} (play : Play p w d)
    (checks : ∀ a ∈ p, ∀ q b, ((uniform k).on fourLetters).step q (a,b) = (counter k).step q (a,b))
    (q : Fin (k+1) ⊕ Bool) :
    ((uniform k).on fourLetters).run q w = (counter k).run q w := by
  induction play generalizing q with
  | nil => rfl
  | vote s b _ ih =>
    cases q with
    | inr => simp
    | inl =>
      rw [Observer.run,Observer.run,checks s List.mem_cons_self]
      exact ih (fun t h => checks t (List.mem_cons_of_mem _ h)) _
  | «omit» _ _ ih => exact ih (fun t h => checks t (List.mem_cons_of_mem _ h)) _

theorem four (bs : List (Block A)) (live : bs ≠ []) (eq : ∀ b ∈ bs, b.guests.length = k) :
    Exact ((uniform k).on fourLetters) (schedule bs) := by
  intro w d play
  refine (agree play ?_ _).trans (sufficient live (fun b hb => Nat.le_of_eq (eq b hb)) play)
  clear live play
  induction bs with
  | nil => simp [schedule]
  | cons b bs ih =>
    intro a h q v
    rw [schedule] at h
    rcases List.mem_append.mp h with opt|rest
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp opt
      cases v <;> rfl
    rcases List.mem_cons.mp rest with rfl|later
    · rw [eq b List.mem_cons_self]
      cases bs.isEmpty <;> cases v <;> rfl
    · exact ih (fun c hc => eq c (by simp [hc])) a later q v

private theorem full_blocks (bs : List (Block A))
    (size : (bs.flatMap Block.guests).length = bs.length * k)
    (fit : ∀ b ∈ bs, b.guests.length ≤ k) : ∀ b ∈ bs, b.guests.length = k := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have rest := fun c (h : c ∈ bs) => fit c (List.mem_cons_of_mem b h)
    have head := fit b List.mem_cons_self
    have tail := total bs rest
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul] at size
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · omega
    · exact ih (by omega) rest a h

private theorem ending (bs : List (Block A)) (live : bs ≠ []) :
    ∃ b ∈ bs, ∃ p s, schedule bs = p ++ optional b.guests ++ [s] := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    by_cases empty : bs = []
    · subst bs
      exact ⟨b,List.mem_cons_self,[],_,rfl⟩
    obtain ⟨c,h,p,s,e⟩ := ih empty
    exact ⟨c,List.mem_cons_of_mem _ h,
      optional b.guests ++ (b.host,.required b.guests.length bs.isEmpty) :: p,s,
      by simp [schedule,e,List.append_assoc]⟩

/-- At full capacity no interleaving can attain both independent minima.
Any schedule meeting the memory bound works with four symbols, and
every such schedule fails with three. -/
theorem packed (bs : List (Block A)) (many : 2 ≤ bs.length) (positive : 0 < k)
    (size : (bs.flatMap Block.guests).length = bs.length * k)
    (fit : ∀ b ∈ bs, b.guests.length ≤ k) :
    Exact ((uniform k).on fourLetters) (schedule bs) ∧
    ∀ (f : Event A → Fin 3) (m : Observer (Fin (k+1)) (Fin 3)),
      ¬ Exact (m.on f) (schedule bs) := by
  have eq := full_blocks bs size fit
  refine ⟨four bs (by intro h; simp [h] at many) eq,?_⟩
  cases bs with
  | nil => simp at many
  | cons b bs =>
    obtain ⟨c,h,p,s,e⟩ := ending bs (by intro h; simp [h] at many)
    have len := eq c (List.mem_cons_of_mem _ h)
    have nonempty := eq b List.mem_cons_self
    obtain ⟨a,as,first⟩ := List.exists_cons_of_ne_nil
      (show b.guests ≠ [] by intro empty; simp [empty] at nonempty; omega)
    subst k
    intro f m ok
    rw [schedule,first,e] at ok
    apply tradeoff [] (optional as ++ (b.host,.required (a::as).length bs.isEmpty) :: p)
      a c.guests s f m
    intro w d h
    apply ok
    simpa only [optional,List.map_cons,List.nil_append,List.cons_append,List.append_assoc] using h

#koto_audit packed

end Koto.Participation
