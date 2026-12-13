import Ballot
import Delay
import Five
import Six
import Precedence

/-! Six tables, two optional. A single cross-chain precedence changes
the achievable combination of memory and alphabet. -/
namespace Koto.Regions.SixTables
open Link Link.Buffered Producers Participation Participation.Order
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def hosts := [1,2,3,4]

def windows (afterThree : Bool) : List (Window Nat) :=
  [⟨5,0,4⟩,⟨6,0,if afterThree then 1 else 4⟩]

def early := match arrange hosts (windows false) with
  | .ok p => p
  | .error _ => []

def late : List (Slot Nat) :=
  [required 1,required 2,(5,.optional),required 3,(6,.optional),required 4]

/-- The same first two slots as early, but table six follows three. -/
def shifted : List (Slot Nat) :=
  [(5,.optional),required 1,required 2,required 3,(6,.optional),required 4]

theorem shift_legal : Legal hosts (windows true) shifted :=
  .place (pre := []) (post := [1,2,3,4]) (by decide)
    (.place (pre := [1,2,3]) (post := [4]) (by decide) (.finish [4]))

#koto_audit shift_legal

theorem scheduled :
    Legal hosts (windows false) early ∧
    Exact ((machine early.length).on (disclose (distance early))) early :=
  compiled (by decide) (by decide) rfl

/-- Only the last required voter can follow table six. This rules out
every legal order and every encoding with one bit and three symbols. -/
theorem blocked : ∀ t, Legal hosts (windows true) t → ¬ Order.Fits t :=
  (impossible (hs := hosts) (ws := windows true) (fail := ⟨⟨6,0,1⟩,4,0⟩)
    (by decide) rfl).2

theorem alternative : Legal hosts (windows true) late :=
  .place (pre := [1,2]) (post := [3,4]) (by decide)
    (.place (pre := [3]) (post := [4]) (by decide) (.finish [4]))

def fourth : Observer Bool (Fin 4) :=
  ⟨false,fun q e =>
    if e = 1 then .inl (!q) else if e = 2 && q then .inl false else .inr (q && e == 3)⟩

def four (x : Event Nat) : Fin 4 :=
  if !x.2 then 0 else if x.1.1 = 4 then 3 else if x.1.1 = 3 then 2 else 1

def three (x : Event Nat) := letter (x.1.1 == 4) x.2

/-- With the cross-chain edge, either a fourth letter or a third
waiting state suffices. Both programs keep the same read order. -/
theorem alternatives : Exact (fourth.on four) late ∧ Exact ((modular 2 5).on three) late := by
  suffices ∀ {w d}, Play late w d →
      (fourth.on four).decideOn w = .inr d ∧ ((modular 2 5).on three).decideOn w = .inr d from
    ⟨fun h => (this h).1,fun h => (this h).2⟩
  intro w d h
  -- Six slots, with two independent omission cases.
  iterate 6 all_goals cases h <;> rename_i h
  all_goals cases h <;> decide +revert

#koto_audit scheduled
#koto_audit blocked
#koto_audit alternative
#koto_audit alternatives

inductive OrderOfPlay where
  | original | planned | constrained | shifted
  deriving DecidableEq

inductive Guests where
  | both | five | six | neither
  deriving DecidableEq

def Guests.of (x : Roster) : Guests :=
  if x 5 = 0 then (if x 6 = 0 then .neither else .six)
  else if x 6 = 0 then .five else .both

def tables : Guests → List Nat
  | .both => hosts ++ [5,6]
  | .five => hosts ++ [5]
  | .six => hosts ++ [6]
  | .neither => hosts

def stable (g : Guests) (i : Nat) :=
  if g = .six ∧ i = 5 then 6 else i

def reads (order : OrderOfPlay) (g : Guests) :=
  let plan := match order with
    | .original => tables .both
    | .planned => early.map Prod.fst
    | .constrained => late.map Prod.fst
    | .shifted => shifted.map Prod.fst
  plan.filter (tables g |>.contains ·)

def compact (g : Guests) (x : Roster) : Roster := x ∘ stable g

def win (x : Roster) := unanimous x && vote 5 (x 5) && vote 6 (x 6)

def answer (g : Guests) (x : Roster) :=
  if g = .both then win x else false

def config (order : OrderOfPlay) (g : Guests) : Ballot.Config :=
  let inputs := (reads order g).map fun t => (tables g).idxOf t + 1
  let n := (tables g).length
  let peers := inputs ++ (List.range n).map (·+1)
  let ref : Endpoint := match g with
    | .both => ⟨Six.Koto.BranchCertificate.program,Six.Koto.BranchCertificate.initial,peers⟩
    | .neither => ⟨Delay.Koto.BranchCertificate.program,Delay.Koto.BranchCertificate.initial,peers⟩
    | _ => ⟨Five.Koto.BranchCertificate.program,Five.Koto.BranchCertificate.initial,peers⟩
  ⟨n,inputs,ref,answer g⟩

private theorem replies (order : OrderOfPlay) (g : Guests) (x : Roster) :
    Ballot.Replies (config order g) x := by
  let check := fun o g (bs : List Bool) out =>
    let cfg := config o g
    replayPorts cfg.referee (Ballot.atRef cfg (cfg.reads.zip bs) out) =
      some (Ballot.returned out)
  have full : ∀ a b c d e f : Bool,
      let y := a && b && c && d && e && f
      check .original .both [a,b,c,d,e,f] y ∧
      check .planned .both [e,a,f,b,c,d] y ∧
      check .constrained .both [a,b,e,c,f,d] y ∧
      check .shifted .both [e,a,b,c,f,d] y := by decide +revert
  have short : ∀ a b c d e : Bool,
      check .original .five [a,b,c,d,e] false ∧
      check .planned .five [e,a,b,c,d] false ∧
      check .planned .six [a,e,b,c,d] false ∧
      check .constrained .five [a,b,e,c,d] false ∧
      check .constrained .six [a,b,c,e,d] false ∧
      check .original .neither [a,b,c,d] false := by decide +revert
  cases g with
  | both =>
    have proof := full (vote 1 (x 1)) (vote 2 (x 2)) (vote 3 (x 3)) (vote 4 (x 4))
      (vote 5 (x 5)) (vote 6 (x 6))
    cases order
    · exact proof.1
    · exact proof.2.1
    · exact proof.2.2.1
    · exact proof.2.2.2
  | five | six | neither =>
    have proof := short (vote 1 (x 1)) (vote 2 (x 2)) (vote 3 (x 3)) (vote 4 (x 4))
      (vote 5 (x 5))
    obtain ⟨_,_,_,_,_,_⟩ := proof
    cases order <;> assumption

theorem projects (order : OrderOfPlay) (g : Guests) (x : Roster) :
    Ballot.Projects (config order g) x := by
  cases order <;> cases g <;> rfl

/-- The player, table and referee images realize the indicated words
starting and ending with empty capacity-one queues. -/
theorem runs (order : OrderOfPlay) (g : Guests) (x : Roster) :
    let cfg := config order g
    Support.Realizes one (Ballot.game cfg x) (Ballot.finalRoom cfg x) (Ballot.words cfg x) :=
  Ballot.realizes (c := config order g) (x := x)
    (by cases order <;> cases g <;> decide) (by cases order <;> cases g <;> decide)
    (by cases order <;> cases g <;> decide) (projects order g x) (replies order g x)

theorem result (x : Roster) :
    answer (Guests.of x) (compact (Guests.of x) x) = win x := by
  by_cases a : x 5 = 0
  · simp [Guests.of,a,win,show vote 5 0 = false by decide]
    split <;> rfl
  by_cases b : x 6 = 0
  · simp [Guests.of,a,b,win,show vote 6 0 = false by decide,answer]
  · simp [Guests.of,a,b]
    rfl

#koto_audit runs
#koto_audit result

/-- Restore the original player numbers as well as the table number
when only the second guest table survives. -/
def name (g : Guests) (i : Nat) : Nat :=
  let n := (tables g).length
  let seat := i-n-1
  if i ≤ n then stable g i else 2*stable g (seat/2+1)+5+seat%2

def named (g : Guests) : Port → Port
  | .recv i b => .recv (name g i) b
  | .send i b => .send (name g i) b
  | .localAction => .localAction

private theorem sixth (p : Pairing) : vote 5 p = vote 6 p := by decide +revert

theorem retained (order : OrderOfPlay) (x : Roster)
    (i : Fin (3*(tables (Guests.of x)).length+1)) (other : i.val ≠ 0) :
    let g := Guests.of x
    name g i < 19 ∧
    (Ballot.ports (config order g) (compact g x) i).map (named g) =
      Ballot.ports (config .original .both) x (name g i) := by
  have eq := result x
  generalize Guests.of x = g at i other eq ⊢
  dsimp only
  simp only [Ballot.ports,config,other,eq,ite_false]
  rcases i with ⟨i,hi⟩
  have bounds : 0 < i := Nat.pos_of_ne_zero other
  cases g <;> simp only [tables,hosts,List.length_append,List.length_cons,List.length_nil] at hi <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega |
      simp [tables,hosts,name,stable,named,compact,Ballot.atTable,Ballot.atPlayer,Ballot.owner,
        Ballot.readyAt,answer,sixth]

#koto_audit retained

def sample (s : Slot Nat) (x : Roster) : Event Nat := (s,vote s.1 (x s.1))

def events (p : List (Slot Nat)) (g : Guests) (x : Roster) :=
  (p.filter fun s => (tables g).contains s.1).map (sample · x)

def consent (p : List (Slot Nat)) (g : Guests) (x : Roster) :=
  p.all fun s => (tables g).contains s.1 && (sample s x).2

private theorem voted (p : List (Slot Nat)) (g : Guests) (x : Roster)
    (legal : ∀ s ∈ p, s.1 ∉ tables g → removable s) :
    Play p (events p g x) (consent p g x) := by
  induction p with
  | nil => exact .nil
  | cons s t ih =>
    have tail := ih fun a ha => legal a (List.mem_cons_of_mem _ ha)
    by_cases mem : s.1 ∈ tables g
    · simp [events,consent,mem]
      exact .vote s (sample s x).2 tail
    · have opt := legal s List.mem_cons_self mem
      rcases s with ⟨a,k⟩
      change k = .optional at opt
      subst k
      change a ∉ tables g at mem
      simp [events,consent,mem]
      exact .omit a tail

def plan (o : OrderOfPlay) := if o = .planned then early else if o = .shifted then shifted else late

private theorem planned (o : OrderOfPlay) (g : Guests) (x : Roster) :
    (∀ s ∈ plan o, s.1 ∉ tables g → removable s) ∧
    consent (plan o) g x = answer g (compact g x) := by
  have e : early = [(5,.optional),required 1,(6,.optional),required 2,required 3,required 4] := rfl
  unfold plan
  split <;> try split
  all_goals cases g <;> simp [tables,hosts,required,removable,consent,sample,answer,win,unanimous,
    compact,stable,e,late,shifted,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]

theorem play (g : Guests) (x : Roster) :
    Play early (events early g x) (answer g (compact g x)) ∧
    Play late (events late g x) (answer g (compact g x)) ∧
    Play shifted (events shifted g x) (answer g (compact g x)) := by
  have make (o : OrderOfPlay) :
      Play (plan o) (events (plan o) g x) (answer g (compact g x)) := by
    obtain ⟨legal,eq⟩ := planned o g x
    exact eq ▸ voted _ _ _ legal
  exact ⟨make .planned,make .constrained,make .shifted⟩

theorem split_order (o : OrderOfPlay) {p q} (eq : plan o = p ++ q) (g : Guests) (x : Roster) :
    Play p (events p g x) (consent p g x) ∧ Play q (events q g x) (consent q g x) ∧
      (consent p g x && consent q g x) = answer g (compact g x) := by
  obtain ⟨legal,ok⟩ := planned o g x
  rw [eq] at legal ok
  exact ⟨voted p g x (fun s h => legal s (List.mem_append_left _ h)),
    voted q g x (fun s h => legal s (List.mem_append_right _ h)),by simpa [consent] using ok⟩

theorem split_play {p q} (eq : shifted = p ++ q) (g : Guests) (x : Roster) :
    ∃ b d, Play p (events p g x) b ∧ Play q (events q g x) d ∧
      (b && d) = answer g (compact g x) :=
  ⟨_,_,split_order .shifted eq g x⟩

private def lineup : List (Slot Nat) :=
  [(5,.optional),(6,.optional),required 1,required 2,required 3,required 4]

private def allReady (p : List (Slot Nat)) (x : Roster) :=
  p.all fun s => vote s.1 (x s.1)

private def seat (x : Roster) (t : Nat) (k : Pairing) : Roster :=
  fun i => if i = t then k else x i

private theorem member (x : Roster) {s : Slot Nat} (ok : s ∈ lineup) :
    s.1 ∈ tables (Guests.of x) ↔ s.1 ≤ 4 ∨ x s.1 ≠ 0 := by
  simp [lineup] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold Guests.of <;> split <;> split <;> simp_all [tables,hosts,required]

private theorem fresh {p : List (Slot Nat)} {i : Nat} (x : Roster) (k : Pairing)
    (valid : ∀ s ∈ p, s ∈ lineup) (unused : i ∉ p.map Prod.fst) :
    let y := seat x i k
    events p (Guests.of y) y = events p (Guests.of x) x ∧ allReady p y = allReady p x := by
  intro y
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons s p ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at unused
    have eq : y s.1 = x s.1 := ite_eq_right (Ne.symm unused.1)
    have mem := member y (valid s List.mem_cons_self)
    rw [eq,← member x (valid s List.mem_cons_self)] at mem
    obtain ⟨ev,ans⟩ := ih (fun a h => valid a (by simp [h])) unused.2
    simp [events,sample] at ev
    unfold allReady at ans
    by_cases admitted : s.1 ∈ tables (Guests.of x) <;>
      simp [events,allReady,mem,admitted,ev,ans,sample,eq]

private theorem produce {p : List (Slot Nat)} {w d} (h : Play p w d)
    (valid : ∀ s ∈ p, s ∈ lineup) (names : (p.map Prod.fst).Nodup) :
    ∃ x, events p (Guests.of x) x = w ∧ allReady p x = d := by
  induction h with
  | nil => exact ⟨fun _ => 0,rfl,rfl⟩
  | @vote p w d s b h ih =>
    rw [List.map_cons,List.nodup_cons] at names
    have tail := fun a (ha : a ∈ p) => valid a (List.mem_cons_of_mem s ha)
    obtain ⟨x,rfl,rfl⟩ := ih tail names.2
    let k : Pairing := if b then 3 else 1
    let y := seat x s.1 k
    have here := valid s List.mem_cons_self
    have yes : vote s.1 k = b := by
      have any : ∀ i : Fin 7, ∀ v : Bool, vote i (if v then 3 else 1) = v := by decide
      have bound : s.1 < 7 := by
        simp [lineup] at here
        rcases here with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact any ⟨_,bound⟩ b
    have mem : s.1 ∈ tables (Guests.of y) :=
      (member y here).mpr (.inr (by simp [y,seat,k]; split <;> decide))
    obtain ⟨ev,ans⟩ := fresh x k tail names.1
    refine ⟨y,?_,?_⟩
    · rw [← ev]
      simp [events,mem,show sample s y = (s,b) by simp [sample,y,seat,yes]]
      rfl
    · rw [← ans]
      simp [allReady,y,seat,yes]
  | @«omit» p w d a h ih =>
    rw [List.map_cons,List.nodup_cons] at names
    have tail := fun s (hs : s ∈ p) => valid s (List.mem_cons_of_mem _ hs)
    obtain ⟨x,rfl,_⟩ := ih tail names.2
    let y := seat x a 0
    have here := valid (a,.optional) List.mem_cons_self
    have opt : a = 5 ∨ a = 6 := by simpa [lineup,required] using here
    have absent : a ∉ tables (Guests.of y) := by
      rw [show a = (a,Kind.optional).1 from rfl,member y here]
      simp [y,seat]
      omega
    have no : vote a 0 = false := by rcases opt with rfl|rfl <;> decide
    refine ⟨y,?_,?_⟩
    · rw [← (fresh x 0 tail names.1).1]
      simp [events,absent]
      rfl
    · simp [allReady,y,seat,no]

/-- Every abstract play in the lower bound has an actual choice of
players. Two away players witness omission, one ready player witnesses
a present negative vote and two ready players witness a positive vote. -/
theorem covers {p : List (Slot Nat)} {b w d} (ok : Legal hosts (windows b) p)
    (h : Play p w d) : ∃ x, events p (Guests.of x) x = w ∧ win x = d := by
  have perm : p.Perm lineup := ok.slots
  obtain ⟨x,ev,rfl⟩ := produce h (fun _ hs => perm.mem_iff.mp hs)
    ((perm.map Prod.fst).nodup_iff.mpr (by decide))
  refine ⟨x,ev,?_⟩
  unfold allReady
  rw [perm.all_eq]
  simp [win,unanimous,lineup,required,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]

#koto_audit covers

/-- The obstruction already holds for observations from actual lineups. -/
theorem lineup_bound {p : List (Slot Nat)} (ok : Legal hosts (windows true) p)
    (m : Machine) (f : Event Nat → Fin 3) :
    ¬ ∀ x, (m.on f).decideOn (events p (Guests.of x) x) = .inr (win x) := by
  intro works
  apply blocked p ok
  refine ⟨m,f,?_⟩
  intro w d play
  obtain ⟨x,rfl,rfl⟩ := covers ok play
  exact works x

#koto_audit lineup_bound

def tag (i : Nat) (b : Bool) : Event Nat :=
  (if i ≤ 4 then required i else (i,.optional), b)

def see (g : Guests) (z : Port) : Option (Event Nat) :=
  (Ballot.see z).map fun (i,b) => tag (stable g i) b

theorem received (o : OrderOfPlay) (usePlan : o ≠ .original) (g : Guests) (x : Roster) :
    (Ballot.ports (config o g) (compact g x) 0).filterMap (see g) = events (plan o) g x := by
  cases o <;> cases g <;> first | contradiction | rfl | skip
  · exact congrArg (fun b => [sample (required 1) x,tag 6 b,sample (required 2) x,
      sample (required 3) x,sample (required 4) x]) (sixth (x 6))
  all_goals exact congrArg (fun b => [sample (required 1) x,sample (required 2) x,
      sample (required 3) x,tag 6 b,sample (required 4) x]) (sixth (x 6))

open Resize.Reports in
/-- A published decision is stable on every prefix, including after a
certified FIFO resize. A stopped game has its verdict and no queued data. -/
theorem observes {S : Type} (o : OrderOfPlay) (usePlan : o ≠ .original)
    (m : Observer S (Event Nat)) (exactly : Exact m (plan o)) (x : Roster)
    {base w current u}
    (path : LiveRun one (Ballot.game (config o (Guests.of x)) (compact (Guests.of x) x))
      base w current u) :
    let g := Guests.of x
    let verdict := m.decideOn ((localWord 0 w).filterMap (see g))
    (∀ b, verdict = .inr b → b = win x) ∧
    (Stopped current u → verdict = .inr (win x) ∧
      u = Ballot.finalRoom (config o g) (compact g x)) := by
  intro g verdict
  let y := compact g x
  let c := config o g
  have fit : Link.Buffered.Fits one (Ballot.game c y).queues := fun _ => Nat.zero_le _
  obtain ⟨run,_,_⟩ := path.preserves fit
  have ref := runs o g y
  have stop : Stopped one (Ballot.finalRoom c y) := stopped_of_returns (fun _ => rfl)
  have word : (Ballot.words c y 0).filterMap (see g) = events (plan o) g x :=
    (congrArg (List.filterMap (see g)) (Ballot.projections (projects o g y) ⟨0,by omega⟩)).trans
      (received o usePlan g x)
  have complete : m.decideOn ((Ballot.words c y 0).filterMap (see g)) = .inr (win x) := by
    rw [word,← result x]
    apply exactly
    unfold plan
    split
    · exact (play g x).1
    · split
      · exact (play g x).2.2
      · exact (play g x).2.1
  have pre := (Support.observed_iff ref stop ⟨0,by omega⟩ (see g)
    ((localWord 0 w).filterMap (see g))).mp ⟨_,_,run,rfl⟩
  refine ⟨fun b eq => Sum.inr.inj ((m.persistent pre eq).symm.trans complete),?_⟩
  intro done
  obtain ⟨_,replay,ports⟩ := ref
  have still : Stopped one u := fun e v st => done e v ((path.enabled fit).mpr st)
  obtain ⟨final,eq⟩ := maximal_result run still replay stop
  refine ⟨?_,final⟩
  unfold verdict
  have same : localWord 0 w = Ballot.words c y 0 := (eq ⟨0,by omega⟩).trans (ports 0)
  rw [same]
  exact complete

#koto_audit observes

/-- Emit only static labels and the transition table. All three
start in state zero. The next two indices mean reject and accept. -/
structure Code where
  labels : Array (Array Nat)
  next : Array (Array Nat)
  deriving Lean.ToJson

def emit {S : Type} {n k : Nat} (states : Fin k → S) (index : S → Nat)
    (m : Observer S (Fin n)) (f : Event Nat → Fin n) : Code :=
  ⟨Array.ofFn fun i : Fin 6 => #[(f (tag (i.val+1) false)).val,(f (tag (i.val+1) true)).val],
    Array.ofFn fun i => Array.ofFn fun x => match m.step (states i) x with
      | .inl r => index r
      | .inr b => k + b.toNat⟩

def bit := emit (fun i : Fin 2 => i != 0) Bool.toNat (machine early.length) (disclose (distance early))
def extraLetter := emit (fun i : Fin 2 => i != 0) Bool.toNat fourth four
def extraState := emit (fun i : Fin 3 => i) Fin.val (modular 2 5) three

def Lookup {S : Type} {n : Nat} (code : Code) (index : S → Nat) (states : Nat)
    (m : Observer S (Fin n)) (f : Event Nat → Fin n) :=
  index m.start = 0 ∧ code.next.size = states ∧
  (∀ (i : Fin 6) (v : Bool), (code.labels[i.val]?.bind (·[v.toNat]?)) =
    some (f (tag (i.val+1) v)).val) ∧
  (∀ q (x : Fin n), (code.next[index q]?.bind (·[x.val]?)) =
    some (match m.step q x with
      | .inl r => index r
      | .inr b => states + b.toNat))

theorem lookup :
    Lookup bit Bool.toNat 2 (machine early.length) (disclose (distance early)) ∧
    Lookup extraLetter Bool.toNat 2 fourth four ∧
    Lookup extraState Fin.val 3 (modular 2 5) three := by
  unfold Lookup
  decide

#koto_audit lookup

def exportRooms (basePath : String) : IO Unit := do
  let write := fun label (json : Lean.Json) =>
    IO.FS.writeFile (basePath ++ "-" ++ label ++ ".json") (json.compress ++ "\n")
  write "code" (Lean.Json.mkObj [("bit",Lean.toJson bit),("extraLetter",Lean.toJson extraLetter),
    ("extraState",Lean.toJson extraState)])
  for (o,key) in [(OrderOfPlay.original,"original"),(.planned,"planned"),
                  (.constrained,"constrained"),(.shifted,"shifted")] do
    for (g,suffix,source) in [(Guests.both,"56","six"),(.five,"5","five"),(.six,"6","five"),
                              (.neither,"0","four")] do
      if o != .original || g == .both then
        write (key ++ "-" ++ suffix) (Ballot.manifest source (tables g) (reads o g))

end Koto.Regions.SixTables
