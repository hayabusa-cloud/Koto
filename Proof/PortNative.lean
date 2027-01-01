import Proof.PortStorage

/-! A concrete host call is selected by the same program counter as its
    operand. Only an exchange consumes a peer. Physical copies can outlive
    the decision that produced their rank. -/
namespace Koto.Port.Native

open Sequence (Resource)

abbrev Row := Op × Option Nat

def rows (i : Nat) (plan : List Beat) : List Row :=
  plan.filterMap fun b => (b.atRole i).map fun a => (a, b.peer i)

theorem compose (i : Nat) (xs ys : List Beat) :
    rows i (xs ++ ys) = rows i xs ++ rows i ys := List.filterMap_append

theorem localCode (i : Nat) (plan : List Beat) :
    (rows i plan).map Prod.fst = project i plan := by
  induction plan with
  | nil => rfl
  | cons a rest ih =>
    cases h : a.atRole i <;> simp [rows,project,h] at ih ⊢ <;> exact ih

theorem partners (i : Nat) (plan : List Beat) :
    (rows i plan).filterMap Prod.snd = peers i plan := by
  induction plan with
  | nil => rfl
  | cons b rest ih =>
    cases h : b.atRole i with
    | none =>
      have absent : b.peer i = none := by
        cases b <;> simp only [Beat.atRole,Beat.peer] at h ⊢ <;> split at h <;> simp_all
      simp [rows,peers,h,absent] at ih ⊢
      exact ih
    | some a =>
      cases e : b.peer i <;> simp [rows,peers,h,e] at ih ⊢ <;> exact ih

inductive Call where
  | read (peer : Nat)
  | borrow (peer receipt : Nat)
  | send (peer receipt : Nat)
  | release (receipt : Nat)
  | create (cell : Nat)
  | take (peer cell : Nat)
  | give (peer receipt cell : Nat)
  | readInto (peer cell : Nat)
  | sendFrom (peer receipt cell : Nat)
  | dropCell (cell : Nat)
  | close
  | ret
  deriving DecidableEq, Repr

def Call.peer : Call → Option Nat
  | .read i | .send i _ | .take i _ | .give i .. | .readInto i _ | .sendFrom i .. => some i
  | _ => none

def Call.cells : Call → Nat
  | .create i | .take _ i | .give _ _ i | .readInto _ i | .sendFrom _ _ i | .dropCell i => i+1
  | _ => 0

/-- Each record is tied to one endpoint. A named borrow is resolved by
    its unique send, even when other sends precede its release. -/
def binding : Row → Option (Option Resource × Nat)
  | (.send _ _ r _, some j) => some (r,j)
  | (.delegate _, some j) => some (none,j)
  | _ => none

def bindings (rs : List Row) : List (Option Resource × Nat) :=
  rs.filterMap binding

def loan (rs : List Row) (r : Resource) : Option (Nat × Nat) := do
  guard (r.kind = .buffer)
  guard (rs.any fun | (.acquire s,_) => s == r | _ => false)
  guard (!rs.any fun
    | (.recv _ _ (some s),_) | (.accept s,_) | (.delegate s,_) => s == r
    | _ => false)
  let [((_,i),n)] := (bindings rs).zipIdx.filter (fun x => x.1.1 == some r) | none
  return (i,n)

namespace Frames

/-- Imported words occupy the first cells in declaration order. Later
    introductions take their addresses from the actual calls. A draft
    uses no cell and gets the out-of-range sentinel. -/
def layout (width : Nat) (cs : List Call) (initial : Nat) : Target.Layout :=
  ⟨width, List.range initial ++ cs.filterMap fun
    | .create i | .take _ i => some i
    | .borrow .. => some width
    | _ => none⟩

def update (held : List Resource) : Op → List Resource
  | .acquire r | .accept r => r :: held
  | .release r | .delegate r => held.erase r
  | _ => held

def resident (rs : List Row) (held : List Resource) : List Nat :=
  held.filterMap fun r => if (loan rs r).isSome then none else some r.name

/-- Include the empty prefix. Only an actual acquisition can reserve a
    provider draft, even when an imported buffer has a single send. -/
def cuts (rs : List Row) (initial : List Resource) : List (List Nat) :=
  ((rs.map Prod.fst).scanl update initial).map (resident rs)

def valid (rs : List Row) (l : Target.Layout) (initial : List Resource) : Bool :=
  let sets := cuts rs initial
  sets.all l.fits && sets.any (fun live => live.length == l.width)

theorem separate {rs : List Row} {l : Target.Layout} {initial} (ok : valid rs l initial)
    {live : List Nat} (cut : live ∈ cuts rs initial) :
    (∀ i ∈ live, l.addr i < l.width) ∧ live.Pairwise (fun i j => l.addr i ≠ l.addr j) := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at ok
  simpa [Target.Layout.fits, List.all_eq_true, List.Nodup, List.pairwise_map] using ok.1 live cut

/-- Even a competing assignment that can move every live word at each
    cut needs at least this many cells. -/
theorem minimum {rs : List Row} {l : Target.Layout} {initial} (ok : valid rs l initial)
    {width : Nat} (room : ∀ live ∈ cuts rs initial, ∃ cells, (Target.Layout.mk width cells).fits live) :
    l.width ≤ width := by
  simp only [valid, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at ok
  obtain ⟨live,cut,full⟩ := ok.2
  obtain ⟨_,fits⟩ := room live cut
  rw [← full]
  exact Target.Layout.fits_length fits

end Frames

-- A send-only buffer can be the provider draft itself. Otherwise its
-- contents survive multiple uses and may cross a FIFO exactly once.
def select (rs : List Row) (frames : Target.Layout) (pc : Nat) : Row → Option Call
  | (.recv _ _ none, some i) => some (.read i)
  | (.recv _ _ (some r), some i) => if r.kind = .buffer then some (.readInto i (frames.addr r.name)) else none
  | (.send _ _ slot _, some i) =>
    let n := (bindings (rs.take pc)).length
    match slot with
    | none => some (.send i n)
    | some r =>
      if r.kind ≠ .buffer then none
      else if (loan rs r).isSome then some (.send i n) else some (.sendFrom i n (frames.addr r.name))
  | (.acquire r, none) => if r.kind ≠ .buffer then none else
    some (match loan rs r with | some (i,n) => .borrow i n | none => .create (frames.addr r.name))
  | (.release r, none) => if r.kind ≠ .buffer then none else
    some (match loan rs r with | some (_,n) => .release n | none => .dropCell (frames.addr r.name))
  | (.delegate r, some i) => if r.kind = .buffer then
      some (.give i (bindings (rs.take pc)).length (frames.addr r.name)) else none
  | (.accept r, some i) => if r.kind = .buffer then some (.take i (frames.addr r.name)) else none
  | (.close, none) => some .close
  | (.ret .., none) => some .ret
  | _ => none

def code (rs : List Row) (frames : Target.Layout) : List (Option Call) :=
  rs.zipIdx.map fun (r,k) => select rs frames k r

theorem atPC (rs : List Row) (frames : Target.Layout) (pc : Nat) :
    (code rs frames)[pc]? = (rs[pc]?).map (select rs frames pc) := by
  simp [code,List.getElem?_zipIdx,Function.comp_def]

/-- Borrow and release refer to a record without producing an output. -/
def Call.outputIndex : Call → Option Nat
  | .send _ n | .sendFrom _ n _ | .give _ n _ => some n
  | _ => none

/-- Number the outputs of a role across all its peers, including transfers. -/
def outputAt (rs : List Row) (pc : Nat) (r : Row) : Option Nat :=
  (binding r).map fun _ => (bindings (rs.take pc)).length

def outputs (rs : List Row) : List (Option Nat) :=
  rs.zipIdx.map fun (r,k) => outputAt rs k r

theorem selectedAddress {rs : List Row} {frames : Target.Layout} {pc : Nat} {r : Row} {c : Call}
    (h : select rs frames pc r = some c) : (c.peer,c.outputIndex) = (r.2,outputAt rs pc r) := by
  obtain ⟨a,b⟩ := r
  cases a <;> cases b
  case recv.some _ _ slot _ =>
    cases slot <;> simp [select] at h <;> grind [Call.peer,Call.outputIndex,outputAt,binding]
  all_goals simp only [select] at h <;>
    repeat' first | split at h | contradiction | injection h with e; subst c; rfl

theorem samePeer {rs : List Row} {frames : Target.Layout} {pc : Nat} {r : Row} {c : Call}
    (h : select rs frames pc r = some c) : c.peer = r.2 :=
  congrArg Prod.fst (selectedAddress h)

theorem projectedOutputs {rs : List Row} {frames : Target.Layout} {cs : List Call}
    (checked : code rs frames = cs.map some) : cs.map Call.outputIndex = outputs rs := by
  unfold code at checked
  unfold outputs
  generalize rs.zipIdx = xs at checked ⊢
  induction xs generalizing cs with
  | nil => cases cs <;> simp_all
  | cons x xs ih =>
    cases cs with
    | nil => simp at checked
    | cons c cs =>
      simp only [List.map_cons, List.cons.injEq] at checked
      rw [List.map_cons, List.map_cons, ih checked.2]
      exact congrArg (· :: _) (congrArg Prod.snd (selectedAddress checked.1))

/-- Every projected action, including a purely local one, selects its
    partner from the same address as the instruction. -/
theorem rowAt {p : Interface} {i : Nat} {plan : List Beat}
    (proj : project i plan = p.code)
    {l es d a rest} (runOk : run l (start p) es = some d) (next : d.rest = a :: rest) :
    ∃ j, (rows i plan)[p.code.length - d.rest.length]? = some (a,j) := by
  obtain ⟨past,cut,_⟩ := Target.address (direct runOk)
  change p.code = past ++ d.rest at cut
  have addr : p.code.length - d.rest.length = past.length := by rw [cut,List.length_append]; omega
  rw [addr]
  have atOp : ((rows i plan).map Prod.fst)[past.length]? = some a := by
    rw [localCode,proj,cut,next,List.getElem?_append_right (Nat.le_refl _)]
    simp
  rw [List.getElem?_map] at atOp
  obtain ⟨⟨x,j⟩,atRow,eq⟩ := Option.map_eq_some_iff.mp atOp
  change x = a at eq
  subst x
  exact ⟨j,atRow⟩

/-- Link an arbitrary successful local prefix to the actual call at that
    address. No additional peer cursor survives in the running worker. -/
theorem dispatch {p : Interface} {i : Nat} {plan : List Beat} {cs : List Call}
    {frames : Target.Layout}
    (proj : project i plan = p.code) (checked : code (rows i plan) frames = cs.map some)
    {l es d a rest} (runOk : run l (start p) es = some d) (next : d.rest = a :: rest) :
    ∃ c, cs[p.code.length - d.rest.length]? = some c ∧
      (rows i plan)[p.code.length - d.rest.length]? = some (a,c.peer) ∧
      select (rows i plan) frames (p.code.length - d.rest.length) (a,c.peer) = some c := by
  obtain ⟨j,atRow⟩ := rowAt proj runOk next
  have here := atPC (rows i plan) frames (p.code.length - d.rest.length)
  rw [checked,List.getElem?_map,atRow,Option.map_some] at here
  cases read : cs[(p.code.length - d.rest.length)]? with
  | none => simp [read] at here
  | some c =>
    simp [read] at here
    have peer : c.peer = j := samePeer here.symm
    exact ⟨c,rfl,by rw [peer]; exact atRow,by rw [peer]; exact here.symm⟩

/-- A buffer transfer uses the same ordered lane as ordinary messages.
    Both static addresses are forced by the linked exchange. The physical
    copy has an output index on the old owner, never a second local claim. -/
theorem transfer (src dst : Target.Layout) {ps : List Interface} {past rest : List Beat} {i j : Nat}
    {x y : Resource} (buffer : x.kind = .buffer)
    (ok : linked ps (past ++ .exchange i j (.delegate x) (.accept y) :: rest)) :
    let plan := past ++ .exchange i j (.delegate x) (.accept y) :: rest
    let a := rows i plan
    let b := rows j plan
    let p := (rows i past).length
    let q := (rows j past).length
    (code a src)[p]? = some (some (.give j (bindings (a.take p)).length (src.addr x.name))) ∧
    (code b dst)[q]? = some (some (.take i (dst.addr y.name))) ∧
    ∀ l r, Ownership.Unique (l ++ ⟨x,.active i⟩ :: r) →
      Ownership.Unique (l ++ ⟨x,.transit i j p⟩ :: r) ∧
      Ownership.Unique (l ++ ⟨x,.active j⟩ :: r) := by
  obtain ⟨ne,paired,_,_⟩ := exchange ok
  have same : y.kind = .buffer := by
    symm
    simpa [dual,buffer] using paired
  dsimp only
  refine ⟨?_,?_,fun l r h => escrow ne _ x l r h⟩
  · rw [atPC,compose,List.getElem?_append_right (Nat.le_refl _)]
    simp [rows,Beat.atRole,Beat.peer,select,buffer]
  · rw [atPC,compose,List.getElem?_append_right (Nat.le_refl _)]
    simp [rows,Beat.atRole,Beat.peer,select,same,Ne.symm ne]

theorem delegate_clear {l c d x rest} (atGive : c.rest = .delegate x :: rest)
    (issued : poll l c true none = some d) : Lifetime.Clear l c.ledger x := by
  simp [poll,atGive,calls,guard] at issued
  exact fun _ live loan => release_requires_clear (c := {c with rest}) live loan issued

/-! At a deployment cut the pending service obligations are indexed by
    physical attempts. For each attempt, give an absolute upper bound on
    readiness and an upper bound on service once ready. -/
namespace Service

structure Bound where
  ready : Nat
  cost : Nat
  deriving DecidableEq, Repr

def finish : List Bound → Nat → Nat
  | [], t => t
  | b :: bs, t => finish bs (max t b.ready + b.cost)

def work (bs : List Bound) := (bs.map Bound.cost).sum

theorem form (bs : List Bound) (t : Nat) :
    finish bs t = max (t + work bs) (finish bs 0) := by
  induction bs generalizing t with
  | nil => simp [finish,work]
  | cons b bs ih =>
    simp only [finish]
    rw [ih,ih (max 0 _ + _)]
    simp only [work,List.map_cons,List.sum_cons]
    omega

def summary (bs : List Bound) := (work bs,finish bs 0)

def compose (x y : Nat × Nat) := (x.1 + y.1,max (x.2 + y.1) y.2)

theorem append (xs ys : List Bound) :
    summary (xs ++ ys) = compose (summary xs) (summary ys) := by
  have h (t : Nat) : finish (xs ++ ys) t = finish ys (finish xs t) := by
    induction xs generalizing t <;> simp_all [finish]
  simp only [summary,compose,h]
  rw [form ys]
  simp [work]

/-- A legal schedule may improve any bound. The upper envelope is
    attainable if every obligation uses its entire allowance. -/
inductive Admits : List Bound → Nat → Nat → Prop where
  | nil (t) : Admits [] t t
  | cons {b bs t u v} (ordered : t ≤ u) (served : u ≤ max t b.ready + b.cost)
      (rest : Admits bs u v) : Admits (b :: bs) t v

theorem allBy (bs : List Bound) (t due : Nat) :
    (∀ u, Admits bs t u → u ≤ due) ↔ finish bs t ≤ due := by
  constructor
  · intro all
    apply all
    clear all
    induction bs generalizing t with
    | nil => exact .nil _
    | cons b bs ih => exact .cons (by omega) (Nat.le_refl _) (ih _)
  · intro upper u h
    induction h with
    | nil => exact upper
    | cons ord one tail ih =>
      apply ih
      simp only [finish] at upper
      rw [form] at upper ⊢
      omega

/-- Exact for every initial time and deadline. These two numbers also
    suffice under any common prefix and suffix by the append law. -/
theorem exact (xs ys : List Bound) :
    summary xs = summary ys ↔ ∀ t due,
      (∀ u, Admits xs t u → u ≤ due) ↔ (∀ u, Admits ys t u → u ≤ due) := by
  simp only [allBy, summary, Prod.mk.injEq]
  constructor
  · intro h t due
    rw [form xs,form ys,h.1,h.2]
  · intro eq
    have same (t) : finish xs t = finish ys t :=
      Nat.le_antisymm ((eq t _).mpr (Nat.le_refl _)) ((eq t _).mp (Nat.le_refl _))
    let t := finish xs 0 + finish ys 0
    have large := same t
    rw [form xs t,form ys t] at large
    unfold t at large
    exact ⟨by omega,same 0⟩

/-- One bound per attempted host call, including refusals. Changing
    workers cannot refund an attempt or reset absolute readiness. -/
theorem atCut {l c d es budget residual} {bs : List Bound} {t u due : Nat}
    (h : run l c es = some d)
    (paid : meter budget ((attempts es).map Prod.fst) = some residual)
    (size : remaining (erase c) = budget.length)
    (aligned : bs.length = (attempts es).length)
    (served : Admits bs t u)
    (fits : max (t + (summary bs).1) (summary bs).2 ≤ due) :
    u ≤ due ∧ bs.length + charge residual ≤ charge budget ∧
      (charge budget ≤ bs.length → remaining (erase d) = 0) := by
  refine ⟨(allBy bs t due).mpr ?_ _ served,by rw [aligned]; exact deadline h paid size⟩
  rw [form]
  exact fits

end Service

/-! A borrowed send already has its original record. An anonymous send
    first reserves it at the send. A retry is optional and has a different
    record, retained until final drain. Count the potential retry as soon
    as it becomes possible. Delaying it can only decrease prefix demand. -/
namespace Capacity

def delta (rs : List Row) (lane : Option Nat) (retry : Bool) (row : Row) : Int :=
  let atPeer := fun i (n : Int) => if lane.all (· == i) then n else 0
  match row with
  | (.acquire r, _) => ((loan rs r).map fun p => atPeer p.1 1).getD 0
  | (.send _ _ slot _, some i) =>
      atPeer i ((if (slot.bind (loan rs)).isSome then 0 else 1) + if retry then 1 else 0)
  | (.delegate _, some i) => atPeer i 1
  | (.release r, _) => ((loan rs r).map fun p => atPeer p.1 (-1)).getD 0
  | _ => 0

abbrev change (rs : List Row) (lane : Option Nat) := delta rs lane true

def peak : List Int → Int
  | [] => 0
  | z :: zs => max 0 (z + peak zs)

def demand (rs : List Row) (lane : Option Nat) : Nat :=
  (peak (rs.map (change rs lane))).toNat

/-- The native provider provisions one uniform table per peer. The
    policy charges actual reservations from one shared pool. -/
def config (rs : List Row) (count : Nat) :=
  let peers := (List.range count).filter fun i => rs.any (fun r => r.2 == some i)
  let inputs := peers.map fun i => (i, (rs.filter fun r => match r with
    | (.recv ..,some j) | (.accept _,some j) => i == j
    | _ => false).length)
  let records := peers.foldl (fun n i => max n (demand rs (some i))) 1
  (inputs,(bindings rs).length,records,demand rs none)

theorem upper (xs ys : List Int) : xs.sum ≤ peak (xs ++ ys) := by
  induction xs with
  | nil => cases ys <;> simp [peak] <;> omega
  | cons x xs ih => simp only [List.cons_append,List.sum_cons,peak]; omega

theorem attained (zs : List Int) : ∃ xs ys, zs = xs ++ ys ∧ xs.sum = peak zs := by
  induction zs with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons z zs ih =>
    obtain ⟨xs,ys,eq,w⟩ := ih
    by_cases h : z + peak zs ≤ 0
    · exact ⟨[],_,rfl,by simp [peak]; omega⟩
    · exact ⟨z :: xs,ys,by rw [eq]; rfl,by simp [peak,w]; omega⟩

def Safe (zs : List Int) (room : Int) :=
  ∀ xs ys : List Int, zs = xs ++ ys → xs.sum ≤ room

theorem minimum (zs : List Int) (room : Int) : Safe zs room ↔ peak zs ≤ room := by
  obtain ⟨xs,ys,eq,w⟩ := attained zs
  exact ⟨fun ok => w ▸ ok xs ys eq, fun ok a b split => Int.le_trans (upper a b) (split ▸ ok)⟩

theorem bound (rs : List Row) (lane : Option Nat) (n : Nat) :
    Safe (rs.map (change rs lane)) n ↔ demand rs lane ≤ n := by
  rw [minimum]
  unfold demand
  omega

def reserve (rs : List Row) (lane : Option Nat) (again : Nat → Bool) :
    Nat → List Row → List Int
  | _, [] => []
  | k, a :: more => delta rs lane (again k) a :: reserve rs lane again (k+1) more

private theorem more (rs : List Row) (lane : Option Nat) (a : Row) (b : Bool) :
    delta rs lane b a ≤ change rs lane a := by
  obtain ⟨op,i⟩ := a
  cases op <;> cases i <;> simp [change,delta]
  split <;> cases b <;> simp <;> omega

/-- Necessary and sufficient over all subsets of sends retried once.
    A retry reserves its record at the original send in this accounting
    model. Physical allocation may be delayed until loss is reported. -/
theorem allLosses (rs : List Row) (lane : Option Nat) (n : Nat) :
    (∀ again, Safe (reserve rs lane again 0 rs) n) ↔ demand rs lane ≤ n := by
  rw [← bound]
  simp only [minimum]
  constructor
  · intro h
    have every (xs : List Row) (k) :
        reserve rs lane (fun _ => true) k xs = xs.map (change rs lane) := by
      induction xs generalizing k <;> simp_all [reserve,change]
    simpa only [every] using h (fun _ => true)
  · intro h again
    have sub (xs : List Row) (k) :
        peak (reserve rs lane again k xs) ≤ peak (xs.map (change rs lane)) := by
      induction xs generalizing k with
      | nil => simp [reserve]
      | cons a xs ih =>
        simp only [reserve,peak,List.map_cons]
        have := more rs lane a (again k)
        specialize ih (k+1)
        omega
    exact Int.le_trans (sub rs 0) h

theorem append (xs ys : List Int) :
    peak (xs ++ ys) = max (peak xs) (xs.sum + peak ys) := by
  induction xs with
  | nil => cases ys <;> simp [peak]
  | cons x xs ih => simp only [List.cons_append,List.sum_cons,peak,ih]; omega

/-- The current peak alone loses the effect of retaining a receipt into
    the next component. A sufficiently large suffix observes the balance. -/
theorem context (xs ys : List Int) :
    peak xs = peak ys ∧ xs.sum = ys.sum ↔
      ∀ tail cap, Safe (xs ++ tail) cap ↔ Safe (ys ++ tail) cap := by
  simp only [minimum]
  constructor
  · intro h tail cap
    rw [append,append,h.1,h.2]
  · intro eq
    have same (zs) : peak (xs ++ zs) = peak (ys ++ zs) :=
      Int.le_antisymm ((eq zs _).mpr (Int.le_refl _)) ((eq zs _).mp (Int.le_refl _))
    have u := upper xs []
    have v := upper ys []
    simp only [List.append_nil] at u v
    have h := same [peak xs - xs.sum + (peak ys - ys.sum)]
    rw [append,append] at h
    simp only [peak] at h
    exact ⟨by simpa using same [],by omega⟩

end Capacity

/-- Contextual replacement for a fixed route. The same statement applies
    to shared capacity by aggregating the route charges before taking a
    peak. The bound on a poll includes owner and network service. -/
theorem interchangeable (xs ys : List Int) (bs cs : List Service.Bound) :
    (Capacity.peak xs = Capacity.peak ys ∧ xs.sum = ys.sum) ∧
      Service.summary bs = Service.summary cs ↔
    ∀ tail cap t due,
      (Capacity.Safe (xs ++ tail) cap ∧ (∀ u, Service.Admits bs t u → u ≤ due)) ↔
      (Capacity.Safe (ys ++ tail) cap ∧ (∀ u, Service.Admits cs t u → u ≤ due)) := by
  rw [Capacity.context, Service.exact]
  simp only [Capacity.minimum, Service.allBy]
  constructor
  · rintro ⟨c,s⟩ tail cap t due
    rw [c,s]
  · intro joint
    constructor
    · intro tail cap
      specialize joint tail cap 0 (max (Service.finish bs 0) (Service.finish cs 0))
      omega
    · intro t due
      specialize joint [] (max (Capacity.peak xs) (Capacity.peak ys)) t due
      simp only [List.append_nil] at joint
      omega

end Koto.Port.Native
