import Proof.Artifact
import Proof.PortPending
import Proof.PortMonitorGo
import Proof.PortGroups
import Proof.PortUpdateFile
import Proof.ReplayJSON

/-! One turn projects to a local history at each port. Omission of a
    projection is different from observing a port with no further grants. -/
namespace Koto.Port.Cut.Handoff

open Lean (Json toJson)
open Lifetime (Key)

structure Site (n : Nat) where
  source : String
  history : String
  endpoint : Interface
  loans : Lifetime.Loans
  events : List Event
  cut : Cursor
  inputs : Fin n → List Nat
  stored : Option (List Key)
  known : Option (List Key)
  target : Option (List Key)
  layout : Target.Layout
  allocation : layout.valid endpoint.code
  inputBytes : ByteArray
  historyBytes : ByteArray
  slots : List String
  credit : Option (List Nat)

variable {n : Nat}

namespace Site

variable (s : Site n)

def problem : CutData (Fin n) := ⟨s.cut,s.inputs⟩

def varied (x : Fin n) :=
  Specification.vary (s.inputs x) s.endpoint.code 0 s.events

def accepts :=
  [s.stored,s.known,s.target].all (fun grant => grant.all fun keys =>
    decide keys.Nodup && keys.all s.cut.ledger.live.contains) &&
  (List.finRange n).all fun x =>
    (s.inputs x).length == s.cut.data.length &&
    decide (run s.loans (start s.endpoint) (s.varied x) = some (localAt s.problem x))

theorem grants (ok : s.accepts) {keys}
    (member : some keys ∈ [s.stored,s.known,s.target]) :
    keys.Nodup ∧ keys ⊆ s.cut.ledger.live := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ member
  simpa [List.subset_def] using h

theorem reaches (ok : s.accepts) (x) :
    (s.inputs x).length = s.cut.data.length ∧
    run s.loans (start s.endpoint) (s.varied x) = some (localAt s.problem x) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 x (List.mem_finRange _)
  simpa using h

/-- Compute pair depths once per port. Every view uses the same numbering
    of turns, even when a local history occurs in several turns. -/
def columns : (Option (List Key) → Fin n → Nat) :=
  let matrix := depths s.problem (List.finRange n)
  fun grant => match grant with
  | none => fun _ => 0
  | some done =>
    let values := (classify matrix s.cut.rest s.loans s.cut done).toArray
    fun x => values[x.val]?.getD 0

def atGrant (grant : Option (List Key)) (x : Fin n) : Nat :=
  match grant with
  | none => 0
  | some done => Menu.report s.problem s.loans done x

theorem compiled : s.columns = s.atGrant := by
  funext grant x
  cases grant with
  | none => rfl
  | some done =>
    simp only [columns,atGrant]
    rw [show s.cut.rest = s.problem.base.rest from rfl,classify_eq s.problem List.mem_finRange]
    simp [Menu.report,Barrier.index,problem]

def machine (x : Fin n) :=
  let start := s.layout.initial s.endpoint
  (s.layout.play start (attempts (s.varied x))).getD start

theorem represents (ok : s.accepts) (x : Fin n) :
    s.layout.Represents (erase (localAt s.problem x)) (s.machine x) := by
  obtain ⟨m,h,rep⟩ := Target.Layout.replay s.allocation (s.reaches ok x).2
  simpa only [machine,h,Option.getD_some] using rep

/-- A port that contributes neither retained view need not be read. -/
def cells :=
  if s.stored.isNone && s.known.isNone then []
  else ((Target.demand s.cut.data.length s.cut.rest).filter (· < s.cut.data.length)).map s.layout.addr

def key (bank : List Nat) := s.cells.map fun i => bank[i]?

def record (x : Fin n) := (s.columns s.stored x,s.columns s.known x)

def save :=
  let xs := List.finRange n
  (xs.map fun x => (s.key (s.machine x).bank,s.record x)).eraseDups

private theorem local_record (ok : s.accepts) (x y : Fin n)
    (same : s.key (s.machine x).bank = s.key (s.machine y).bank) :
    s.record x = s.record y := by
  rw [record,record,compiled]
  have count (x) : (s.machine x).n = s.cut.data.length :=
    (s.represents ok x).count.trans (s.reaches ok x).1
  by_cases hidden : s.stored.isNone && s.known.isNone
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hidden
    rw [Option.isNone_iff_eq_none.mp a,Option.isNone_iff_eq_none.mp b]
    rfl
  have rest (x) : (s.machine x).rest = s.cut.rest := (s.represents ok x).rest
  have eq : Update.key s.layout (s.machine x) = Update.key s.layout (s.machine y) := by
    simpa [key,cells,hidden,List.map_map,Function.comp_def,Update.key,count,rest] using same
  have col (grant) : s.atGrant grant x = s.atGrant grant y := by
    cases grant with
    | none => rfl
    | some d =>
      have h := Update.retained s.problem s.layout s.machine (s.represents ok)
        (fun x y => (count x).trans (count y).symm) s.loans s.cut d
      exact congrArg Fin.val ((least s.problem List.mem_finRange ..).mp h x y eq)
  exact Prod.ext (col _) (col _)

theorem save_iff (ok : s.accepts) (k row) :
    s.save.lookup k = some row ↔
      ∃ x, s.key (s.machine x).bank = k ∧ s.record x = row := by
  simpa [save] using Views.lookup_iff (fun x => s.key (s.machine x).bank)
    s.record (s.local_record ok) (List.finRange n) k row

theorem capture (ok : s.accepts) (x) :
    s.save.lookup (s.key (s.machine x).bank) =
      some (s.atGrant s.stored x,s.atGrant s.known x) :=
  (s.save_iff ok ..).mpr ⟨x,rfl,by rw [record,compiled]⟩

end Site

/-- The first rows are fresh. Every remaining row has an actual wire number. -/
structure Batch (n : Nat) where
  fresh : Nat
  old : List Nat
  size : fresh + old.length = n

def Batch.pending (b : Batch n) (x : Fin n) : Option Nat :=
  if x.val < b.fresh then none else b.old[x.val - b.fresh]?

theorem Batch.fresh_iff (b : Batch n) (x : Fin n) :
    b.pending x = none ↔ x.val < b.fresh := by
  have := b.size
  simp [pending]
  omega

namespace Transfer

variable (sites : List (Site n))

def rows := (List.finRange n).map fun x => sites.map fun s => s.inputs x

def accepts (fresh : Nat := n) :=
  let turns := (rows sites).take fresh
  !sites.isEmpty && sites.all Site.accepts &&
    decide ((sites.map fun s => s.cut.data) ∈ turns ∧ turns.Nodup)

theorem recorded {fresh : Nat} (ok : accepts sites fresh) : ∃ x, ∀ s ∈ sites, s.inputs x = s.cut.data := by
  have mem := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2).1
  obtain ⟨x,_,hx⟩ := List.mem_map.mp ((List.take_sublist _ _).subset mem)
  exact ⟨x,List.map_inj_left.mp hx⟩

theorem admitted {fresh : Nat} (ok : accepts sites fresh) {s} (hs : s ∈ sites) : s.accepts :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 s hs

theorem reaches {fresh : Nat} (ok : accepts sites fresh) (s) (hs : s ∈ sites) (x) :
    (s.inputs x).length = s.cut.data.length ∧
    run s.loans (start s.endpoint) (s.varied x) = some (localAt s.problem x) :=
  s.reaches (admitted sites ok hs) x

private def tabulate (v : Views (Fin n)) : Views (Fin n) :=
  let xs := List.finRange n
  let stored := (xs.map v.stored).toArray
  let known := (xs.map v.known).toArray
  let target := (xs.map v.target).toArray
  ⟨fun x => stored[x.val]?.getD [],fun x => known[x.val]?.getD [],fun x => target[x.val]?.getD []⟩

private theorem tabulated (v : Views (Fin n)) : tabulate v = v := by
  simp [tabulate]

/-- Materialize all projections before the search starts comparing turns. -/
def views : Views (Fin n) :=
  let cols := sites.map fun s =>
    let col := s.columns
    (col s.stored,col s.known,col s.target)
  tabulate ⟨fun x => cols.map (·.1 x),fun x => cols.map (·.2.1 x),fun x => cols.map (·.2.2 x)⟩

theorem projected :
    views sites = ⟨fun x => sites.map fun s => s.atGrant s.stored x,
      fun x => sites.map fun s => s.atGrant s.known x,
      fun x => sites.map fun s => s.atGrant s.target x⟩ := by
  simp [views,tabulated,Site.compiled,Function.comp_def]

/-- The receiver can answer every requested local test, including refusal.
    Each log may interleave worker moves, calls and permitted completions. -/
theorem answers_iff {R : Type} (f : Fin n → R) :
    (∀ x y, (views sites).known x = (views sites).known y → f x = f y →
      (views sites).target x = (views sites).target y) ↔
    ∀ s ∈ sites, ∀ d, s.target = some d →
      Robust s.problem (fun x => ((views sites).known x,f x)) s.loans s.cut d := by
  constructor
  · intro h s hs d hd
    rw [least s.problem List.mem_finRange]
    intro x y eq
    have hits := h x y (congrArg Prod.fst eq) (congrArg Prod.snd eq)
    rw [projected] at hits
    have same := List.map_inj_left.mp hits s hs
    simp only [Site.atGrant,hd] at same
    exact Fin.ext same
  · intro h x y known same
    suffices (sites.map fun s => s.atGrant s.target x) =
        sites.map fun s => s.atGrant s.target y by rw [projected]; exact this
    apply List.map_inj_left.mpr
    intro s hs
    cases hd : s.target with
    | none => rfl
    | some d =>
      have eq := (least s.problem List.mem_finRange ..).mp (h s hs d hd) x y
        (Prod.ext known same)
      exact congrArg Fin.val eq

theorem exact_iff {R : Type} (f : Fin n → R) :
    (views sites).Works f ↔
    (∀ x y, (views sites).stored x = (views sites).stored y → f x = f y) ∧
    ∀ s ∈ sites, ∀ d, s.target = some d →
      Robust s.problem (fun x => ((views sites).known x,f x)) s.loans s.cut d :=
  and_congr_right fun _ => answers_iff sites f

def mixed (b : Batch n) : Mixed (Fin n) := ⟨views sites,b.pending⟩

theorem mixed_iff (b : Batch n) (k : Nat) (f : Fin n → Nat) :
    (mixed sites b).Fits k f ↔
      (∀ x, f x < k) ∧ Column.Keeps b.pending f ∧
      (∀ x y, x.val < b.fresh → y.val < b.fresh →
        (views sites).stored x = (views sites).stored y → f x = f y) ∧
      ∀ s ∈ sites, ∀ d, s.target = some d →
        Robust s.problem (fun x => ((views sites).known x,f x)) s.loans s.cut d := by
  rw [Mixed.fits_iff,← answers_iff]
  simp only [mixed,Batch.fresh_iff]

def solution := (views sites).solve (List.finRange n)

/-- Each local host reads its own bank. The two vectors may be distributed
    and the original banks reused before the sender is asked for a message. -/
def capture (banks : Site n → List Nat) : Option (List Nat × List Nat) := do
  let saved ← sites.mapM fun s => s.save.lookup (s.key (banks s))
  return (saved.map Prod.fst,saved.map Prod.snd)

theorem captured {fresh : Nat} (ok : accepts sites fresh) (x : Fin n) :
    capture sites (fun s => (s.machine x).bank) =
      some ((views sites).stored x,(views sites).known x) := by
  have aux (ss : List (Site n)) (sub : ss ⊆ sites) :
      (ss.mapM fun s => s.save.lookup (s.key (s.machine x).bank)) =
        some (ss.map fun s => (s.atGrant s.stored x,s.atGrant s.known x)) := by
    induction ss with
    | nil => rfl
    | cons s tail ih =>
      have hit := s.capture (admitted sites ok (sub List.mem_cons_self)) x
      rw [List.mapM_cons,hit,ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
      rfl
  simp [capture,aux sites (List.Subset.refl _),projected,List.map_map,Function.comp_def]

def deliver (f : Fin n → Nat) (banks : Site n → List Nat) : Option (List Nat) := do
  let (stored,known) ← capture sites banks
  let msg ← ((views sites).sender (List.finRange n) f).lookup stored
  ((views sites).receiver (List.finRange n) f).lookup (known,msg)

theorem delivery (ok : accepts sites) {k f} (found : solution sites = some (k,f)) (x) :
    deliver sites f (fun s => (s.machine x).bank) = some ((views sites).target x) := by
  unfold deliver
  rw [captured sites ok]
  exact (views sites).deliver List.mem_finRange ((views sites).minimum List.mem_finRange found).1.2 x

private def grants (name : String) (keys : Option (List Key)) : List (String × Json) :=
  match keys with
  | none => []
  | some qs => [(name,toJson (qs.map fun q => Json.mkObj
    [("token",toJson q.token),("generation",toJson q.generation)]))]

def deliverMixed (b : Batch n) (f : Fin n → Nat) (x : Fin n)
    (banks : Site n → List Nat) : Option (List Nat) := do
  let (stored,known) ← capture sites banks
  let p := mixed sites b
  let msg ← p.message (List.finRange n) f x stored
  (p.views.receiver (List.finRange n) f).lookup (known,msg)

theorem deliveryMixed (b : Batch n) (ok : accepts sites b.fresh) {k f}
    (found : (mixed sites b).solve (List.finRange n) = some (k,f)) (x) :
    deliverMixed sites b f x (fun s => (s.machine x).bank) = some ((views sites).target x) := by
  unfold deliverMixed
  rw [captured sites ok]
  exact (mixed sites b).deliver List.mem_finRange
    ((mixed sites b).minimum List.mem_finRange found).1 x

def oldRows (b : Batch n) := ((rows sites).drop b.fresh).zip b.old

def certified (b : Batch n) (t : Traffic) (w : Receipts.Witness) :=
  t.valid && Receipts.accepts t.events w && decide (oldRows sites b = t.replies w)

theorem pending_iff {b : Batch n} {t w} (ok : certified sites b t w) (r : OldReply) :
    r ∈ oldRows sites b ↔ ∃ x i, Receipts.Possible t.events x ∧
      Receipts.message t.events x = some i ∧ t.messages[i]? = some r := by
  obtain ⟨both,rowsEq⟩ := Bool.and_eq_true_iff.mp ok
  rw [of_decide_eq_true rowsEq]
  exact t.replies_iff (Bool.and_eq_true_iff.mp both).2 r

theorem survives_iff {b : Batch n} {t w}
    (check : Transfer.certified sites b t w) (r : OldReply) :
    r ∈ Transfer.oldRows sites b ↔ ∃ x i, (∃ s, Receipts.Run t.events s ∧ s x) ∧
      Receipts.message t.events x = some i ∧ t.messages[i]? = some r := by
  simp only [Transfer.pending_iff sites check,Receipts.replay_iff]

section
variable {b : Batch n} {t : Traffic} {w : Receipts.Witness}
  {l : Receipts.Layout} {future : Receipts.History}

/-- Coverage is exact for admission to the original set of old rows.
    Two catalog indices may refer to the very same turn and number. -/
theorem coverage (contract : certified sites b t w) (layout : l.acceptsTraffic t = true)
    (known : future.all l.admits = true) :
    let state := future.foldl l.step (l.run t.events)
    state.covered t.messages (t.replies w) = true ↔
      (∃ s, Receipts.Run (t.events ++ future) s) ∧
      ∀ x i r, Receipts.Possible (t.events ++ future) x →
        Receipts.message (t.events ++ future) x = some i → t.messages[i]? = some r →
        r ∈ oldRows sites b := by
  let state := future.foldl l.step (l.run t.events)
  have h := Receipts.Layout.admissible layout
  have exactState := Receipts.Layout.continues h.1.1 h.2 known
  have rowsEq := of_decide_eq_true (Bool.and_eq_true_iff.mp contract).2
  simp only [Receipts.Table.covered,Bool.and_eq_true,List.all_eq_true,rowsEq]
  constructor
  · rintro ⟨ok,all⟩
    refine ⟨exactState.1.mp ok,fun x i r possible sent row => ?_⟩
    have hit := (exactState.2 ok i).mpr ⟨x,possible,sent⟩
    have memb := all i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp row).choose)
    simpa [hit,row] using memb
  · rintro ⟨run,all⟩
    have ok := exactState.1.mpr run
    refine ⟨ok,fun i hi => ?_⟩
    by_cases hit : (state.read 0).bits i = true
    · obtain ⟨x,possible,sent⟩ := (exactState.2 ok i).mp hit
      have row := List.getElem?_eq_getElem (List.mem_range.mp hi)
      have mem := all x i _ possible sent row
      simp [row,mem]
    · simp [state] at hit
      simp [hit]

theorem saved_row {turn c} (old : (turn,c) ∈ oldRows sites b) :
    ∃ x, sites.map (fun s => s.inputs x) = turn ∧ b.pending x = some c := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp old
  simp only [oldRows,rows,List.length_zip,List.length_drop,List.length_map,List.length_finRange] at hi
  let x : Fin n := ⟨b.fresh + i,by omega⟩
  simp only [oldRows,rows,List.getElem_zip,List.getElem_drop,List.getElem_map,
    List.getElem_finRange,Prod.mk.injEq] at eq
  refine ⟨x,eq.1,?_⟩
  have lo : i < b.old.length := by omega
  simp [Batch.pending,x,List.getElem?_eq_getElem lo,eq.2]

/-- A successful coverage check lets the original receiver answer each
    live occurrence without seeing the retirement assignments. -/
theorem reuse (contract : certified sites b t w) (layout : l.acceptsTraffic t = true)
    (known : future.all l.admits = true)
    (covered : (future.foldl l.step (l.run t.events)).covered t.messages (t.replies w) = true)
    {k f} (fit : (mixed sites b).Fits k f) {s pos i turn c}
    (run : Receipts.Run (t.events ++ future) s) (live : s pos)
    (sent : Receipts.message (t.events ++ future) pos = some i)
    (row : t.messages[i]? = some (turn,c)) :
    ∃ x, sites.map (fun site => site.inputs x) = turn ∧ b.pending x = some c ∧
      ((views sites).receiver (List.finRange n) f).lookup ((views sites).known x,c) =
        some ((views sites).target x) := by
  have possible := (Receipts.replay_iff _ pos).mpr ⟨s,run,live⟩
  have old := ((coverage sites contract layout known).mp covered).2 pos i _ possible sent row
  obtain ⟨x,eq,hit⟩ := saved_row sites old
  exact ⟨x,eq,hit,(mixed sites b).pending_lookup List.mem_finRange fit x c hit⟩

/-- The same receiver remains valid after an accepted change of reports.
    Coverage is checked on the converted state after the later events. -/
theorem reuseExtension (contract : certified sites b t w) (layout : l.acceptsTraffic t = true)
    {u : Receipts.Extension} (check : u.checked l = true)
    {past later : Receipts.History} (before : past.all l.admits = true)
    (after : later.all u.layout.admits = true) {v}
    (found : u.restore l (l.run (t.events ++ past)) = some v)
    (covered : (later.foldl u.layout.step v).covered t.messages (t.replies w) = true)
    {k f} (fit : (mixed sites b).Fits k f) {s pos i turn c}
    (run : Receipts.Run (t.events ++ past ++ later) s) (live : s pos)
    (sent : Receipts.message (t.events ++ past ++ later) pos = some i)
    (row : t.messages[i]? = some (turn,c)) :
    ∃ x, sites.map (fun site => site.inputs x) = turn ∧ b.pending x = some c ∧
      ((views sites).receiver (List.finRange n) f).lookup ((views sites).known x,c) =
        some ((views sites).target x) := by
  have prev := Receipts.Layout.admissible layout
  have valid : (t.events ++ past).all l.admits = true := by simp [prev.2,before]
  have next : u.layout.acceptsTraffic t = true := by
    have pastOK := Receipts.Extension.includes check prev.2
    simp only [Receipts.Extension.checked,Bool.and_eq_true,decide_eq_true_eq] at check
    simp [Receipts.Layout.acceptsTraffic,check.1.1.1,check.1.1.2,prev.1.2,pastOK]
  rw [Receipts.Extension.continues check prev.1.1 valid found] at covered
  have known : (past ++ later).all u.layout.admits = true := by
    simp [Receipts.Extension.includes check before,after]
  rw [List.append_assoc] at run sent covered
  exact reuse sites contract next known
    (by simpa only [Receipts.Layout.run,List.foldl_append] using covered) fit run live sent row

end

private def reply (r : OldReply) :=
  Json.mkObj [("turn",toJson r.1),("symbol",toJson r.2)]

private def trafficJSON (t : Traffic) (layout : Option Receipts.Layout)
    (change : Option Receipts.Extension) :=
  let events := t.events.map fun e => match e with
    | .send i => Json.mkObj [("send",toJson i)]
    | .retire ms => Json.mkObj [("retire",toJson ms)]
  let obj := Json.mkObj [("messages",toJson (t.messages.map reply)),("events",toJson events)]
  match layout with
  | none => obj
  | some l =>
    let base := obj.setObjVal! "reports" (toJson (l.rules.map Receipts.Rule.mask))
    match change with
    | none => base
    | some u =>
      let extra := (u.layout.rules.drop l.rules.length).map Receipts.Rule.mask
      base.setObjVal! "additional_reports" (toJson extra)

private def manifest (batch : Option (Batch n)) (traffic : Option Traffic) (layout : Option Receipts.Layout)
    (change : Option Receipts.Extension) :=
  let ports := sites.map fun s => Json.mkObj
    ([("source",toJson s.source),("events",toJson s.history)] ++
      grants "stored" s.stored ++ grants "known" s.known ++ grants "target" s.target)
  let data := rows sites
  let fields := match batch with
    | none => [("turns",toJson data)]
    | some b =>
      let old := match traffic with
        | some t => ("traffic",trafficJSON t layout change)
        | none => ("pending",toJson ((oldRows sites b).map reply))
      [("turns",toJson (data.take b.fresh)),old]
  Json.mkObj ([("format",toJson "koto/handoff/1"),("ports",toJson ports)] ++ fields)

def render (batch : Option (Batch n) := none) : Except String Json := do
  let v := views sites
  let xs := List.finRange n
  let population := toJson (xs.map fun x => Json.mkObj [("stored",toJson (v.stored x)),
    ("known",toJson (v.known x)),("target",toJson (v.target x))])
  let reject (u : Views (Fin n)) : Except String Json := do
    let some (x,y) := u.collision xs | throw "missing collision"
    return Json.mkObj [("feasible",toJson false),("views",population),
      ("collision",toJson [x.val,y.val])]
  let (k,f,lower,least,table) ← match batch with
    | none => do
      let some (k,f) := v.solve xs | return ← reject v
      pure (k,f,v.lower xs,v.least xs f,v.sender xs f)
    | some b => do
      let p : Mixed (Fin n) := ⟨v,b.pending⟩
      let some (k,f) := p.solve xs | return ← reject p.joint
      pure (k,f,p.lower xs,p.least xs f,p.sender xs f)
  let send := table.map fun (s,m) =>
    Json.mkObj [("stored",toJson s),("symbol",toJson m)]
  let receive := (v.receiver xs f).map fun ((a,m),t) =>
    Json.mkObj [("known",toJson a),("symbol",toJson m),("target",toJson t)]
  let ports := sites.map fun s => Json.mkObj [
    ("cells",toJson s.cells),("save",toJson (s.save.map fun (bank,stored,known) =>
      Json.mkObj [("values",toJson bank),("stored",toJson stored),("known",toJson known)]))]
  return Json.mkObj [("feasible",toJson true),("views",population),("ports",toJson ports),
    ("lower_bound",toJson lower),("symbols",toJson k),
    ("least",toJson least),("send",toJson send),("receive",toJson receive)]

private def replay (batch : Option (Batch n)) (evidence : Option (Traffic × Receipts.Witness))
    (layout : Option Receipts.Layout) (change : Option Receipts.Extension)
    (bytes : ByteArray) (args : List String) : IO Unit := do
  let [path,out] := args | throw (IO.userError "expected a handoff manifest and output")
  let actual ← IO.FS.readBinFile path
  unless actual == bytes do throw (IO.userError "handoff manifest bytes differ")
  let some text := String.fromUTF8? actual | throw (IO.userError "invalid handoff manifest")
  unless (← IO.ofExcept (ReplayJSON.parseRecords text)) == manifest sites batch (evidence.map Prod.fst) layout change do
    throw (IO.userError "handoff manifest differs")
  let input := ReplayJSON.inputPath path
  for s in sites do
    replayLocal s.inputBytes s.historyBytes s.endpoint s.slots s.loans s.events s.credit
      [(input s.source).toString,(input s.history).toString]
  let plan ← IO.ofExcept (render sites batch)
  let result := match evidence with
    | none => plan
    | some (t,w) => plan.setObjVal! "pending_indices" (toJson (t.indices w))
  let output ← match layout, evidence with
    | some l, some (t,w) => do
      let state := l.run t.events
      unless state.ok && l.pendingIndices state == t.indices w do
        throw (IO.userError "monitor and retirement evidence disagree")
      let base := l.renderGo state t.messages (t.replies w)
      let (result,code) := match change with
        | none => (result,base)
        | some u => (result.setObjVal! "extension_total" (toJson (u.total? l)),
            base ++ l.renderExtension u t.events)
      pure (result.setObjVal! "monitor_go" (toJson code))
    | _, _ => pure result
  Koto.Artifact.writeText out output.compress

def write (bytes : ByteArray) (_ : accepts sites) := replay sites none none none none bytes

def writePending (b : Batch n) (bytes : ByteArray) (_ : accepts sites b.fresh) :=
  replay sites (some b) none none none bytes

def writeTraffic (b : Batch n) (t : Traffic) (w : Receipts.Witness) (bytes : ByteArray)
    (_ : accepts sites b.fresh) (_ : certified sites b t w) :=
  replay sites (some b) (some (t,w)) none none bytes

def writeMonitor (b : Batch n) (t : Traffic) (w : Receipts.Witness) (l : Receipts.Layout)
    (bytes : ByteArray) (_ : accepts sites b.fresh) (_ : certified sites b t w)
    (_ : l.acceptsTraffic t = true) :=
  replay sites (some b) (some (t,w)) (some l) none bytes

def writeExtension (b : Batch n) (t : Traffic) (w : Receipts.Witness) (l : Receipts.Layout)
    (u : Receipts.Extension) (bytes : ByteArray) (_ : accepts sites b.fresh)
    (_ : certified sites b t w) (_ : l.acceptsTraffic t = true) (_ : u.checked l = true) :=
  replay sites (some b) (some (t,w)) (some l) (some u) bytes

end Transfer
end Koto.Port.Cut.Handoff
