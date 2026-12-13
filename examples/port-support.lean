import Proof.Audit

/-! Reuse one feasible FIFO schedule across a family of endpoints.
Only the peers, directions, local actions and initial queue lengths
are fixed. Payloads and endpoint states may vary together. -/
namespace Koto.Link.Buffered.Support

open Sequence (Value)
open QueueWord

/-- A placeholder used only for comparing port shapes. -/
def erase : Port → Port
  | .localAction => .localAction
  | .send b _ => .send b (.bool false)
  | .recv a _ => .recv a (.bool false)

def blank : Turn → Turn
  | .localAction i => .localAction i
  | .send a b _ => .send a b (.bool false)
  | .recv a b _ => .recv a b (.bool false)

private def emit (i : Nat) : Port → Turn
  | .localAction => .localAction i
  | .send b v => .send i b v
  | .recv a v => .recv a i v

private theorem project (i : Nat) (e : Turn) (w : List Turn) :
    localWord i (e :: w) =
      if i = e.actor then e.port :: localWord i w else localWord i w := by
  by_cases h : i = e.actor <;> simp [localWord, Turn.view, h]

abbrev Words := Nat → List Port

def Matches (w : List Turn) (L : Words) :=
  ∀ i, (L i).map erase = (localWord i w).map erase

/-- Take the next port from the actor selected by each scheduled turn.
The default is unreachable for matching words. -/
def fill : List Turn → Words → List Turn
  | [], _ => []
  | e :: w, L =>
    emit e.actor ((L e.actor).headD e.port) ::
      fill w (fun i => if i = e.actor then (L i).tail else L i)

theorem fill_spec {w L} (h : Matches w L) :
    (fill w L).map blank = w.map blank ∧ ∀ i, localWord i (fill w L) = L i := by
  induction w generalizing L with
  | nil =>
    refine ⟨rfl,fun i => ?_⟩
    simpa [localWord,fill,eq_comm] using h i
  | cons e w ih =>
    let rest := fun i => if i = e.actor then (L i).tail else L i
    have head := h e.actor
    rw [project, ite_eq_left rfl] at head
    cases front : L e.actor with
    | nil => simp [front] at head
    | cons p ps =>
      simp only [front,List.map_cons,List.cons.injEq] at head
      have next : Matches w rest := by
        intro i
        by_cases same : i = e.actor
        · subst i; simpa [rest,front] using head.2
        · simpa [project,same,rest] using h i
      obtain ⟨shape,ports⟩ := ih next
      have eq : blank (emit e.actor p) = blank e := by
        have atPort (i : Nat) (x : Port) : blank (emit i x) = emit i (erase x) := by
          cases x <;> rfl
        rw [atPort,head.1]
        cases e <;> rfl
      have actor : (emit e.actor p).actor = e.actor := by cases p <;> rfl
      have port : (emit e.actor p).port = p := by cases p <;> rfl
      rw [fill,front,List.headD_cons]
      refine ⟨by rw [List.map_cons,eq,shape]; rfl,fun i => ?_⟩
      rw [project,actor,port,ports]
      by_cases same : i = e.actor
      · subst i; simp [front,rest]
      · simp [same,rest]

private def put : Operation → Bool
  | .put _ => true
  | .take _ => false

/-- The order of puts and takes certifies space and availability.
The balance equation certifies every head value, including old data. -/
private theorem replay_of_balance {cap q t w} (ok : replay cap q w = some t)
    {v q' t'} (same : v.map put = w.map put) (len : q'.length = q.length)
    (fifo : q' ++ writes v = reads v ++ t') : replay cap q' v = some t' := by
  induction w generalizing q q' v with
  | nil =>
    simp only [List.map_nil,List.map_eq_nil_iff] at same
    subst v
    simpa [writes,reads,replay] using fifo
  | cons e w ih =>
    obtain ⟨mid,st,tail⟩ := Option.bind_eq_some_iff.mp ok
    cases v with
    | nil => simp at same
    | cons f v =>
      cases e <;> cases f <;> simp [put] at same
      · simp [serve] at st
        have space : q'.length < cap := by rw [len]; exact st.1
        rw [replay,show serve cap q' (some (.put _)) = _ from ite_eq_left space]
        apply ih tail same (by rw [← st.2]; simp [len])
        simpa [writes,reads] using fifo
      · cases q with
        | nil => simp [serve] at st
        | cons x xs =>
          cases q' with
          | nil => simp at len
          | cons y ys =>
            simp [serve] at st
            simp [writes,reads] at fifo
            rw [replay,show serve cap (y :: ys) (some (.take _)) = _ from ite_eq_left fifo.1]
            exact ih tail same (by rw [← st.2]; simpa using len) fifo.2

private theorem shape_at (r : Route) (w : List Turn) :
    (operations r (w.map blank)).map put = (operations r w).map put := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    cases e with
    | localAction => exact ih
    | send a b v | recv a b v =>
      by_cases h : (a,b) = r <;>
        simp_all [operations,blank,Turn.operation,Turn.request,put]

private theorem legal (n : Nat) (w : List Turn) :
    (w.map blank).all (Turn.legal n) = w.all (Turn.legal n) := by
  induction w with
  | nil => rfl
  | cons e w ih => cases e <;> simp [blank,Turn.legal,ih]

/-- A witness of feasibility may even use dummy data. It checks no endpoints. -/
structure Schedule {n : Nat} (cap : Capacity) (initial : Room n)
    (w : List Turn) (L : Words) : Prop where
  legalNames : w.all (Turn.legal n) = true
  space : ∃ q t : Queues, (∀ r, (initial.queues r).length = (q r).length) ∧ drain cap q w = some t
  matchesPorts : Matches w L

def Compatible (s t : Room n) (L : Words) :=
  (∀ i : Fin n, replayPorts (s.roles i) (L i) = some (t.roles i)) ∧
  ∀ a b, s.queues (a,b) ++ outgoing b (L a) = incoming a (L b) ++ t.queues (a,b)

def Realizes (cap : Capacity) (s t : Room n) (L : Words) :=
  ∃ w, Run cap s w t ∧ ∀ i, localWord i w = L i

theorem compatible {s t : Room n} {cap L} (run : Realizes cap s t L) :
    Compatible s t L := by
  obtain ⟨w,path,ports⟩ := run
  obtain ⟨_,wire,roles⟩ := (run_iff ..).mp path
  refine ⟨fun i => by rw [← ports]; exact roles i,fun a b => ?_⟩
  simpa only [sent_local, received_local, ports] using Buffered.balance wire (a,b)

/-- Reconstruct the exact endpoint and queue states in the given order. -/
theorem reconstruct {s t : Room n} {cap w L} (plan : Schedule cap s w L)
    (localChecks : Compatible s t L) : Run cap s (fill w L) t := by
  obtain ⟨shape,ports⟩ := fill_spec plan.matchesPorts
  refine (run_iff ..).mpr ⟨?_,drain_iff.mpr ?_,fun i => ?_⟩
  · rw [← legal,shape,legal]; exact plan.legalNames
  · obtain ⟨q,u,len,wire⟩ := plan.space
    rintro ⟨a,b⟩
    apply replay_of_balance (drain_iff.mp wire (a,b)) _ (len _)
    · rw [writes_operations,reads_operations,sent_local,received_local,ports,ports]
      exact localChecks.2 a b
    · rw [← shape_at,shape,shape_at]
  · rw [ports]; exact localChecks.1 i

theorem realizes_iff {s t : Room n} {cap w L} (plan : Schedule cap s w L) :
    Realizes cap s t L ↔ Compatible s t L :=
  ⟨compatible,fun ok => ⟨_,reconstruct plan ok,(fill_spec plan.matchesPorts).2⟩⟩

/-- Apply the same payload transformation at both ends of each route. -/
def relabel (f : Route → Value → Value) (i : Nat) : Port → Port
  | .localAction => .localAction
  | .send b v => .send b (f (i,b) v)
  | .recv a v => .recv a (f (a,i) v)

def labeled (w : List Turn) (f : Route → Value → Value) : Words :=
  fun i => (localWord i w).map (relabel f i)

/-- Empty queues at both ends of the schedule let a compiler change
the data on each route using only independent endpoint checks. -/
theorem labeled_run {s t : Network n} {cap w} (f : Route → Value → Value)
    (names : w.all (Turn.legal n) = true) (clear : drain cap empty w = some empty)
    (checks : ∀ i, replayPorts (s i) (labeled w f i) = some (t i)) :
    Realizes cap ⟨s,empty⟩ ⟨t,empty⟩ (labeled w f) := by
  have shape : Matches w (labeled w f) := by
    intro i
    unfold labeled
    rw [List.map_map]
    congr 1
    funext p
    cases p <;> rfl
  apply (realizes_iff ⟨names,⟨empty,empty,fun _ => rfl,clear⟩,shape⟩).mpr
  refine ⟨checks,fun a b => ?_⟩
  have eq := Buffered.balance clear (a,b)
  simp only [sent_local,received_local,empty,List.nil_append,List.append_nil] at eq
  have write (ps) : outgoing b (ps.map (relabel f a)) = (outgoing b ps).map (f (a,b)) := by
    unfold outgoing
    rw [List.filterMap_map,List.map_filterMap]
    congr 1
    funext p
    cases p with
    | send j v => by_cases h : j = b <;> simp [relabel,h]
    | _ => rfl
  have read (ps) : incoming a (ps.map (relabel f b)) = (incoming a ps).map (f (a,b)) := by
    unfold incoming
    rw [List.filterMap_map,List.map_filterMap]
    congr 1
    funext p
    cases p with
    | recv j v => by_cases h : j = a <;> simp [relabel,h]
    | _ => rfl
  simp only [empty,List.nil_append,List.append_nil,labeled,write,read,eq]

private theorem initial_run {cap} {s t : Room n} {x y} (path : Run cap s (x ++ y) t) :
    ∃ u, Run cap s x u := by
  induction x generalizing s with
  | nil => exact ⟨_,.nil⟩
  | cons _ _ ih =>
    cases path with
    | cons st rest =>
      obtain ⟨u,first⟩ := ih rest
      exact ⟨u,.cons st first⟩

/-- A single site's passive observation has exactly the prefixes of
one completed local word. This also constructs a schedule for each. -/
theorem observed_iff {s t : Room n} {cap L} (ref : Realizes cap s t L)
    (stop : Stopped cap t) (i : Fin n) (see : Port → Option α) (p : List α) :
    (∃ w u, Run cap s w u ∧ (localWord i w).filterMap see = p) ↔
      p <+: (L i).filterMap see := by
  obtain ⟨h,run,words⟩ := ref
  rw [← words]
  constructor
  · rintro ⟨w,u,first,rfl⟩
    exact (((prefix_iff run stop w).mp ⟨u,first⟩).2.2 i).filterMap see
  · rintro ⟨suffix,e⟩
    obtain ⟨x,y,ports,seen,_⟩ := List.filterMap_eq_append_iff.mp e.symm
    obtain ⟨w,z,rfl,first,_⟩ := List.filterMap_eq_append_iff.mp ports
    obtain ⟨u,path⟩ := initial_run run
    exact ⟨w,u,path,by rw [localWord,first,seen]⟩

#koto_audit labeled_run
#koto_audit observed_iff

/-- Swap the capacity vector and actor order of one execution into
another, even when their initial programs and queued values differ. -/
theorem transfer {s t u v : Room n} {cap other w z}
    (first : Run cap s w t) (second : Run other u z v)
    (depth : ∀ r, (u.queues r).length = (s.queues r).length)
    (shape : Matches w (fun i => localWord i z)) :
    ∃ y, Run cap u y v ∧ y.map blank = w.map blank ∧
      ∀ i, localWord i y = localWord i z := by
  obtain ⟨names,wire,_⟩ := (run_iff ..).mp first
  have plan : Schedule cap u w (fun i => localWord i z) :=
    ⟨names,⟨_,_,depth,wire⟩,shape⟩
  exact ⟨_,reconstruct plan (compatible ⟨z,second,fun _ => rfl⟩),fill_spec shape⟩

/- At a hold there need be no stopped execution on hand. Pull an
enabled turn to the front as long as its actor occurs in the run. -/
private theorem pull {cap} {s t u : Room n} {w e}
    (path : Run cap s w t) (step : Step cap s e u)
    (active : localWord e.actor w ≠ []) :
    ∃ z, Run cap u z t ∧ ∀ i, localWord i (e :: z) = localWord i w := by
  induction path generalizing e u with
  | nil => exact (active rfl).elim
  | @cons s f x w t first _ ih =>
    by_cases same : f = e
    · subst f
      cases first.unique step
      exact ⟨_,by assumption,fun _ => rfl⟩
    · have apart : e.actor ≠ f.actor := by
        intro h
        have sep := (commutes cap n).separate first step same e.actor
        simp [Turn.view,h] at sep
      obtain ⟨y,next,across⟩ := (commutes cap n).diamond first step same
      obtain ⟨rest,run,ports⟩ := ih next (by simpa [project,apart] using active)
      refine ⟨f :: rest,.cons across run,fun i => ?_⟩
      rw [← show localWord i (f :: e :: rest) = localWord i (f :: w) by
        rw [project, ports i, ← project]]
      by_cases h : i = e.actor
      · subst i; simp [project,apart]
      · simp [project,h]

/-- Local counts fix the entire held room and every observed port.
The claim compares runs from the same initial programs and queues. -/
theorem at_hold {cap} {s t u : Room n} {w z} (path : Run cap s w t)
    (other : Run cap s z u)
    (counts : ∀ i, (localWord i w).length = (localWord i z).length) :
    t = u ∧ ∀ i, localWord i w = localWord i z := by
  induction path generalizing z with
  | nil =>
    cases other with
    | nil => exact ⟨rfl,fun _ => rfl⟩
    | @cons _ e _ _ _ _ _ =>
      have h := counts e.actor
      rw [project] at h
      simp [localWord] at h
  | @cons s e x w t first _ ih =>
    have active : localWord e.actor z ≠ [] := by
      intro none
      have h := counts e.actor
      simp [none,project] at h
    obtain ⟨rest,run,ports⟩ := pull other first active
    have lengths (i : Nat) : (localWord i w).length = (localWord i rest).length := by
      have h := counts i
      rw [← ports i, project, project] at h
      split at h <;> simpa using h
    obtain ⟨eq,views⟩ := ih run lengths
    exact ⟨eq,fun i => by rw [← ports i, project, project, views i]⟩

/-- A family may impose arbitrary joint conditions on the inputs.
The possible observations at the hold are exactly its local solutions. -/
theorem support_iff {I Y : Type} {cap w} (allowed : I → Prop) (s t : I → Room n)
    (L : I → Words) (observe : Room n → Y)
    (plan : ∀ x, allowed x → Schedule cap (s x) w (L x))
    (ok : ∀ x, allowed x → Compatible (s x) (t x) (L x)) (y : Y) :
    (∃ x z u, allowed x ∧ Run cap (s x) z u ∧
      (∀ i, (localWord i z).length = (localWord i w).length) ∧ observe u = y) ↔
      ∃ x, allowed x ∧ observe (t x) = y := by
  have one (x) (hx : allowed x) :
      ∃ z, Run cap (s x) z (t x) ∧ ∀ i, (localWord i z).length = (localWord i w).length := by
    obtain ⟨z,path,ports⟩ := (realizes_iff (plan x hx)).mpr (ok x hx)
    refine ⟨z,path,fun i => ?_⟩
    rw [ports i]
    simpa using congrArg List.length ((plan x hx).matchesPorts i)
  constructor
  · rintro ⟨x,z,u,hx,path,counts,rfl⟩
    obtain ⟨_,run,len⟩ := one x hx
    obtain ⟨rfl,_⟩ := at_hold run path (fun i => (len i).trans (counts i).symm)
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,path,counts⟩ := one x hx
    exact ⟨x,z,_,hx,path,counts,rfl⟩

/-- Equal counts cannot certify FIFO order. Conversely, a balanced
word can try to take from an empty queue or to put into a full one. -/
theorem obstructions :
    let a := Value.bool true
    let b := Value.bool false
    let outOfOrder : List Operation := [.put a,.put b,.take b,.take a]
    let tooEarly : List Operation := [.take a,.put a]
    let tooLate : List Operation := [.put a,.take b]
    replay 2 [] outOfOrder = none ∧
    replay 2 [] [.put a,.put b,.take a,.take b] = some [] ∧
    writes tooEarly = reads tooEarly ∧ replay 1 [] tooEarly = none ∧
    [b] ++ writes tooLate = reads tooLate ++ [a] ∧ replay 1 [b] tooLate = none := by
  decide


/- A stronger assumption lets a host reuse the same live resizing
decisions, even with partial progress reports. A terminal deadlock
could hide a sender from the recorded shape. -/
namespace Resizing
open Resize.Reports

private theorem projection (i : Nat) (w : List Turn) :
    (localWord i w).map erase = localWord i (w.map blank) := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    have a : (blank e).actor = e.actor := by cases e <;> rfl
    have b : (blank e).port = erase e.port := by cases e <;> rfl
    rw [List.map_cons,project,project,a,b]
    split <;> simp [ih]

private theorem counts (w : List Operation) :
    (writes w).length = (w.map put).count true ∧
    (reads w).length = (w.map put).count false := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons e w ih => cases e <;> simp_all [put, writes, reads]

private theorem levels {cap} {s t u v : Room n} {w z}
    (a : Run cap s w u) (b : Run cap t z v)
    (depth : ∀ r, (s.queues r).length = (t.queues r).length)
    (shape : w.map blank = z.map blank) (r : Route) :
    (u.queues r).length = (v.queues r).length := by
  have len {s u : Room n} {w} (path : Run cap s w u) :=
    congrArg List.length (QueueWord.balance (drain_iff.mp ((run_iff ..).mp path).2.1 r))
  have eq : (operations r w).map put = (operations r z).map put := by
    rw [← shape_at,shape,shape_at]
  have l := len a
  have m := len b
  simp only [List.length_append,(counts _).1,(counts _).2,depth,eq] at l m
  omega

/-- Each room has a completed execution. Their local interfaces and
initial FIFO lengths agree. No equality of results is required. -/
structure Related (old : Capacity) (s t : Room n) : Prop where
  depth : ∀ r, (s.queues r).length = (t.queues r).length
  finishes : ∃ w z u v, Run old s w u ∧ Run old t z v ∧
    (∀ i, (u.roles i).returned = true) ∧ (∀ i, (v.roles i).returned = true) ∧
    ∀ i, (localWord i w).map erase = (localWord i z).map erase

variable {old next : Capacity} {s t : Room n}

namespace Related

theorem of_order {w z u v} (a : Run old s w u) (b : Run old t z v)
    (ha : ∀ i, (u.roles i).returned = true) (hb : ∀ i, (v.roles i).returned = true)
    (depth : ∀ r, (s.queues r).length = (t.queues r).length)
    (eq : w.map blank = z.map blank) : Related old s t :=
  ⟨depth,_,_,_,_,a,b,ha,hb,fun i => by rw [projection,projection,eq]⟩

theorem symm (h : Related old s t) : Related old t s := by
  obtain ⟨_,_,_,_,a,b,ha,hb,eq⟩ := h.finishes
  exact ⟨fun r => (h.depth r).symm,_,_,_,_,b,a,hb,ha,fun i => (eq i).symm⟩

private theorem larger (h : Related old s t) (inc : ∀ r, old r ≤ next r) :
    Related next s t := by
  obtain ⟨_,_,_,_,a,b,ha,hb,eq⟩ := h.finishes
  exact ⟨h.depth,_,_,_,_,run_enlarge a inc,run_enlarge b inc,ha,hb,eq⟩

theorem step (h : Related old s t) {e u} (st : Step old s e u) :
    ∃ f v, Step old t f v ∧ blank e = blank f ∧ Related old u v := by
  obtain ⟨w,z,x,y,a,b,ha,hb,eq⟩ := h.finishes
  have first : Run old s [e] u := .cons st .nil
  obtain ⟨tail,finish,_,localEq⟩ :=
    Concurrent.complete_prefix (commutes old n) first a (stopped_of_returns ha)
  have shape : Matches (e :: tail) (fun i => localWord i z) :=
    fun i => (eq i).symm.trans (congrArg (List.map erase) (localEq i).symm)
  obtain ⟨turns,run,same,_⟩ := transfer (first.append finish) b h.symm.depth shape
  cases turns with
  | nil => simp at same
  | cons f rest =>
    simp only [List.singleton_append,List.map_cons,List.cons.injEq] at same
    cases run with
    | @cons _ _ v _ _ step path =>
      have other : Run old t [f] v := .cons step .nil
      refine ⟨_,_,step,same.1.symm,levels first other h.depth (by simp [same.1]),
        _,_,_,_,finish,path,ha,hb,fun i => ?_⟩
      rw [projection,projection,same.2]

theorem follow (h : Related old s t) {w u} (a : Run old s w u) :
    ∃ z v, Run old t z v ∧ w.map blank = z.map blank ∧ Related old u v := by
  induction a generalizing t with
  | nil => exact ⟨[],_,.nil,rfl,h⟩
  | cons st _ ih =>
    obtain ⟨f,_,other,same,rel⟩ := h.step st
    obtain ⟨z,_,path,eq,last⟩ := ih rel
    exact ⟨f :: z,_,.cons other path,by simp [same,eq],last⟩

private theorem pressure (h : Related old s t) {r} (wait : UnderPressure old s r) :
    UnderPressure old t r := by
  obtain ⟨u,x,_,⟨_,path⟩,full,step⟩ := wait
  obtain ⟨_,v,run,_,rel⟩ := h.follow path
  let big := fun j => max (old j) (old r + 1)
  have pair : Related big u v := rel.larger (fun _ => Nat.le_max_left ..)
  have extra : Step big u (.send r.1 r.2 x) _ := step.change
    (by simp [Permit,big,full])
  obtain ⟨f,y,send,eq,_⟩ := pair.step extra
  have depth := (rel.depth r).symm.trans full
  cases f with
  | localAction | recv => contradiction
  | send a b z =>
    simp only [blank,Turn.send.injEq] at eq
    obtain ⟨rfl,rfl,_⟩ := eq
    exact ⟨v,z,y,⟨_,run⟩,depth,send.change (by simp [Permit,depth])⟩

private theorem fit (h : Related old s t) (fits : Fits old s.queues) :
    Fits old t.queues := fun r => (h.depth r) ▸ fits r

private theorem safe (h : Related old s t) (fits : Fits old s.queues)
    (ok : Fits next s.queues ∧ SameBehavior old next s s) :
    Fits next t.queues ∧ SameBehavior old next t t := by
  have bound := (capacity_iff s fits).mp ok
  apply (capacity_iff t (h.fit fits)).mpr
  intro r
  refine ⟨?_,fun p => (bound r).2 (h.symm.pressure p)⟩
  rintro u ⟨_,path⟩
  obtain ⟨_,v,run,_,rel⟩ := h.symm.follow path
  rw [rel.depth]
  exact (bound r).1 v ⟨_,run⟩

private theorem reports {w z : List Turn} (eq : w.map blank = z.map blank)
    (base : Fin n → Nat) : positions base w = positions base z := by
  funext i
  have e : (localWord i w).map erase = (localWord i z).map erase := by
    rw [projection,projection,eq]
  simp only [positions,show (localWord i w).length = (localWord i z).length by
    simpa using congrArg List.length e]

private theorem permit (h : Related old s t) (fits : Fits old s.queues)
    {base lower : Fin n → Nat} (ok : Authorized old next s base lower) :
    Authorized old next t base lower := by
  intro z u path seen
  obtain ⟨w,v,run,eq,rel⟩ := h.symm.follow path
  rw [reports eq base] at seen
  exact rel.symm.safe (run_fits run fits) (ok w v run seen)

/-- Equal interfaces give the same set of safe proposals for every
progress report, including incomplete or stale lower bounds. -/
theorem authorized_iff (h : Related old s t) (fits : Fits old s.queues)
    (base lower : Fin n → Nat) :
    Authorized old next s base lower ↔ Authorized old next t base lower :=
  ⟨h.permit fits,h.symm.permit (h.fit fits)⟩

private theorem install (h : Related old s t) (fits : Fits old s.queues)
    {w z : List Turn} (eq : w.map blank = z.map blank) {current base}
    (change : Installation old current next s base w) :
    Installation old current next t base z := by
  intro r diff
  obtain ⟨lower,proposal,seen,ok,same⟩ := change r diff
  rw [reports eq base] at seen
  exact ⟨lower,proposal,seen,h.permit fits ok,same⟩

/-- Each changed route can use the same lower report and proposal.
The observed schedule can omit all payloads. -/
theorem installation_iff (h : Related old s t) (fits : Fits old s.queues)
    {w z : List Turn} (eq : w.map blank = z.map blank) (current : Capacity)
    (base : Fin n → Nat) :
    Installation old current next s base w ↔ Installation old current next t base z :=
  ⟨h.install fits eq,h.symm.install (h.fit fits) eq.symm⟩

/-- Match every played turn and reuse each installation with its
original lower bounds and proposals. Each room keeps its own data. -/
theorem live (h : Related old s t) (fits : Fits old s.queues)
    {base w current u} (path : LiveRun old s base w current u) :
    ∃ z v, LiveRun old t base z current v ∧ w.map blank = z.map blank ∧ Related old u v := by
  induction path with
  | start => exact ⟨[],_,.start,rfl,h⟩
  | play run st ih =>
    obtain ⟨z,_,other,eq,pair⟩ := ih
    obtain ⟨f,_,step,same,last⟩ := pair.step ((run.enabled fits).mp st)
    exact ⟨z ++ [f],_,.play other ((other.enabled (h.fit fits)).mpr step),
      by simp [eq,same],last⟩
  | resize _ change ih =>
    obtain ⟨z,_,other,eq,pair⟩ := ih
    exact ⟨z,_,.resize other (h.install fits eq change),eq,pair⟩

#koto_audit authorized_iff
#koto_audit installation_iff
#koto_audit live

end Related

open QueuedReplacement.Contexts in
private def initial (twice : Bool) : Room 3 :=
  ⟨fun i =>
    if i = 0 then tester [.send 1 (.bool true),
      if twice then .send 1 (.bool true) else .recv 2 (.bool true)]
    else tester [.recv (if i = 1 then 2 else 1) (.bool true)],Buffered.empty⟩

/-- At width one the two rooms have identical stopped traces and
queues. Raising the width releases a second send in just one room. -/
theorem stopped_insufficient :
    let a : Capacity := fun _ => 1
    let b : Capacity := fun _ => 2
    let history := [Turn.send 0 1 (.bool true)]
    let cut := fun twice => after a (initial twice) history
    let base : Fin 3 → Nat := fun _ => 0
    (∀ t, Run a (initial t) history (cut t) ∧ Stopped a (cut t)) ∧
    (cut false).queues = (cut true).queues ∧
    Authorized a b (cut false) base base ∧ ¬ Authorized a b (cut true) base base := by
  intro a b history cut base
  have reached (t) : Run a (initial t) history (cut t) :=
    checked_run ((show ∀ u, accepts a (initial u) history = true by decide) t)
  have stopped (t) : Stopped a (cut t) := stopped_of_no_turn
    ((show ∀ u i, ready a (cut u) i = false by decide) t)
  have fit (t) := run_fits (reached t) (fun _ => Nat.zero_le _)
  refine ⟨fun t => ⟨reached t,stopped t⟩,rfl,?_,?_⟩
  · intro w u path _
    cases path with
    | cons st _ => exact (stopped false _ _ st).elim
    | nil =>
      refine (capacity_iff _ (fit false)).mpr (fun r => ⟨?_,?_⟩)
      · rintro v ⟨_,run⟩
        exact Nat.le_trans (run_fits run (fit false) r) (by decide)
      · rintro ⟨v,_,_,⟨_,run⟩,_,extra⟩
        cases run with
        | cons st _ => exact (stopped false _ _ st).elim
        | nil =>
          have blocked : Stopped b (cut false) := stopped_of_no_turn (by decide)
          exact (blocked _ _ extra).elim
  · intro ok
    have same := (ok [] _ .nil (fun _ => Nat.le_refl _)).2
    have enabled : accepts b (cut true) history = true := by decide
    have blocked : accepts a (cut true) history = false := by decide
    have impossible := (accepts_iff _ _).mpr ((same.1 history).mpr ⟨_,checked_run enabled⟩)
    exact Bool.false_ne_true (blocked.symm.trans impossible)

#koto_audit stopped_insufficient

end Resizing

#koto_audit obstructions
#koto_audit fill_spec
#koto_audit realizes_iff
#koto_audit transfer
#koto_audit at_hold
#koto_audit support_iff

end Koto.Link.Buffered.Support
