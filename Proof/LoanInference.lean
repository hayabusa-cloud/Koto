import Proof.PhysicalCut
import Proof.RoleSites

/-! Recover fixed loans from observations of the union of busy resources.
    A physical reading need not distinguish two users of the same buffer. -/
namespace Koto.LoanInference
open Lifetime (Key Loans)
open Sequence (Resource)
open Kernel.Sites (Uses)
open BranchExecution (Event)
open Installed (Host observe replay)

structure Cut where
  live : List Key
  busy : List Resource

abbrev Samples := List (List Resource)

/-- A fixed table explains a history when the unions agree at every cut. -/
abbrev Explains (cs : List Cut) (t : Loans) : Prop :=
  ∀ c ∈ cs, (∀ r ∈ c.busy, Uses c.live t r) ∧
    ∀ q ∈ c.live, ∀ r ∈ t q, r ∈ c.busy

instance (qs : List Key) (t : Loans) (r : Resource) : Decidable (Uses qs t r) :=
  inferInstanceAs (Decidable (∃ q ∈ qs, r ∈ t q))

variable {cs : List Cut} {rs : List Resource} {q : Key} {r : Resource} {t : Loans}

/-- An unseen key has no evidence. Only observed keys have a greatest row. -/
def inferLoans (rs : List Resource) (cs : List Cut) : Loans := fun k =>
  if ∃ c ∈ cs, k ∈ c.live then
    rs.filter fun x => decide (∀ c ∈ cs, k ∈ c.live → x ∈ c.busy)
  else []

abbrev Within (rs : List Resource) (cs : List Cut) := ∀ c ∈ cs, ∀ x ∈ c.busy, x ∈ rs
abbrev Seen (cs : List Cut) (k : Key) := ∃ c ∈ cs, k ∈ c.live

theorem greatest (valid : Within rs cs) (ok : Explains cs t)
    (seen : Seen cs q) (has : r ∈ t q) : r ∈ inferLoans rs cs q := by
  have all : ∀ c ∈ cs, q ∈ c.live → r ∈ c.busy :=
    fun c hc live => (ok c hc).2 q live r has
  obtain ⟨c,hc,hq⟩ := id seen
  unfold inferLoans
  rw [ite_eq_left seen]
  exact List.mem_filter.mpr ⟨valid c hc _ (all c hc hq),decide_eq_true all⟩

/-- Failure of the greatest table rules out *every* fixed table, even
    when many keys can borrow the same resource simultaneously. -/
theorem exact (valid : Within rs cs) :
    Explains cs (inferLoans rs cs) ↔ ∃ u, Explains cs u := by
  refine ⟨fun ok => ⟨_,ok⟩,?_⟩
  rintro ⟨u,ok⟩ c hc
  constructor
  · intro x busy
    obtain ⟨k,hk,hx⟩ := (ok c hc).1 x busy
    exact ⟨k,hk,greatest valid ok ⟨c,hc,hk⟩ hx⟩
  · intro k hk x hx
    have seen : Seen cs k := ⟨c,hc,hk⟩
    rw [inferLoans, ite_eq_left seen] at hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2 c hc hk

theorem possible_iff (valid : Within rs cs) (ok : Explains cs (inferLoans rs cs))
    (seen : Seen cs q) :
    r ∈ inferLoans rs cs q ↔ ∃ u, Explains cs u ∧ r ∈ u q := by
  exact ⟨fun h => ⟨_,ok,h⟩,fun ⟨_,u,has⟩ => greatest valid u seen has⟩

/-- One sample needs this key even if every alternative borrows as much as possible. -/
abbrev Required (cs : List Cut) (upper : Loans) (k : Key) (x : Resource) :=
  ∃ c ∈ cs, x ∈ c.busy ∧ ∀ j ∈ c.live, x ∈ upper j → j = k

theorem forced_iff (valid : Within rs cs) (ok : Explains cs (inferLoans rs cs)) :
    Required cs (inferLoans rs cs) q r ↔ ∀ u, Explains cs u → r ∈ u q := by
  constructor
  · rintro ⟨c,hc,busy,only⟩ u hu
    obtain ⟨k,hk,has⟩ := (hu c hc).1 r busy
    exact only k hk (greatest valid hu ⟨c,hc,hk⟩ has) ▸ has
  · intro forced
    let less : Loans := fun k => (inferLoans rs cs k).filter fun x => !(k == q && x == r)
    apply Classical.byContradiction
    intro absent
    suffices Explains cs less by
      have h := forced less this
      simp [less] at h
    intro c hc
    constructor
    · intro x busy
      apply Classical.byContradiction
      intro missing
      obtain ⟨k,hk,has⟩ := (ok c hc).1 x busy
      have needed (j) (live : j ∈ c.live) (can : x ∈ inferLoans rs cs j) :
          j = q ∧ x = r := by
        apply Classical.byContradiction
        intro no
        apply missing
        refine ⟨j,live,List.mem_filter.mpr ⟨can,?_⟩⟩
        by_cases eq : j = q
        · have ne : x ≠ r := fun other => no ⟨eq,other⟩
          simp [ne]
        · simp [eq]
      obtain ⟨_,rfl⟩ := needed k hk has
      exact absent ⟨c,hc,busy,fun j l h => (needed j l h).1⟩
    · intro k live x mem
      exact (ok c hc).2 k live x (List.mem_filter.mp mem).1

/-- A later observation can rule out a loan, but cannot add a candidate
    for a previously observed identity. -/
theorem extend (seen : Seen cs q) (more : List Cut) :
    inferLoans rs (cs ++ more) q ⊆ inferLoans rs cs q := by
  have both : Seen (cs ++ more) q := by
    obtain ⟨c,h,hq⟩ := seen
    exact ⟨c,List.mem_append_left _ h,hq⟩
  unfold inferLoans
  rw [ite_eq_left both, ite_eq_left seen]
  intro x hx
  obtain ⟨inRs,h⟩ := List.mem_filter.mp hx
  exact List.mem_filter.mpr ⟨inRs,decide_eq_true fun c hc =>
    of_decide_eq_true h c (List.mem_append_left _ hc)⟩

/-- Replay just the changes of membership. Results, cancellation requests
    and intermediate completions leave every outstanding key in place. -/
def update (live : List Key) : Event → List Key
  | .host (.admit k) => k :: live
  | .host (.cqe k false) => live.filter (· != k)
  | _ => live

def cuts (live : List Key) : List Event → Samples → List Cut
  | [], b :: _ => [⟨live,b⟩]
  | e :: es, b :: bs => ⟨live,b⟩ :: cuts (update live e) es bs
  | _, [] => []

def requiredLoans (cs : List Cut) (upper : Loans) : Loans := fun k =>
  (upper k).filter fun x => decide (Required cs upper k x)

/-- Check the Go output, including the distinction between a possible loan
    and a loan shared by all explanations. -/
abbrev Checked (rs : List Resource) (es : List Event) (bs : Samples)
    (upper required : Loans) :=
  bs.length = es.length + 1 ∧ Within rs (cuts [] es bs) ∧
  Explains (cuts [] es bs) upper ∧
  ∀ c ∈ cuts [] es bs, ∀ k ∈ c.live,
    upper k = inferLoans rs (cuts [] es bs) k ∧
    required k = requiredLoans (cuts [] es bs) upper k

variable {es : List Event} {bs : Samples} {required : Loans}

theorem rows (ok : Checked rs es bs t required) (seen : Seen (cuts [] es bs) q) :
    (r ∈ t q ↔ ∃ u, Explains (cuts [] es bs) u ∧ r ∈ u q) ∧
    (r ∈ required q ↔ ∀ u, Explains (cuts [] es bs) u → r ∈ u q) := by
  obtain ⟨_,valid,model,eq⟩ := ok
  obtain ⟨c,hc,live⟩ := id seen
  have full := (exact valid).mpr ⟨_,model⟩
  have must : Required (cuts [] es bs) t q r ↔
      Required (cuts [] es bs) (inferLoans rs (cuts [] es bs)) q r := by
    constructor
    · rintro ⟨a,ha,busy,only⟩
      exact ⟨a,ha,busy,fun j hj has => only j hj (by rw [(eq a ha j hj).1]; exact has)⟩
    · rintro ⟨a,ha,busy,only⟩
      exact ⟨a,ha,busy,fun j hj has => only j hj (by rw [← (eq a ha j hj).1]; exact has)⟩
  obtain ⟨can,need⟩ := eq c hc q live
  constructor
  · rw [can]
    exact possible_iff valid full seen
  · rw [need,requiredLoans,List.mem_filter,decide_eq_true_iff,must,forced_iff valid full]
    exact ⟨And.right,fun h => ⟨h t model,h⟩⟩

private theorem next_live {h u : Host} {e : Event} (accepted : observe t h e = some u) :
    u.ledger.live = update h.ledger.live e := by
  cases e with
  | host e =>
    simp only [observe] at accepted
    split at accepted
    · rename_i allowed
      obtain ⟨l,step,out⟩ := Option.map_eq_some_iff.mp accepted
      subst u
      cases Lifetime.advance_iff.mp step with
      | release => exact False.elim allowed
      | @cqe _ _ more _ => cases more <;> rfl
      | _ => rfl
    · contradiction
  | poll a reply =>
    simp only [observe] at accepted
    split at accepted
    · cases a <;> simp [Execution.retire,Lifetime.advance] at accepted
      · cases accepted.2; rfl
      all_goals cases accepted; rfl
    · cases accepted; rfl

open EndpointTarget (table)
open Installed (drive)
variable {g : Branch.Code} {slots : Installed.Slots} {i j : Nat} {h u : Host}

private theorem cut_at {pre post : List Event}
    (driver : drive (table g) slots i (pre ++ post) = some j)
    (owner : replay t h (pre ++ post) = some u)
    (sample : bs[pre.length]? = some rs) :
    ∃ k v, drive (table g) slots i pre = some k ∧ replay t h pre = some v ∧
      ⟨v.ledger.live,rs⟩ ∈ cuts h.ledger.live (pre ++ post) bs := by
  induction pre generalizing h i bs with
  | nil =>
    cases bs with
    | nil => simp at sample
    | cons a bs =>
      have eq : a = rs := by simpa using sample
      subst a
      exact ⟨i,h,rfl,rfl,by cases post <;> simp [cuts]⟩
  | cons e pre ih =>
    cases bs with
    | nil => simp at sample
    | cons a bs =>
      rw [List.cons_append,drive] at driver
      rw [List.cons_append,replay] at owner
      obtain ⟨k,one,dr⟩ := Option.bind_eq_some_iff.mp driver
      obtain ⟨v,obs,rep⟩ := Option.bind_eq_some_iff.mp owner
      obtain ⟨p,w,d,o,mem⟩ := ih dr rep (bs := bs) (by simpa using sample)
      refine ⟨p,w,by rw [drive,one]; exact d,by rw [replay,obs]; exact o,?_⟩
      rw [List.cons_append,cuts,← next_live obs]
      exact List.mem_cons_of_mem _ mem

/-- At every recorded prefix the actual installed release test agrees with
    absence from the reading, for every held resource. -/
def Clearance (s : Role.Spec) (g : Branch.Code) (slots : Installed.Slots)
    (t : Loans) (es : List Event) (bs : Samples) : Prop :=
  ∀ pre post : List Event, es = pre ++ post → ∀ busy, bs[pre.length]? = some busy →
    ∃ k v, drive (table g) slots 0 pre = some k ∧
      replay t (Role.Execution.initial s) pre = some v ∧
      ∀ x ∈ v.held, (Kernel.Sites.settle t v (.inr x)).isSome ↔ x ∉ busy

theorem release_at {s : Role.Spec} {entries : Role.Entries}
    (ok : Role.check s g entries = true) (schema : Installed.fits slots s.owned)
    (driver : drive (table g) slots 0 es = some j)
    (owner : replay t (Role.Execution.initial s) es = some u)
    (model : Explains (cuts [] es bs) t) : Clearance s g slots t es bs := by
  rintro pre post rfl busy sample
  obtain ⟨k,v,d,o,mem⟩ := cut_at driver owner sample
  have part := (Role.Execution.soundness ok schema d o).2.1
  obtain ⟨cover,only⟩ := model ⟨v.ledger.live,busy⟩ mem
  refine ⟨k,v,d,o,?_⟩
  intro x held
  rw [Kernel.Sites.release_iff part held]
  constructor
  · intro free used
    obtain ⟨a,live,has⟩ := cover x used
    exact free a live has
  · exact fun absent a live has => absent (only a live x has)

/-- Resources covered by the current requests are held and unretired.
    This fact needs no worker, instruction table or progress assumption. -/
private def Accounted (t : Loans) (h : Host) :=
  ∀ x, Uses h.ledger.live t x → x ∈ h.held ∧ x ∉ h.ledger.retired

private theorem accounted_step {e : Event} (inv : Accounted t h)
    (step : observe t h e = some u) : Accounted t u := by
  cases e with
  | host e =>
    simp only [observe] at step
    split at step
    · rename_i allowed
      obtain ⟨l,move,out⟩ := Option.map_eq_some_iff.mp step
      subst u
      cases Lifetime.advance_iff.mp move with
      | release => exact False.elim allowed
      | admit _ free =>
        rintro x ⟨k,hk,hx⟩
        rcases List.mem_cons.mp hk with rfl | old
        · exact ⟨allowed x hx,free x hx⟩
        · exact inv x ⟨k,old,hx⟩
      | @cqe _ _ more _ =>
        cases more
        · rintro x ⟨k,hk,hx⟩
          exact inv x ⟨k,(List.mem_filter.mp hk).1,hx⟩
        · exact inv
      | _ => exact inv
    · contradiction
  | poll a reply =>
    simp only [observe] at step
    split at step
    · cases a <;> simp [Execution.retire,Lifetime.advance] at step
      · rename_i z
        obtain ⟨⟨clear,_⟩,rfl⟩ := step
        rintro x ⟨k,hk,hx⟩
        have ne : x ≠ z := fun eq => clear k hk (eq ▸ hx)
        have held := inv x ⟨k,hk,hx⟩
        exact ⟨(List.mem_erase_of_ne ne).mpr held.1,fun e =>
          (List.mem_cons.mp e).elim ne held.2⟩
      all_goals cases step; exact inv
    · cases step; exact inv

private theorem transfer {e : Event} {alt : Loans} (step : observe t h e = some u)
    (prior : ∀ x, Uses h.ledger.live alt x → Uses h.ledger.live t x)
    (after : Accounted alt u) : observe alt h e = some u := by
  cases e with
  | host e =>
    cases e with
    | admit k =>
      simp [observe,Execution.HostAllowed,Lifetime.advance] at step ⊢
      obtain ⟨_,⟨fresh,_⟩,rfl⟩ := step
      exact ⟨fun x hx => (after x ⟨k,List.mem_cons_self,hx⟩).1,
        ⟨fresh,fun x hx => (after x ⟨k,List.mem_cons_self,hx⟩).2⟩,rfl⟩
    | release => simp [observe,Execution.HostAllowed] at step
    | _ => exact step
  | poll a reply =>
    cases a with
    | release x =>
      by_cases granted : reply.observation.control = .ok
      · simp [observe,granted,Execution.retire,Lifetime.advance] at step ⊢
        obtain ⟨⟨clear,free⟩,out⟩ := step
        refine ⟨⟨?_,free⟩,out⟩
        intro k live borrows
        obtain ⟨j,hj,hx⟩ := prior x ⟨k,live,borrows⟩
        exact clear j hj hx
      · simpa [observe,granted] using step
    | _ => exact step

private theorem included {alt : Loans} (ok : Explains cs t) (other : Explains cs alt)
    {c : Cut} (mem : c ∈ cs) (x : Resource) (busy : Uses c.live alt x) :
    Uses c.live t x := by
  obtain ⟨k,hk,hx⟩ := busy
  exact (ok c mem).1 x ((other c mem).2 k hk x hx)

private theorem replay_other {alt : Loans}
    (size : bs.length = es.length + 1)
    (ok : Explains (cuts h.ledger.live es bs) t)
    (other : Explains (cuts h.ledger.live es bs) alt)
    (inv : Accounted t h) (accepted : replay t h es = some u) :
    replay alt h es = some u := by
  induction es generalizing h bs with
  | nil => exact accepted
  | cons e es ih =>
    cases bs with
    | nil => simp at size
    | cons b bs =>
      rw [replay] at accepted
      obtain ⟨v,step,tail⟩ := Option.bind_eq_some_iff.mp accepted
      rw [cuts,← next_live step] at ok other
      have next := accounted_step inv step
      have length : bs.length = es.length + 1 := by simpa using size
      have present : ∃ c ∈ cuts v.ledger.live es bs, c.live = v.ledger.live := by
        cases bs with
        | nil => simp at length
        | cons a rest =>
          exact ⟨⟨_,a⟩,by cases es <;> simp [cuts],rfl⟩
      obtain ⟨c,mem,live⟩ := present
      have after : Accounted alt v := by
        intro x used
        apply next
        rw [← live] at used ⊢
        exact included ok other (List.mem_cons_of_mem _ mem) x used
      have move := transfer step (included ok other List.mem_cons_self) after
      rw [replay,move]
      exact ih length (fun a ma => ok a (List.mem_cons_of_mem _ ma))
        (fun a ma => other a (List.mem_cons_of_mem _ ma)) next tail

/-- All explaining tables accept exactly the same recorded history, with
    identical final ownership, pending keys and replay protection. -/
theorem agreement {alt : Loans} (initial : List Resource)
    (size : bs.length = es.length + 1)
    (ok : Explains (cuts [] es bs) t) (other : Explains (cuts [] es bs) alt) :
    replay t ⟨initial,{}⟩ es = replay alt ⟨initial,{}⟩ es := by
  have start (table : Loans) : Accounted table ⟨initial,{}⟩ := by simp [Accounted,Uses]
  cases left : replay t ⟨initial,{}⟩ es with
  | some v => exact (replay_other size ok other (start t) left).symm
  | none =>
    cases right : replay alt ⟨initial,{}⟩ es with
    | none => rfl
    | some v => exact left.symm.trans (replay_other size other ok (start alt) right)

open Role.Sites (receipts)
open Kernel.Sites (Receipt release)

/-- In separate recordings only an owner step consumes a new reading.
    Every private worker step retains the previous reading. -/
def expand : List Event → Samples → Samples
  | [], bs => bs
  | _, [] => []
  | .host _ :: rest, b :: bs => b :: expand rest bs
  | .poll a r :: rest, b :: bs =>
    b :: expand rest (if (release a r).isSome then bs else b :: bs)

private def logged : Receipt → Event
  | .inl op => .host op
  | .inr x => .poll (.release x) ⟨⟨0,.ok⟩,false⟩

private theorem projected (a : Sequence.Action) (p : Branch.Reply) (es : List Event) :
    receipts (.poll a p :: es) =
      ((release a p).map Sum.inr).toList ++ receipts es := by
  cases eq : release a p <;>
    simp [Role.Sites.receipts,Independent.reports,Role.Sites.encode,Role.Sites.signal,eq]

theorem expand_length (n : bs.length = (receipts es).length + 1) :
    (expand es bs).length = es.length + 1 := by
  induction es generalizing bs with
  | nil => exact n
  | cons e es ih =>
    cases bs with
    | nil => simp at n
    | cons b bs =>
      cases e with
      | host ev =>
        rw [show receipts (.host ev :: es) = .inl ev :: receipts es from rfl] at n
        simpa only [expand,List.length_cons] using congrArg Nat.succ (ih (bs := bs) (by simpa using n))
      | poll a p =>
        rw [projected] at n
        cases h : release a p with
        | some x =>
          have next := ih (bs := bs) (by simpa [h] using n)
          simp [expand,h,next]
        | none =>
          have next := ih (bs := b :: bs) (by simpa [h] using n)
          simp [expand,h,next]

private theorem projected_mem (live : List Key) (c : Cut) (es : List Event) (bs : Samples) :
    c ∈ cuts live es (expand es bs) ↔ c ∈ cuts live ((receipts es).map logged) bs := by
  induction es generalizing live bs with
  | nil => rfl
  | cons e es ih =>
    cases bs with
    | nil => simp [expand,cuts]
    | cons b bs =>
      cases e with
      | host ev =>
        rw [show receipts (.host ev :: es) = .inl ev :: receipts es from rfl]
        simp [expand,cuts,logged,ih]
      | poll a p =>
        rw [projected]
        cases h : release a p with
        | some x => simp [expand,h,cuts,logged,update,ih]
        | none =>
          simp [expand,h,cuts,update,ih]
          intro eq
          subst c
          cases (receipts es).map logged <;> simp [cuts]

/-- Every interleaving with the same owner log has exactly the same
    explanations, regardless of how many private worker polls it contains. -/
theorem owner_orders {fs : List Event} (same : receipts es = receipts fs) :
    Explains (cuts [] es (expand es bs)) t ↔ Explains (cuts [] fs (expand fs bs)) t := by
  simp only [Explains,projected_mem,same]

/-- An explaining table may replace the inferred one throughout the
    recording. The recursive kernel and each installed cut agree. -/
theorem execution {s : Role.Spec} {entries : Role.Entries} {alt : Loans}
    (ok : Role.check s g entries = true) (schema : Installed.fits slots s.owned)
    (driver : drive (table g) slots 0 es = some j)
    (owner : replay t (Role.Execution.initial s) es = some u)
    (size : bs.length = es.length + 1) (model : Explains (cuts [] es bs) t)
    (other : Explains (cuts [] es bs) alt) :
    Role.Recursive.Executes s entries alt es u ∧ Clearance s g slots alt es bs := by
  have run : replay alt (Role.Execution.initial s) es = some u :=
    (agreement s.owned size other model).trans owner
  exact ⟨(Role.Recursive.exact_iff ok schema).mpr ⟨⟨j,driver⟩,run⟩,
    release_at ok schema driver run other⟩

/-- Change both the order of private steps and the attribution of shared
    loans. Only the original two histories and the owner's readings matter. -/
theorem independent {s : Role.Spec} {entries : Role.Entries} {alt : Loans} {fs : List Event}
    (ok : Role.check s g entries = true) (schema : Installed.fits slots s.owned)
    (driver : drive (table g) slots 0 es = some j)
    (owner : replay t (Role.Execution.initial s) es = some u)
    (size : bs.length = (receipts es).length + 1)
    (model : Explains (cuts [] es (expand es bs)) t)
    (same : Role.Sites.Same es fs)
    (other : Explains (cuts [] es (expand es bs)) alt) :
    Role.Recursive.Executes s entries alt fs u ∧ Clearance s g slots alt fs (expand fs bs) := by
  obtain ⟨d,o⟩ := Role.Sites.replay same g slots 0 t (Role.Execution.initial s)
  rw [same.2] at size
  exact execution ok schema (d.symm.trans driver) (o.symm.trans owner) (expand_length size)
    ((owner_orders same.2).mp model) ((owner_orders same.2).mp other)

end Koto.LoanInference
