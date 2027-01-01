import Proof.PortFrames
import Proof.PortDrive

/-! One completing path discharges the lifetime side condition for every
    history of a typed port. Scheduling, messages and worker generations
    need not agree with the witness. -/
namespace Koto.Port.Progress

open Sequence (Resource)

/-- The type checker tracks current ownership. The ledger additionally
    forbids resurrecting a name once its claim has left the endpoint. -/
def availableNames (past : List Resource) : List Op → Bool
  | [] => true
  | .acquire r :: xs | .accept r :: xs => !past.contains r && availableNames past xs
  | .release r :: xs | .delegate r :: xs => !past.contains r && availableNames (r :: past) xs
  | _ :: xs => availableNames past xs

def Typed (c : Cursor) : Prop :=
  c.held.Nodup ∧ ∃ sizes closed, checked ⟨c.held,sizes,closed⟩ c.rest ∧
    c.data.length = sizes.length ∧ Fits c.data sizes

def Safe (l : Lifetime.Loans) (c : Cursor) : Prop :=
  Typed c ∧ availableNames c.ledger.retired c.rest ∧ Lifetime.WellFormed c.ledger ∧
    Lifetime.Safe l c.ledger

private theorem passed (p : Prop) [Decidable p] : (∃ x, guard p = some x) ↔ p := by
  by_cases h : p <;> simp [guard,h]

private theorem push {data sizes v n} (eq : List.length data = List.length sizes)
    (fit : Fits data sizes) (small : v < n) : Fits (data ++ [v]) (sizes ++ [n]) := by
  intro i
  by_cases hi : i < sizes.length
  · rw [List.getElem?_append_left hi,List.getElem?_append_left (show i < data.length by omega)]
    exact fit i
  rw [List.getElem?_append_right (by omega : sizes.length ≤ i),
    List.getElem?_append_right (by omega : data.length ≤ i),eq]
  cases i - sizes.length <;> simp [small]

private theorem retire {l c d r} (h : relinquish l c r = some d) :
    d = {c with held := c.held.erase r, ledger := {c.ledger with retired := r :: c.ledger.retired}} ∧
    Lifetime.Step l c.ledger (.release r) d.ledger ∧ r ∉ c.ledger.retired := by
  simp [relinquish,bind,Option.bind_eq_some_iff,passed] at h
  obtain ⟨_,_,step,rfl⟩ := h
  have a := Lifetime.advance_iff.mp step
  cases a with
  | release clear fresh => exact ⟨rfl,.release clear fresh,fresh⟩

private theorem commit {l c v d} (h : poll l c true v = some d) :
    (availableNames c.ledger.retired c.rest ↔ availableNames d.ledger.retired d.rest) ∧
      (Safe l c → Safe l d) := by
  unfold poll at h
  cases rest : c.rest with
  | nil => simp [rest] at h
  | cons op tail =>
    cases op <;> cases v <;> simp [rest,calls,bind,Option.bind_eq_some_iff,passed] at h
    case delegate.none | release.none =>
      obtain ⟨rfl,step,fresh⟩ := retire h
      refine ⟨by simp [availableNames,fresh],?_⟩
      rintro ⟨⟨once,ss,b,ok,len,fit⟩,next,wf,safe⟩
      simp only [rest,checked,Bool.and_eq_true] at ok
      simp [rest,availableNames] at next
      exact ⟨⟨once.erase _,ss,b,ok.2,len,fit⟩,next.2,step.preserves_wellFormed wf,
        step.preserves_safe safe⟩
    case acquire.none | accept.none =>
      obtain ⟨⟨distinct,fresh⟩,rfl⟩ := h
      refine ⟨by simp [availableNames,fresh],?_⟩
      rintro ⟨⟨once,ss,b,ok,len,fit⟩,next,wf,safe⟩
      simp only [rest,checked,Bool.and_eq_true] at ok
      simp [rest,availableNames] at next
      exact ⟨⟨List.nodup_cons.mpr ⟨distinct,once⟩,ss,b,ok.2,len,fit⟩,next.2,wf,safe⟩
    case recv.some =>
      obtain ⟨small,rfl⟩ := h
      refine ⟨by simp [availableNames],?_⟩
      rintro ⟨⟨once,ss,b,ok,len,fit⟩,next,wf,safe⟩
      simp only [rest,checked,Bool.and_eq_true] at ok
      simp [rest,availableNames] at next
      exact ⟨⟨once,_,b,ok.2,by simp [len],push len fit small⟩,next,wf,safe⟩
    all_goals first | subst d | obtain ⟨_,rfl⟩ := h
    all_goals
      refine ⟨by simp [availableNames],?_⟩
      rintro ⟨⟨once,ss,b,ok,len,fit⟩,next,wf,safe⟩
      simp only [rest,checked,Bool.and_eq_true] at ok
      simp [rest,availableNames] at next
      exact ⟨⟨once,ss,_,ok.2,len,fit⟩,next,wf,safe⟩

private theorem step {l c e d} (h : advance l c e = some d) :
    (availableNames c.ledger.retired c.rest ↔ availableNames d.ledger.retired d.rest) ∧
      (Safe l c → Safe l d) := by
  cases e with
  | poll w yes v =>
    cases yes
    · rw [pending l c w v d h]
      exact ⟨Iff.rfl,id⟩
    simp [advance] at h
    exact commit h.2
  | move w owner =>
    simp [advance] at h
    rw [← h.2]
    exact ⟨Iff.rfl,id⟩
  | host e =>
    cases e <;> simp [advance,bind,Option.bind_eq_some_iff,passed] at h
    case' admit => replace h := h.2
    all_goals
      obtain ⟨_,a,rfl⟩ := h
      have legal := Lifetime.advance_iff.mp a
      refine ⟨?_,?_⟩
      · cases legal; exact Iff.rfl
      · rintro ⟨typed,next,wf,safe⟩
        refine ⟨typed,?_,legal.preserves_wellFormed wf,legal.preserves_safe safe⟩
        cases legal; exact next

theorem history {l c es d} (h : run l c es = some d) :
    (availableNames c.ledger.retired c.rest ↔ availableNames d.ledger.retired d.rest) ∧
      (Safe l c → Safe l d) := by
  induction es generalizing c with
  | nil => cases h; exact ⟨Iff.rfl,id⟩
  | cons e es ih =>
    obtain ⟨_,a,b⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨(step a).1.trans (ih b).1,(ih b).2 ∘ (step a).2⟩

theorem fresh {p : Interface} (done : Native.Frames.Completes p) :
    availableNames [] p.code := by
  obtain ⟨_,_,_,_,path,last⟩ := done
  exact (history path).1.mpr (by simp [last,availableNames])

private theorem initial {p : Interface} (valid : p.valid)
    (noReuse : availableNames [] p.code) (l : Lifetime.Loans) : Safe l (start p) := by
  simp only [Interface.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  exact ⟨⟨valid.1,[],false,valid.2,rfl,by simp [Fits,start]⟩,noReuse,
    Lifetime.initial_wellFormed,Lifetime.initial_safe l⟩

theorem preservation {p : Interface} (valid : p.valid) (done : Native.Frames.Completes p)
    {l es d} (path : run l (start p) es = some d) : Safe l d :=
  (history path).2 (initial valid (fresh done) l)

def ReplyAt (data : List Nat) : Op → Option Nat → Prop
  | .recv _ n _, v => ∃ i, v = some i ∧ i < n
  | .send _ _ _ w, v => v = some (w.eval data)
  | .ret .., _ => False
  | _, v => v = none

def Available (l : Lifetime.Loans) (s : Lifetime.State) : Op → Prop
  | .release r | .delegate r => Lifetime.Clear l s r
  | _ => True

/-- There are no other local commit tests. In particular a receive does
    not depend on the rank used to prove the role can complete. -/
theorem progress {l c} (ok : Safe l c) {a tail} (atOp : c.rest = a :: tail) (v : Option Nat) :
    (∃ d, poll l c true v = some d) ↔ ReplyAt c.data a v ∧ Available l c.ledger a := by
  obtain ⟨⟨_,ss,b,typed,_,fit⟩,next,_⟩ := ok
  cases a <;> simp [atOp,checked] at typed <;> simp [atOp,availableNames] at next
  case send =>
    have small := Nat.lt_of_lt_of_le (Word.bounded fit _ typed.1.1.2) typed.1.2
    cases v <;> simp [ReplyAt,Available,poll,calls,atOp,small,bind,Option.bind_eq_some_iff,passed]
  all_goals
    cases v <;> simp [ReplyAt,Available,poll,calls,atOp,relinquish,bind,Option.bind_eq_some_iff,passed,Lifetime.advance]
    all_goals grind

theorem result {l c} (ok : Safe l c) {n w tail} (last : c.rest = .ret n w :: tail) :
    tail = [] ∧ c.held = [] ∧ w.eval c.data < n := by
  obtain ⟨_,ss,b,typed,_,fit⟩ := ok.1
  rw [last] at typed
  have empty : tail = [] := by
    simp only [checked,Bool.and_eq_true,List.isEmpty_iff] at typed
    exact typed.1.1.2
  subst tail
  have h := returns typed fit
  exact ⟨rfl,h.1,h.2.2⟩

/-- A peer may choose any in-range rank and may base its choice on the
    preceding history represented by this cursor. -/
structure Replies where
  read : Cursor → Nat → Nat
  valid : ∀ c n, 0 < n → read c n < n

def Replies.answer (peer : Replies) (c : Cursor) : Op → Option Nat
  | .recv _ n _ => some (peer.read c n)
  | .send _ _ _ w => some (w.eval c.data)
  | _ => none

private theorem next {l c} (ok : Safe l c) {a tail} (atOp : c.rest = a :: tail)
    (call : calls a = 1) (idle : c.ledger.live = []) (peer : Replies) :
    ∃ d, poll l c true (peer.answer c a) = some d := by
  apply (progress ok atOp _).mpr
  obtain ⟨_,ss,b,typed,_⟩ := ok.1
  cases a <;> simp [calls] at call <;>
    simp [Available,ReplyAt,Replies.answer,Lifetime.Clear,idle]
  simp [atOp,checked] at typed
  exact peer.valid _ _ typed.1.1.2

theorem consumed {l c d v a tail} (atOp : c.rest = a :: tail)
    (h : poll l c true v = some d) :
    d.rest = tail ∧ d.ledger.live = c.ledger.live ∧
    d.ledger.issued = c.ledger.issued ∧ d.worker = c.worker := by
  cases a <;> cases v <;> simp [poll,atOp,calls,bind,Option.bind_eq_some_iff,passed] at h
  all_goals first
    | rw [(retire h).1]; exact ⟨rfl,rfl,rfl,rfl⟩
    | subst d; exact ⟨rfl,rfl,rfl,rfl⟩
    | obtain ⟨_,rfl⟩ := h; exact ⟨rfl,rfl,rfl,rfl⟩

def terminals (c : Cursor) : List Event :=
  c.ledger.live.map fun k => .host (.cqe k false)

theorem drain {l c} (ok : Safe l c) :
    ∃ d, run l c (terminals c) = some d ∧ d.ledger.live = [] ∧
      d.rest = c.rest ∧ d.ledger.issued = c.ledger.issued ∧ d.worker = c.worker := by
  generalize eq : c.ledger.live = qs
  induction qs generalizing c with
  | nil => exact ⟨c,by simp [terminals,eq,run],eq,rfl,rfl,rfl⟩
  | cons q qs ih =>
    have once := ok.2.2.1.2.1
    rw [eq,List.nodup_cons] at once
    have same : qs.filter (· != q) = qs := by
      apply List.filter_eq_self.mpr
      exact fun k hk => bne_iff_ne.mpr (fun e => once.1 (e ▸ hk))
    let d := {c with ledger := {c.ledger with live := qs}}
    have a : advance l c (.host (.cqe q false)) = some d := by
      simp [advance,Lifetime.advance,Lifetime.State.complete,eq,same,d]
    obtain ⟨u,path,idle,code,keys⟩ := ih ((step a).2 ok) rfl
    refine ⟨u,?_,idle,code,keys⟩
    simp only [terminals,eq,List.map_cons,run,a,Option.bind_some]
    exact path

/-- Only successful polls, following this particular peer. -/
inductive Play (l : Lifetime.Loans) (peer : Replies) : Cursor → List Event → Cursor → Prop where
  | done (last : c.rest = [.ret n w]) : Play l peer c [] c
  | act (head : c.rest = a :: tail)
      (polls : advance l c (.poll c.worker true (peer.answer c a)) = some d)
      (more : Play l peer d es z) :
      Play l peer c (.poll c.worker true (peer.answer c a) :: es) z

theorem Play.run {l peer c es d} (h : Play l peer c es d) : Port.run l c es = some d := by
  induction h with
  | done => rfl
  | act _ a _ ih => rw [Port.run,a]; exact ih

def Returned (c : Cursor) : Prop :=
  c.ledger.live = [] ∧ c.held = [] ∧ ∃ n w, c.rest = [.ret n w] ∧ w.eval c.data < n

private theorem finish {l c} (ok : Safe l c) (idle : c.ledger.live = []) (peer : Replies) :
    ∃ es d, Play l peer c es d ∧ es.length + 1 = c.rest.length ∧
      d.ledger.issued = c.ledger.issued ∧ Returned d := by
  generalize eq : c.rest = ops
  induction ops generalizing c with
  | nil =>
    obtain ⟨_,ss,b,typed,_⟩ := ok.1
    simp [eq,checked] at typed
  | cons a tail ih =>
    by_cases call : calls a = 1
    · obtain ⟨d,h⟩ := next ok eq call idle peer
      have exec : advance l c (.poll c.worker true (peer.answer c a)) = some d := by
        simpa [advance] using h
      obtain ⟨rest,live,keys,_⟩ := consumed eq h
      obtain ⟨es,u,play,len,same,done⟩ := ih ((step exec).2 ok) (live.trans idle) rest
      exact ⟨_,_,.act eq exec play,by simp [len],same.trans keys,done⟩
    · cases a <;> simp [calls] at call
      obtain ⟨rfl,empty,small⟩ := result ok eq
      exact ⟨[],c,.done eq,rfl,rfl,idle,empty,_,_,eq,small⟩

/-- First supply one terminal completion for each live key. After that
    every remaining action can commit once, for any legal receive policy.
    This constructs a continuation, without assuming a fair scheduler. -/
theorem recovery {l c} (ok : Safe l c) (peer : Replies) :
    ∃ m es d, run l c (terminals c) = some m ∧ Play l peer m es d ∧
      run l c (terminals c ++ es) = some d ∧ es.length + 1 = c.rest.length ∧
      d.ledger.issued = c.ledger.issued ∧ Returned d := by
  obtain ⟨m,h,idle,rest,keys,_⟩ := drain ok
  obtain ⟨es,d,play,len,same,done⟩ := finish ((history h).2 ok) idle peer
  exact ⟨m,es,d,h,play,by rw [append,h];exact play.run,by rw [len,rest],same.trans keys,done⟩

theorem completes_iff {p : Interface} (valid : p.valid) :
    Native.Frames.Completes p ↔ availableNames [] p.code := by
  refine ⟨fresh,fun clean => ?_⟩
  let peer : Replies := ⟨fun _ _ => 0,fun _ _ pos => pos⟩
  obtain ⟨_,_,_,_,_,path,_,_,_,_,n,w,last,_⟩ := recovery (initial valid clean (fun _ => [])) peer
  exact ⟨_,_,n,w,path,last⟩


def work (c : Cursor) := c.rest.length + c.ledger.live.length

private theorem terminal (keys : List Lifetime.Key) (once : keys.Nodup)
    (q : Lifetime.Key) (live : q ∈ keys) :
    keys.length = (keys.filter (· != q)).length + 1 := by
  induction keys with
  | nil => contradiction
  | cons k ks ih =>
    rw [List.nodup_cons] at once
    rcases List.mem_cons.mp live with rfl | rest
    · have keep : ks.filter (· != q) = ks := by
        apply List.filter_eq_self.mpr
        exact fun j h => bne_iff_ne.mpr (fun e => once.1 (e ▸ h))
      simp [keep]
    · have ne : k ≠ q := fun e => once.1 (e.symm ▸ rest)
      simp [ne,ih once.2 rest]

private theorem one {l c e d} (ok : Safe l c) (a : advance l c e = some d) :
    work c ≤ work d + 1 := by
  cases e with
  | poll w yes v =>
    cases yes
    · rw [pending l c w v d a]; omega
    simp [advance] at a
    cases eq : c.rest with
    | nil => simp [poll,eq] at a
    | cons op tail =>
      obtain ⟨rest,live,_⟩ := consumed eq a.2
      simp [work,eq,rest,live]; omega
  | move w owner =>
    simp [advance] at a
    rw [← a.2]; simp [work]
  | host e =>
    cases e <;> simp [advance,bind,Option.bind_eq_some_iff,passed] at a
    case' admit => replace a := a.2
    all_goals
      obtain ⟨_,h,rfl⟩ := a
      cases Lifetime.advance_iff.mp h
    case cqe.cqe q more pending =>
      have eq := terminal _ ok.2.2.1.2.1 q pending
      cases more <;> simp [work,Lifetime.State.complete] <;> omega
    all_goals simp [work] <;> omega

theorem lower {l c es d} (ok : Safe l c) (path : run l c es = some d) :
    work c ≤ es.length + work d := by
  induction es generalizing c with
  | nil => cases path; simp
  | cons e es ih =>
    obtain ⟨_,a,b⟩ := Option.bind_eq_some_iff.mp path
    have bound := one ok a
    have tail := ih ((step a).2 ok) b
    simp only [List.length_cons]
    omega

/-- Minimal number of local events, counting the supplied terminal
    evidence once per key. The return itself requires no poll. -/
theorem minimum {l c} (ok : Safe l c) (budget : Nat) :
    (∃ es d, run l c es = some d ∧ Returned d ∧ es.length ≤ budget) ↔ work c ≤ budget + 1 := by
  constructor
  · rintro ⟨es,d,path,⟨idle,_,_,_,last,_⟩,cost⟩
    have le := lower ok path
    simp [work,last,idle] at le
    unfold work
    omega
  · intro enough
    let peer : Replies := ⟨fun _ _ => 0,fun _ _ pos => pos⟩
    obtain ⟨_,_,_,_,_,path,len,_,done⟩ := recovery ok peer
    refine ⟨_,_,path,done,?_⟩
    simp only [terminals,List.length_append,List.length_map]
    unfold work at enough
    omega


private theorem Play.count {l peer c es d} (h : Play l peer c es d) :
    (attempts es).length = es.length := by
  induction h with
  | done => rfl
  | act _ _ _ ih => simp [attempts] at ih ⊢; exact ih

/-- The continuation starts at the current PC, from any faithful register
    bank. It needs no access to the argument history of the witness. -/
def Resumes (p : Interface) (rs : List Native.Row) (bank : Target.Layout)
    (cs : List Native.Call) (l : Lifetime.Loans) (c : Cursor) (peer : Replies) : Prop :=
  ∃ m es d trace,
    run l c (terminals c) = some m ∧ Play l peer m es d ∧
    run l c (terminals c ++ es) = some d ∧ Returned d ∧
    d.ledger.issued = c.ledger.issued ∧
    (terminals c ++ es).length + 1 = work c ∧
    Native.Drive.walk (Native.Drive.resolve rs bank) (p.code.length - c.rest.length)
      (attempts (terminals c ++ es)) = some trace ∧
    Native.Drive.walk (fun j => cs[j]?) (p.code.length - c.rest.length)
      (attempts (terminals c ++ es)) = some trace ∧
    trace.length + 1 = c.rest.length ∧
    ∀ (storage : Target.Layout) x, storage.Represents (erase c) x →
      ∃ y, storage.play x (attempts (terminals c ++ es)) = some y ∧ storage.Represents (erase d) y

theorem lowered {p : Interface} {rs bank cs}
    (valid : p.valid) (done : Native.Frames.Completes p)
    (proj : List.map Prod.fst rs = p.code) (calls : Native.code rs bank = cs.map some)
    {l past c} (h : run l (start p) past = some c) (peer : Replies) :
    Resumes p rs bank cs l c peer := by
  obtain ⟨m,es,d,settled,play,path,len,same,returned⟩ := recovery (preservation valid done h) peer
  obtain ⟨before,code,_⟩ := Target.address (direct h)
  change p.code = before ++ c.rest at code
  have aligned : (p.code.length - c.rest.length) + (erase c).rest.length = cs.length := by
    have size := congrArg List.length calls
    have orig := congrArg List.length proj
    simp only [Native.code,List.length_map,List.length_zipIdx,code,List.length_append,erase] at size orig ⊢
    omega
  obtain ⟨trace,walk,charge⟩ := Native.Drive.cost aligned (direct path)
  refine ⟨m,es,d,trace,settled,play,path,returned,same,?_,by rwa [Native.Drive.eraseLookup calls],
    walk,?_,?_⟩
  · simp only [List.length_append,terminals,List.length_map,work]; omega
  · have events : attempts (terminals c ++ es) = attempts es := by
      simp [terminals,attempts,List.filterMap_map]
    rw [charge,events,play.count,len]
  · intro storage x represents
    have pending := Target.Layout.play_exact represents (attempts (terminals c ++ es))
    rw [direct path] at pending
    generalize storage.play x (attempts (terminals c ++ es)) = out at *
    cases pending with
    | some eq => exact ⟨_,rfl,eq⟩

/-- The bare list checker alone cannot justify a lifetime claim. Source
    names are fresh and a link witness independently rules this case out. -/
theorem reuse (r : Resource) :
    let p : Interface := ⟨[r],[.release r,.acquire r,.release r,.close,.ret 1 (.lit 0)]⟩
    p.valid ∧ ¬ Native.Frames.Completes p := by
  dsimp only
  refine ⟨by simp [Interface.valid,checked,Word.valid,Word.width],fun done => ?_⟩
  have clean := fresh done
  simp [availableNames] at clean


/-- Checking one successful path is complete for local recoverability.
    This quantifies over different replies and all permitted loan maps. -/
theorem recoverable_iff {p : Interface} (valid : p.valid) :
    Native.Frames.Completes p ↔
      ∀ l past c, run l (start p) past = some c → ∀ peer,
        ∃ m es d, run l c (terminals c) = some m ∧ Play l peer m es d ∧
          run l c (terminals c ++ es) = some d ∧
          (terminals c ++ es).length + 1 = work c ∧ Returned d := by
  constructor
  · intro done l past c path peer
    obtain ⟨m,es,d,a,b,h,len,_,ret⟩ := recovery (preservation valid done path) peer
    exact ⟨m,es,d,a,b,h,by simp [terminals,work]; omega,ret⟩
  · intro all
    let peer : Replies := ⟨fun _ _ => 0,fun _ _ pos => pos⟩
    obtain ⟨_,_,_,_,_,h,_,_,_,n,w,last,_⟩ := all (fun _ => []) [] (start p) rfl peer
    exact ⟨_,_,n,w,h,last⟩

end Koto.Port.Progress
