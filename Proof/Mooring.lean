import Proof.Wake

/-! Separate writer admission from word delivery. Later admissions can
occur before earlier data. The receiver never branches on packet origin. -/
namespace Koto.Mooring
open Wake

variable {V M A : Type}

structure Source (V M A : Type) where
  options : List M
  all : ∀ m, m ∈ options
  first : M
  allow : V → M → Bool
  width : Nat
  read : M → Nat → A

structure Image (V A : Type) where
  start : Nat
  mask : V → Nat
  table : Array (Array A)

inductive Event (V : Type)
  | request (v : V)
  | put (a : Nat)
  | close

inductive Out (A : Type)
  | gate (ok : Bool)
  | stored
  | answer (a : A)

inductive Op (V : Type)
  | load (v : V)
  | intersect
  | check
  | union
  | pick
  | row (i : Nat)
  | atWord (a : Nat)
  | reset

structure State where
  live : Nat
  word : Nat

structure History (V : Type) where
  accepted : List V
  word : Nat

def step (p : Image V A) (z : State) : Event V → Option (State × Out A × List (Op V))
  | .request v =>
    let next := z.live &&& p.mask v
    some (if next = 0 then z else ⟨next,z.word⟩,.gate (next != 0),[.load v,.intersect,.check])
  | .put a => some (⟨z.live,z.word ||| a⟩,.stored,[.union])
  | .close => do
    let i := z.live.log2
    let row ← p.table[i]?
    let a ← row[z.word]?
    return (⟨p.start,0⟩,.answer a,[.pick,.row i,.atWord z.word,.reset])

def run (p : Image V A) (z : State) : List (Event V) → Option (State × List (Out A) × List (Op V))
  | [] => some (z,[],[])
  | e :: es => do
    let (t,o,c) ← step p z e
    let (u,os,cs) ← run p t es
    return (u,o::os,c++cs)

theorem resume (p : Image V A) (z : State) (xs ys : List (Event V)) :
    run p z (xs ++ ys) = (do
      let (t,os,cs) ← run p z xs
      let (u,ps,ds) ← run p t ys
      return (u,os++ps,cs++ds)) := by
  induction xs generalizing z with
  | nil => cases h : run p z ys <;> simp [run,h]
  | cons e es ih =>
    cases a : step p z e with
    | none => simp [run,a]
    | some r =>
      obtain ⟨t,o,c⟩ := r
      cases b : run p t es with
      | none => simp [run,a,ih,b]
      | some u =>
        obtain ⟨h,os,cs⟩ := u
        cases d : run p h ys <;> simp [run,a,ih,b,d]

namespace Source
variable (q : Source V M A)

def view : Wake.Source M V Unit := ⟨q.options,q.all,q.allow,fun _ => ()⟩

def compile : Image V A where
  start := q.view.remaining []
  mask v := pack (q.allow v) q.options
  table := (q.options.map fun m =>
    Array.ofFn fun i : Fin (2^q.width) => q.read m i.val).toArray

def encode (h : History V) : State := ⟨q.view.remaining h.accepted,h.word⟩
def Ok (h : History V) := (∃ m, q.view.Fits h.accepted m) ∧ h.word < 2^q.width

def Fits : Event V → Prop
  | .put a => a < 2^q.width
  | _ => True

def index (h : History V) := (q.view.remaining h.accepted).log2
def choose (h : History V) := q.options[q.index h]?.getD q.first
def accepts (h : History V) (v : V) := q.view.remaining (h.accepted ++ [v]) != 0

def spec (h : History V) : Event V → History V × Out A
  | .request v =>
    (if q.accepts h v then ⟨h.accepted ++ [v],h.word⟩ else h,.gate (q.accepts h v))
  | .put a => (⟨h.accepted,h.word ||| a⟩,.stored)
  | .close => (⟨[],0⟩,.answer (q.read (q.choose h) h.word))

def direct (h : History V) : Event V → List (Op V)
  | .request v => [.load v,.intersect,.check]
  | .put _ => [.union]
  | .close => [.pick,.row (q.index h),.atWord h.word,.reset]

theorem initial : q.Ok ⟨[],0⟩ :=
  ⟨⟨q.first,by simp [Wake.Source.Fits]⟩,Nat.two_pow_pos _⟩

theorem grant (h : History V) (v : V) :
    q.accepts h v = true ↔ ∃ m, q.view.Fits (h.accepted ++ [v]) m := by
  simp only [accepts,bne_iff_ne,Wake.Source.viable]

theorem chosen {h : History V} (ok : q.Ok h) :
    q.options[q.index h]? = some (q.choose h) ∧ q.view.Fits h.accepted (q.choose h) := by
  obtain ⟨m,hit,good⟩ := (q.view.bits h.accepted _).mp
    (Nat.testBit_log2 ((q.view.viable _).mpr ok.1))
  change q.options[q.index h]? = some m at hit
  simp only [choose,hit,Option.getD_some]
  exact ⟨trivial,good⟩

theorem preserved {h : History V} {e : Event V} (ok : q.Ok h) (fits : q.Fits e) :
    q.Ok (q.spec h e).1 := by
  cases e with
  | put a => exact ⟨ok.1,Nat.or_lt_two_pow ok.2 fits⟩
  | close => exact q.initial
  | request v =>
    simp only [spec]
    split
    · exact ⟨(q.grant _ _).mp (by assumption),ok.2⟩
    · exact ok

theorem denied {h : History V} {v : V} (no : q.accepts h v = false) :
    q.spec h (.request v) = (h,.gate false) := by
  simp [spec,no]

theorem lower {h : History V} (ok : q.Ok h) (e : Event V) :
    step q.compile (q.encode h) e =
      some (q.encode (q.spec h e).1,(q.spec h e).2,q.direct h e) := by
  cases e with
  | put => rfl
  | request v =>
    have eq : q.view.remaining h.accepted &&& q.compile.mask v =
        q.view.remaining (h.accepted ++ [v]) := q.view.feed _ _
    simp only [step,encode,eq,spec,direct,accepts]
    by_cases empty : q.view.remaining (h.accepted ++ [v]) = 0 <;> simp [empty]
  | close =>
    have hit := (q.chosen ok).1
    simp only [step,encode,compile,spec,direct,List.getElem?_toArray,List.getElem?_map]
    unfold index at *
    simp [hit,ok.2]

def eval (h : History V) : List (Event V) → History V × List (Out A) × List (Op V)
  | [] => (h,[],[])
  | e::es =>
    let a := q.spec h e
    let b := eval a.1 es
    (b.1,a.2::b.2.1,q.direct h e ++ b.2.2)

theorem execution (h : History V) (es : List (Event V))
    (ok : q.Ok h) (valid : ∀ e ∈ es, q.Fits e) :
    q.Ok (q.eval h es).1 ∧
    run q.compile (q.encode h) es = some (q.encode (q.eval h es).1,(q.eval h es).2) := by
  induction es generalizing h with
  | nil => exact ⟨ok,rfl⟩
  | cons e es ih =>
    have next := q.preserved ok (valid e (by simp))
    obtain ⟨inv,eq⟩ := ih _ next (fun _ he => valid _ (List.mem_cons_of_mem _ he))
    exact ⟨inv,by simp [run,q.lower ok e,eq,eval]⟩

def price : Event V → Nat
  | .request _ => 3
  | .put _ => 1
  | .close => 4

theorem cost (h : History V) (es : List (Event V)) :
    (q.eval h es).2.2.length = (es.map price).sum := by
  induction es generalizing h with
  | nil => rfl
  | cons e es ih =>
    have len : (q.direct h e).length = price e := by cases e <;> rfl
    simp only [eval,List.length_append,len,ih,List.map_cons,List.sum_cons]

theorem safe {loans : Lifetime.Loans} {a b : Lifetime.State} {events : List Lifetime.Event}
    (host : Lifetime.Run loans a events b) (start : Lifetime.Safe loans a)
    {h : History V} {es : List (Event V)} (ok : q.Ok h) (valid : ∀ e ∈ es, q.Fits e) :
    run q.compile (q.encode h) es = some (q.encode (q.eval h es).1,(q.eval h es).2) ∧
    Lifetime.Safe loans b ∧ ∀ k ∈ a.live, ∀ u ∈ loans k, u ∈ b.retired →
      Lifetime.Event.cqe k false ∈ events :=
  ⟨(q.execution h es ok valid).2,host.preserves_safe start,
    fun _ h _ hu => Lifetime.retirement_requires_terminal host start h hu⟩

end Source
end Koto.Mooring
