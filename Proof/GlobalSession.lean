import Proof.SessionPeer

/-! Endpoint projection for global types. Variables use de Bruijn indices.
    Role, label and payload names are interned independently. The caller
    supplies payload formation in the fixed ambient type context. -/
namespace Koto.GlobalSession
open SessionPeer (Side)

inductive Global where
  | done
  | var (index : Nat)
  | loop (body : Global)
  | msg (sender receiver payload : Nat) (rest : Global)
  | choice (sender receiver left right : Nat) (yes no : Global)

inductive Endpoint where
  | done
  | var (index : Nat)
  | loop (body : Endpoint)
  | msg (side : Side) (payload : Nat) (rest : Endpoint)
  | choice (side : Side) (yes no : Endpoint)
  deriving DecidableEq

def roles : Global → List Nat
  | .done | .var _ => []
  | .loop g => roles g
  | .msg p q _ g => p :: q :: roles g
  | .choice p q _ _ a b => p :: q :: (roles a ++ roles b)

def Global.guarded (i : Nat) : Global → Bool
  | .var j => i != j
  | .loop g => g.guarded (i+1)
  | _ => true

def Endpoint.guarded (i : Nat) : Endpoint → Bool
  | .var j => i != j
  | .loop s => s.guarded (i+1)
  | _ => true

abbrev Formation := Nat → Bool

def Local (formed : Formation) (n : Nat) : Endpoint → Prop
  | .done => True
  | .var j => j < n
  | .loop s => Local formed (n+1) s ∧ s.guarded 0
  | .msg _ u s => formed u ∧ Local formed n s
  | .choice _ s t => Local formed n s ∧ Local formed n t

def message (p q r u : Nat) (s : Endpoint) :=
  if r = p then Endpoint.msg .send u s else if r = q then .msg .recv u s else s

def branch (p q r : Nat) (s t : Endpoint) :=
  if r = p then Endpoint.choice .send s t else if r = q then .choice .recv s t else s

/-- The declarative EP rules require a common projection on a hidden
choice and a locally guarded body at a visible loop. -/
inductive Projects (r : Nat) : Global → Endpoint → Prop where
  | done : Projects r .done .done
  | var : Projects r (.var i) (.var i)
  | msg : Projects r g s → Projects r (.msg p q u g) (message p q r u s)
  | choice : Projects r a s → Projects r b t → (r ≠ p → r ≠ q → s = t) →
      Projects r (.choice p q l k a b) (branch p q r s t)
  | loop : r ∈ roles g → Projects r g s → s.guarded 0 →
      Projects r (.loop g) (.loop s)
  | skip : r ∉ roles g → Projects r (.loop g) .done

/-- Only global formation premises. In particular the loop premise is
about the global body. No assumption that local projections are formed. -/
def Well (formed : Formation) (n : Nat) : Global → Prop
  | .done => True
  | .var i => i < n
  | .loop g => Well formed (n+1) g ∧ g.guarded 0
  | .msg p q u g => p ≠ q ∧ formed u ∧ Well formed n g
  | .choice p q l k a b =>
    p ≠ q ∧ l ≠ k ∧ Well formed n a ∧ Well formed n b ∧
      ∀ r, r ≠ p → r ≠ q → ∃ s, Projects r a s ∧ Projects r b s

/-- Take the left representative at a passive choice. Only use the
result after checking formation and agreement. -/
def view (r : Nat) : Global → Endpoint
  | .done => .done
  | .var i => .var i
  | .loop g => if r ∈ roles g then .loop (view r g) else .done
  | .msg p q u g => message p q r u (view r g)
  | .choice p q _ _ a b => branch p q r (view r a) (view r b)

variable {r n p q : Nat} {g : Global} {s : Endpoint} {formed : Formation}

theorem Projects.unique (h : Projects r g s) : view r g = s := by
  induction h with
  | done | var => rfl
  | msg _ ih => simp only [view, ih]
  | choice _ _ _ ha hb => simp only [view, ha, hb]
  | loop hr _ _ ih => simp [view, hr, ih]
  | skip hr => simp [view, hr]

/-- If the role occurs in a projected body, every free recurrence is
guarded locally. An occurrence on the right of a hidden choice suffices
because both alternatives project to exactly the same endpoint. -/
theorem Projects.guarded (h : Projects r g s) (active : r ∈ roles g) (i : Nat) :
    s.guarded i = true := by
  induction h generalizing i with
  | done | var => simp [roles] at active
  | loop hr _ _ ih => exact ih hr (i+1)
  | skip _ => rfl
  | msg _ ih =>
    unfold message
    split
    · rfl
    split
    · rfl
    rename_i hp hq
    exact ih (by simpa [roles, hp, hq] using active) i
  | choice _ _ same ha hb =>
    unfold branch
    split
    · rfl
    split
    · rfl
    rename_i hp hq
    simp [roles, hp, hq] at active
    exact active.elim (fun hl => ha hl i) (fun hr => by rw [same hp hq]; exact hb hr i)

/-- Projection completeness at any binder depth, including roles absent
from the support. The local guard is derived at each recursive binder. -/
theorem complete (wf : Well formed n g) (r : Nat) :
    Projects r g (view r g) ∧ Local formed n (view r g) := by
  induction g generalizing n with
  | done => exact ⟨.done, trivial⟩
  | var => exact ⟨.var, wf⟩
  | loop g ih =>
    obtain ⟨h,localBody⟩ := ih wf.1
    rw [view]
    split
    · rename_i hr
      exact ⟨.loop hr h (h.guarded hr 0),localBody,h.guarded hr 0⟩
    · rename_i hr
      exact ⟨.skip hr,trivial⟩
  | msg p q u g ih =>
    obtain ⟨h,l⟩ := ih wf.2.2
    refine ⟨.msg h, ?_⟩
    simp only [view, message]
    split
    · exact ⟨wf.2.1,l⟩
    split
    · exact ⟨wf.2.1,l⟩
    exact l
  | choice p q l k a b ia ib =>
    obtain ⟨ha,la⟩ := ia wf.2.2.1
    obtain ⟨hb,lb⟩ := ib wf.2.2.2.1
    refine ⟨.choice ha hb ?_,?_⟩
    · intro hp hq
      obtain ⟨_,x,y⟩ := wf.2.2.2.2 r hp hq
      exact x.unique.trans y.unique.symm
    simp only [view, branch]
    split
    · exact ⟨la,lb⟩
    split
    · exact ⟨la,lb⟩
    exact la

private theorem outside {x y : Nat} (hx : x ∉ roles g) (hy : y ∉ roles g) :
    view x g = view y g := by
  induction g with
  | done | var => rfl
  | loop g ih => simp [roles] at hx hy; simp [view,hx,hy]
  | msg p q u g ih =>
    simp [roles] at hx hy
    simp [view, message, hx.1, hx.2.1, hy.1, hy.2.1, ih hx.2.2 hy.2.2]
  | choice p q l k a b ia ib =>
    simp [roles] at hx hy
    simp [view, branch, hx.1, hx.2.1, hy.1, hy.2.1, ia hx.2.2.1 hy.2.2.1]

private def fresh : List Nat → Nat
  | [] => 0
  | x :: xs => max (x+1) (fresh xs)

private theorem fresh_out (xs : List Nat) : fresh xs ∉ xs := by
  have bound : ∀ x ∈ xs, x < fresh xs := by
    induction xs with
    | nil => simp
    | cons y ys ih =>
      intro x h
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih x h) (Nat.le_max_right _ _)
  exact fun h => Nat.lt_irrefl _ (bound _ h)

/-- The side condition quantifies over all other roles. Outside the
finite support one fresh name represents all remaining projections. -/
def agree (p q : Nat) (a b : Global) : Bool :=
  let xs := p :: q :: (roles a ++ roles b)
  (fresh xs :: xs).all fun r => r == p || r == q || decide (view r a = view r b)

theorem agree_iff {a b : Global} :
    agree p q a b = true ↔ ∀ r, r ≠ p → r ≠ q → view r a = view r b := by
  let xs := p :: q :: (roles a ++ roles b)
  simp only [agree,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h r hp hq
    by_cases hr : r ∈ xs
    · exact (h r (List.mem_cons_of_mem _ hr)).resolve_left (by simp [hp,hq])
    have hf : fresh xs ∉ xs := fresh_out xs
    have outsideSupport {x : Nat} (hx : x ∉ xs) :
        x ≠ p ∧ x ≠ q ∧ x ∉ roles a ∧ x ∉ roles b := by simpa [xs] using hx
    obtain ⟨fp,fq,fa,fb⟩ := outsideSupport hf
    obtain ⟨_,_,ra,rb⟩ := outsideSupport hr
    have same := (h (fresh xs) (List.mem_cons_self ..)).resolve_left (by simp [fp,fq])
    exact (outside ra fa).trans (same.trans (outside fb rb))
  · intro h r _
    by_cases hp : r = p
    · exact .inl (.inl hp)
    by_cases hq : r = q
    · exact .inl (.inr hq)
    exact .inr (h r hp hq)

def check (formed : Formation) (n : Nat) : Global → Bool
  | .done => true
  | .var i => decide (i < n)
  | .loop g => check formed (n+1) g && g.guarded 0
  | .msg p q u g => (p != q) && formed u && check formed n g
  | .choice p q l k a b =>
    (p != q) && (l != k) && check formed n a && check formed n b && agree p q a b

theorem check_iff : check formed n g = true ↔ Well formed n g := by
  induction g generalizing n with
  | done | var => simp [check,Well]
  | loop g ih => simp [check,Well,ih]
  | msg p q u g ih => simp [check,Well,ih,and_assoc]
  | choice p q l k a b ia ib =>
    simp only [check,Well,Bool.and_eq_true,bne_iff_ne,ia,ib,agree_iff,and_assoc]
    constructor
    · rintro ⟨hp,hl,ha,hb,h⟩
      refine ⟨hp,hl,ha,hb,fun r rp rq => ⟨view r a,(complete ha r).1,?_⟩⟩
      rw [h r rp rq]
      exact (complete hb r).1
    · rintro ⟨hp,hl,ha,hb,h⟩
      refine ⟨hp,hl,ha,hb,?_⟩
      intro r rp rq
      obtain ⟨_,x,y⟩ := h r rp rq
      exact x.unique.trans y.unique.symm

def project (formed : Formation) (r : Nat) (g : Global) : Option Endpoint :=
  if check formed 0 g then some (view r g) else none

theorem project_iff : project formed r g = some s ↔
    Well formed 0 g ∧ Projects r g s ∧ Local formed 0 s := by
  unfold project
  split
  · rename_i ok
    have wf := check_iff.mp ok
    obtain ⟨h,l⟩ := complete wf r
    constructor
    · rintro e
      cases Option.some.inj e
      exact ⟨wf,h,l⟩
    · exact fun e => congrArg some e.2.1.unique
  · rename_i bad
    simp [mt check_iff.mpr bad]

def dual : Endpoint → Endpoint
  | .done => .done
  | .var i => .var i
  | .loop s => .loop (dual s)
  | .msg d u s => .msg d.dual u (dual s)
  | .choice d s t => .choice d.dual (dual s) (dual t)

@[simp] theorem dual_twice (s : Endpoint) : dual (dual s) = s := by
  induction s with
  | done | var => rfl
  | loop s ih => simp [dual,ih]
  | msg d _ _ ih => cases d <;> simp [dual,Side.dual,ih]
  | choice d _ _ ia ib => cases d <;> simp [dual,Side.dual,ia,ib]

/-- Every action of a binary choreography is between the two named roles.
The sender can change at any depth or in either arm. -/
def Binary (p q : Nat) : Global → Prop
  | .done | .var _ => True
  | .loop g => Binary p q g
  | .msg x y _ g => ((x = p ∧ y = q) ∨ (x = q ∧ y = p)) ∧ Binary p q g
  | .choice x y _ _ a b =>
    ((x = p ∧ y = q) ∨ (x = q ∧ y = p)) ∧ Binary p q a ∧ Binary p q b

private theorem together (h : Binary p q g) : p ∈ roles g ↔ q ∈ roles g := by
  induction g with
  | done | var => simp [roles]
  | loop _ ih => exact ih h
  | msg | choice => rcases h.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [roles]

theorem binary_view (distinct : p ≠ q) (h : Binary p q g) :
    view q g = dual (view p g) := by
  induction g with
  | done | var => rfl
  | loop g ih =>
    have hb : Binary p q g := h
    simp only [view, together hb]
    split <;> simp [dual,ih hb]
  | msg x y u g ih =>
    have h' := ih h.2
    rcases h.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [view,message,dual,Side.dual,distinct,Ne.symm distinct,h']
  | choice x y l k a b ia ib =>
    have ha := ia h.2.1
    have hb := ib h.2.2
    rcases h.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [view,branch,dual,Side.dual,distinct,Ne.symm distinct,ha,hb]

theorem binary (distinct : p ≠ q) (h : Binary p q g) (wf : Well formed 0 g) :
    ∃ s, project formed p g = some s ∧ project formed q g = some (dual s) := by
  exact ⟨view p g, by simp [project,check_iff,wf],
    by simp [project,check_iff,wf,binary_view distinct h]⟩

/-- Lower the finite Boolean fragment into the peer calculus. A payload
has a single continuation for both data values. A choice can have two. -/
def peer (boolId : Nat) : Endpoint → Option SessionPeer.Protocol
  | .done => some .endp
  | .var _ | .loop _ => none
  | .msg side u s => if u = boolId then
      (peer boolId s).map fun k => .node side .data k k
    else none
  | .choice side s t => do
    let yes ← peer boolId s
    let no ← peer boolId t
    return .node side .label yes no

theorem peer_dual (u : Nat) (s : Endpoint) :
    peer u (dual s) = SessionPeer.opposite (peer u s) := by
  induction s with
  | done | var | loop => rfl
  | msg d v s ih =>
    by_cases hv : v = u <;> cases e : peer u s <;>
      simp [dual,peer,hv,ih,SessionPeer.opposite,e,SessionPeer.Protocol.dual]
  | choice d a b ia ib =>
    cases ea : peer u a <;> cases eb : peer u b <;>
      simp [dual,peer,ia,ib,SessionPeer.opposite,ea,eb,SessionPeer.Protocol.dual]

/-- Finite peers admitted at the two independently projected endpoints
can complete the same session. Fits alone also admits absent endpoints,
so require an actual lowering of the first projection. -/
theorem pair_progress {u : Nat} {t : Endpoint} {start : SessionPeer.Protocol}
    {x : SessionTrace.Behavior A} {y : SessionTrace.Behavior B}
    (distinct : p ≠ q) (h : Binary p q g)
    (hp : project formed p g = some s) (hq : project formed q g = some t)
    (live : peer u s = some start)
    (hx : SessionPeer.Fits x (some start) none) (hy : SessionPeer.Fits y (peer u t) none) :
    ∃ w a b, SessionTrace.Joint x y w a b := by
  have wf := (project_iff.mp hp).1
  obtain ⟨a,ha,hb⟩ := binary distinct h wf
  have same := Option.some.inj (ha.symm.trans hp)
  have other := Option.some.inj (hb.symm.trans hq)
  rw [← other,same,peer_dual,live] at hy
  exact SessionPeer.pair_progress hx hy

/-- The final local check in EP-WF follows from the global premises. -/
theorem projectable_iff :
    check formed 0 g = true ↔
    Well formed 0 g ∧ ∀ r ∈ roles g, ∃ s, Projects r g s ∧ Local formed 0 s := by
  exact ⟨fun h => ⟨check_iff.mp h,fun r _ => ⟨_,complete (check_iff.mp h) r⟩⟩,
    fun h => check_iff.mpr h.1⟩

section Examples
private def payload (u : Nat) := u == 0

private def matchLoop : Global := .loop (.msg 0 1 0 (.msg 1 0 0 (.var 0)))

theorem match_endpoints :
    project payload 0 matchLoop = some (.loop (.msg .send 0 (.msg .recv 0 (.var 0)))) ∧
    project payload 1 matchLoop = some (.loop (.msg .recv 0 (.msg .send 0 (.var 0)))) ∧
    project payload 2 matchLoop = some .done := by decide +kernel

/-- Testing only the two named roles misses disagreement at every fresh
role between a free recurrence in the body and termination. -/
theorem hidden_recurrence :
    check payload 0 (.loop (.choice 0 1 2 3 (.var 0) .done)) = false ∧
    check payload 0 (.loop (.choice 0 1 2 3 (.var 0) (.var 0))) = true ∧
    check payload 0 (.msg 0 1 0 (.loop (.var 0))) = false := by decide +kernel

/-- The projection checks the shape of the third role's session. The
next sender need not be recoverable from that shape. -/
theorem passive_receiver :
    project payload 2 (.choice 0 1 0 1 (.msg 0 2 0 .done) (.msg 1 2 0 .done))
      = some (.msg .recv 0 .done) ∧
    project payload 2 (.choice 0 1 0 1 (.msg 0 2 0 .done) (.msg 2 1 0 .done))
      = none := by decide +kernel

end Examples
end Koto.GlobalSession
