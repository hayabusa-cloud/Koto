import Proof.RecursiveKernel

/-! A local condition for exchanging two continuations. A successful
    history of the first computation may include a suspension, a retry,
    or an owner event even after the value has become available. -/
namespace Koto.Kernel.Relational.Sequencing

open RecursiveRelation

variable {V U W B : Type} {P : Program V} {g : Gate V W}
  {loans : Lifetime.Loans} {x x' : Node V W} {y y' : Node U W}

def attach (k : Term V) (x : Node V W) : Node V W :=
  {x with focus := match x.focus with
    | .active p => .active (.bind p k)
    | .parked o v ks => .parked o v (.bind k :: ks)}

def ready (P : Program V) (x : Node V W) : Option V :=
  match x.focus with
  | .active p => match inspect P p with
    | .done a => some a
    | _ => none
  | .parked .. => none

def enter (k : Term V) (x : Node V W) (v : V) : Node V W :=
  ⟨.active (k.sub (single v)),x.time,x.host⟩

def cut (P : Program V) (x : Node V W) (a : Label V W) : Option V :=
  match a with
  | .silent => ready P x
  | _ => none

theorem transport (k : Term V) (x : Node V W) (a : Label V W) :
    advance P g loans (attach k x) a =
      match cut P x a with
      | some v => some (enter k x v)
      | none => (advance P g loans x a).map (attach k) := by
  obtain ⟨f,t,h⟩ := x
  cases a with
  | io e =>
    cases e with
    | host e => simp [cut,advance,attach,Option.map_map,Function.comp_def]
    | poll a r =>
      cases f with
      | parked => rfl
      | active p =>
        cases obs : inspect P p <;> try simp [cut,attach,advance,inspect,obs,guard]
        split
        · cases Installed.observe loans h (.poll a r) <;> simp [deliver,plug,apply_ite]
          split <;> rfl
        · rfl
  | silent | save =>
    cases f with
    | parked => rfl
    | active p => cases obs : inspect P p <;> simp [cut,ready,enter,attach,advance,inspect,obs]
  | resume token w v =>
    cases f with
    | active => rfl
    | parked =>
      obtain ⟨_,_,_|_⟩ := t
      · rfl
      · simp [cut,attach,advance,guard,plug]
        split <;> rfl

theorem hand (k : Term V) (h : ready P x = some v) :
    advance P g loans (attach k x) .silent = some (enter k x v) := by
  rw [transport,cut,h]

theorem keep (k : Term V) (ok : advance P g loans x a = some x') :
    advance P g loans (attach k x) a = some (attach k x') := by
  have idle : cut P x a = none := by
    cases a with
    | io | save | resume => rfl
    | silent =>
      obtain ⟨f,t,h⟩ := x
      cases f with
      | parked => rfl
      | active p =>
        cases obs : inspect P p <;> simp [cut,ready,advance,obs] at ok ⊢
  rw [transport,idle,ok]
  rfl

theorem keep_run (k : Term V) (ok : execute P g loans x ls = some x') :
    execute P g loans (attach k x) ls = some (attach k x') := by
  induction ls generalizing x with
  | nil =>
    simp [execute] at ok
    rw [ok,execute]
  | cons a ls ih =>
    rw [execute,Option.bind_eq_some_iff] at ok
    obtain ⟨m,step,tail⟩ := ok
    rw [execute,keep k step]
    exact ih tail

private def mask (o : Observation B) : Observation B :=
  match o with
  | .returned _ => .computing
  | a => a

private theorem masked (P : Program V) (l : V → B) (k : Term V) (x : Node V W) :
    read P l (attach k x) = (mask (read P l x).1,(read P l x).2) := by
  obtain ⟨f,t,h⟩ := x
  cases f with
  | parked => rfl
  | active p => cases obs : inspect P p <;> simp [read,attach,inspect,obs,mask]

private def returned : Observation B → Bool
  | .returned _ => true
  | _ => false

private theorem detects (P : Program V) (l : V → B) (x : Node V W) :
    (ready P x).isSome = returned (read P l x).1 := by
  obtain ⟨f,t,h⟩ := x
  cases f with
  | parked => rfl
  | active p => cases obs : inspect P p <;> simp [read,ready,obs,returned]

structure Comparison (V U W B : Type) where
  left : Program V
  right : Program U
  gateL : Gate V W
  gateR : Gate U W
  loans : Lifetime.Loans
  viewL : V → B
  viewR : U → B
  inputs : V → U → Prop

variable (s : Comparison V U W B)

abbrev Script := List (Command s.inputs W)

def test := experiment s.inputs s.left s.right s.gateL s.gateR s.loans s.viewL s.viewR

def Agree (n : Nat) (x : Node V W) (y : Node U W) :=
  (test s).related (n,some x,some y)

structure Reach (x : Node V W) (y : Node U W) (cs : Script s)
    (a : Node V W) (b : Node U W) : Prop where
  left : execute s.left s.gateL s.loans x (cs.map Command.left) = some a
  right : execute s.right s.gateR s.loans y (cs.map Command.right) = some b

def Post (n : Nat) (x : Node V W) (y : Node U W) (k : Term V) (j : Term U) :=
  ∀ (cs : Script s) a b v u, (test s).price cs ≤ n → Reach s x y cs a b →
    ready s.left a = some v → ready s.right b = some u →
    Agree s (n - (test s).price cs) (enter k a v) (enter j b u)

variable {s} {n : Nat} {k : Term V} {j : Term U} {cs : Script s}

private theorem match_iff {a : Option (Node V W)} {b : Option (Node U W)} :
    (test s).related (n,a,b) ↔ Match (Agree s n) a b := by
  cases a <;> cases b
  · refine iff_of_true ?_ .none
    apply (Test.exact _ _).mpr
    intro cs _
    rw [Test.refused]
    rfl
  · constructor
    · intro h
      have bad := (((test s).unfold _).mp h).1
      simp [Test.now] at bad
    · intro h; cases h
  · constructor
    · intro h
      have bad := (((test s).unfold _).mp h).1
      simp [Test.now] at bad
    · intro h; cases h
  · exact ⟨fun h => .both h,fun h => by cases h; assumption⟩

/-- A nonterminal poll is one of the successor tests. Matching its
    label alone cannot close the comparison. -/
theorem step_iff :
    Agree s n x y ↔ read s.left s.viewL x = read s.right s.viewR y ∧
      ∀ c : Command s.inputs W, c.charge ≤ n →
        Match (Agree s (n-c.charge)) (advance s.left s.gateL s.loans x c.left)
          (advance s.right s.gateR s.loans y c.right) := by
  rw [Agree, Test.unfold]
  constructor
  · rintro ⟨now,step⟩
    exact ⟨Option.some.inj now,fun c pay => match_iff.mp (step rfl c pay)⟩
  · rintro ⟨now,step⟩
    exact ⟨congrArg some now,fun _ c pay => match_iff.mpr (step c pay)⟩

theorem append_run (as bs : List (Label V W)) :
    execute P g loans x (as ++ bs) =
    (execute P g loans x as).bind fun a => execute P g loans a bs := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append,execute,execute]
    cases advance P g loans x a with
    | none => rfl
    | some => exact ih

private theorem price_append (as bs : Script s) :
    (test s).price (as ++ bs) = (test s).price as + (test s).price bs := by
  induction as with
  | nil => simp [Test.price]
  | cons c as ih => simp only [List.cons_append,Test.price,ih,Nat.add_assoc]

theorem Agree.after (same : Agree s n x y) (ok : Reach s x y cs x' y')
    (pay : (test s).price cs ≤ n) : Agree s (n - (test s).price cs) x' y' := by
  apply (bounded_iff _).mpr
  intro ds rest
  have budget : (test s).price (cs ++ ds) ≤ n := by
    change (test s).price ds ≤ n - (test s).price cs at rest
    rw [price_append]
    omega
  have h := (bounded_iff _).mp same (cs ++ ds) budget
  rw [List.map_append,List.map_append,append_run,append_run,ok.left,ok.right] at h
  exact h

theorem Agree.current (h : Agree s n x y) :
    read s.left s.viewL x = read s.right s.viewR y :=
  (step_iff.mp h).1

theorem necessary (h : Agree s n (attach k x) (attach j y)) :
    Post s n x y k j := by
  intro ds a b v u pay done av bu
  have linked : Reach s (attach k x) (attach j y) ds (attach k a) (attach j b) :=
    ⟨keep_run k done.left,keep_run j done.right⟩
  have atReturn := h.after linked pay
  let next : Command s.inputs W := ⟨.silent,.silent,.silent⟩
  have spend : Reach s (attach k a) (attach j b) [next] (enter k a v) (enter j b u) := by
    constructor
    · change (advance _ _ _ _ .silent).bind _ = _
      rw [hand k av]
      rfl
    · change (advance _ _ _ _ .silent).bind _ = _
      rw [hand j bu]
      rfl
  exact atReturn.after spend (Nat.zero_le _)

private theorem Post.next (h : Post s n x y k j) (c : Command s.inputs W)
    (pay : c.charge ≤ n)
    (a : advance s.left s.gateL s.loans x c.left = some x')
    (b : advance s.right s.gateR s.loans y c.right = some y') :
    Post s (n-c.charge) x' y' k j := by
  intro ds p q v u bill ok r t
  have both : Reach s x y (c::ds) p q := by
    constructor
    · rw [List.map_cons,execute,a]
      exact ok.left
    · rw [List.map_cons,execute,b]
      exact ok.right
  have bound : (test s).price (c::ds) ≤ n := by
    change c.charge + (test s).price ds ≤ n
    omega
  rw [Nat.sub_sub]
  exact h _ _ _ _ _ bound both r t

private theorem sync (h : Agree s n x y) (c : Command s.inputs W) :
    (cut s.left x c.left).isSome = (cut s.right y c.right).isSome := by
  obtain ⟨a,b,pair⟩ := c
  cases pair with
  | silent =>
    exact (detects s.left s.viewL x).trans
      ((congrArg (fun z => returned z.1) h.current).trans (detects s.right s.viewR y).symm)
  | _ => rfl

private theorem cut_ready {a : Label V W} (ok : cut P x a = some v) :
    ready P x = some v := by cases a <;> first | exact ok | contradiction

theorem sufficient (h : Agree s n x y) (post : Post s n x y k j) :
    Agree s n (attach k x) (attach j y) := by
  apply (bounded_iff _).mpr
  intro ds
  induction ds generalizing x y n with
  | nil =>
    intro _
    simp only [List.map_nil,execute,Option.map_some,masked,h.current]
  | cons c ds ih =>
    intro bound
    change c.charge + (test s).price ds ≤ n at bound
    have pay : c.charge ≤ n := by omega
    have same := sync h c
    rw [List.map_cons,List.map_cons,execute,execute,transport,transport]
    cases left : cut s.left x c.left <;> cases right : cut s.right y c.right <;>
      simp only [left,right,Option.isSome_none,Option.isSome_some] at same <;> try contradiction
    · have pair := (step_iff.mp h).2 c pay
      cases a : advance s.left s.gateL s.loans x c.left <;>
        cases b : advance s.right s.gateR s.loans y c.right <;>
        rw [a,b] at pair <;> cases pair
      · rfl
      · exact ih (n := n - c.charge) (by assumption) (post.next c pay a b)
          (show (test s).price ds ≤ n - c.charge by omega)
    · have linked := post [] x y _ _ (Nat.zero_le _) ⟨rfl,rfl⟩ (cut_ready left) (cut_ready right)
      exact (bounded_iff _).mp linked ds (show (test s).price ds ≤ n by omega)

/-- Precisely the returns reached by the same admitted history matter.
    Either continuation may be arbitrary away from those cuts. -/
theorem bind_iff (h : Agree s n x y) :
    Agree s n (attach k x) (attach j y) ↔ Post s n x y k j :=
  ⟨necessary,sufficient h⟩

end Koto.Kernel.Relational.Sequencing
