import Proof.Audit

/-! Two players see the same choice. Their largest local costs can
    coincide, or a route can make the two peaks mutually exclusive.
    Work in the existing asynchronous product, including router-only steps. -/
namespace Koto.Observation.Broadcast
open Inspection

variable {X U C A B E : Type} {S : Machine X A} {P : Machine U B}
  {r : Router C A B E} {x x' : X} {u u' : U} {c d : C}
  {as : List A} {bs : List B} {es : List E} {i j n k : Nat}

/-- What lengths of silent work can still occur after this history?
    Zero records admission of the history itself. -/
def profile (S : Machine X A) (x : X) (as : List A) (n : Nat) :=
  ∃ y z, Cut S x as y ∧ Delay S y n z

inductive Routed (r : Router C A B E) (c : C) :
    List E → List A → List B → C → Prop where
  | start : Routed r c [] [] [] c
  | step {es : List E} {as : List A} {bs : List B} {d : C} : Routed r c es as bs d → r d a b e f →
      Routed r c (es ++ [e]) (as ++ a.toList) (bs ++ b.toList) f

private theorem project (cut : Cut (parallel r S P) (x,u,c) es w) :
    ∃ as bs, Routed r c es as bs w.2.2 ∧ Cut S x as w.1 ∧ Cut P u bs w.2.1 := by
  induction cut with
  | start => exact ⟨_,_,.start,.start,.start⟩
  | silent _ step ih =>
    obtain ⟨as,bs,route,a,b⟩ := ih
    rcases step with ⟨s,e⟩ | ⟨s,e,f⟩
    · rw [← e]
      exact ⟨_,_,route,a.silent s,b⟩
    · rw [← e,← f]
      exact ⟨_,_,route,a,b.silent s⟩
  | event _ step ih =>
    obtain ⟨as,bs,route,a,b⟩ := ih
    obtain ⟨l,m,move,left,right⟩ := step
    refine ⟨_,_,route.step move,?_,?_⟩
    · cases l with
      | none => simp only [Optional] at left; rw [← left]; simpa using a
      | some => exact a.event left
    · cases m with
      | none => simp only [Optional] at right; rw [← right]; simpa using b
      | some => exact b.event right

private theorem pair_delay (a : Delay S x i x') (b : Delay P u j u') :
    Delay (parallel r S P) (x,u,c) (i+j) (x',u',c) := by
  induction a with
  | nil =>
    rw [Nat.zero_add]
    induction b with
    | nil => exact .nil
    | cons step _ ih => refine .cons ?_ ih; exact .inr ⟨step,rfl,rfl⟩
  | cons step _ ih =>
    rw [Nat.succ_add]
    refine .cons ?_ ih
    exact .inl ⟨step,rfl⟩

private theorem unpair_delay (run : Delay (parallel r S P) w n v) :
    ∃ i j, n = i+j ∧ Delay S w.1 i v.1 ∧ Delay P w.2.1 j v.2.1 := by
  induction run with
  | nil => exact ⟨0,0,rfl,.nil,.nil⟩
  | cons step _ ih =>
    obtain ⟨i,j,rfl,a,b⟩ := ih
    rcases step with ⟨s,e⟩ | ⟨s,e,_⟩
    · rw [e]
      exact ⟨i+1,j,by omega,.cons s a,b⟩
    · rw [e]
      exact ⟨i,j+1,rfl,a,.cons s b⟩

private theorem idle (cut : Cut S x [] x') : Later S x x' := by
  generalize eq : ([] : List A) = xs at cut
  induction cut with
  | start => exact ⟨0,.nil⟩
  | silent _ step ih => exact (ih eq).trans ⟨1,.cons step .nil⟩
  | event => simp at eq

private theorem split_last {a : Option A} (cut : Cut S x (as ++ a.toList) x') :
    ∃ y z, Cut S x as y ∧ Optional S.act y a z ∧ Later S z x' := by
  cases a with
  | none => exact ⟨x',x',by simpa using cut,rfl,0,.nil⟩
  | some e =>
    generalize eq : as ++ (some e).toList = xs at cut
    induction cut with
    | start => simp at eq
    | silent _ step ih =>
      obtain ⟨_,_,pre,act,tail⟩ := ih eq
      exact ⟨_,_,pre,act,tail.trans ⟨1,.cons step .nil⟩⟩
    | event pre act =>
      simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨_,_,pre,act,0,.nil⟩

private theorem finish (cut : Cut (parallel r S P) (x,u,c) es (y,v,d))
    (a : Later S y x') (b : Later P v u') :
    Cut (parallel r S P) (x,u,c) es (x',u',d) := by
  have append {w w' m} (p : Cut (parallel r S P) (x,u,c) es w)
      (q : Delay (parallel r S P) w m w') :
      Cut (parallel r S P) (x,u,c) es w' := by
    induction q with
    | nil => exact p
    | cons step _ ih => exact ih (p.silent step)
  obtain ⟨_,l⟩ := a
  obtain ⟨_,m⟩ := b
  exact append cut (pair_delay l m)

private theorem pair_cut (route : Routed r c es as bs d)
    (a : Cut S x as x') (b : Cut P u bs u') :
    Cut (parallel r S P) (x,u,c) es (x',u',d) := by
  induction route generalizing x' u' with
  | start => exact finish .start (idle a) (idle b)
  | step _ move ih =>
    obtain ⟨_,_,left,one,rest⟩ := split_last a
    obtain ⟨_,_,right,two,tail⟩ := split_last b
    exact finish ((ih left right).event ⟨_,_,move,one,two⟩) rest tail

theorem profile_iff :
    profile (parallel r S P) (x,u,c) es n ↔
      ∃ as bs d i j, Routed r c es as bs d ∧
        profile S x as i ∧ profile P u bs j ∧ n = i+j := by
  constructor
  · rintro ⟨_,_,cut,run⟩
    obtain ⟨_,_,route,a,b⟩ := project cut
    obtain ⟨_,_,sum,left,right⟩ := unpair_delay run
    exact ⟨_,_,_,_,_,route,⟨_,_,a,left⟩,⟨_,_,b,right⟩,sum⟩
  · rintro ⟨_,_,_,_,_,route,⟨_,_,a,l⟩,⟨_,_,b,m⟩,rfl⟩
    exact ⟨_,_,pair_cut route a b,pair_delay l m⟩

variable {Y V : Type} {T : Action Y A} {Q : Action V B}
  {R : X → Y → Nat → Prop} {L : U → V → Nat → Prop}
  {y : Y} {v : V} {l m : Nat}

/-- At a lower budget the relation and ranks can change while the
    implementation and initial worker state stay fixed. -/
def Fits (S : Machine X A) (x : X) (T : Action Y A) (y : Y) (k : Nat) :=
  ∃ (W : X → Y → Nat → Prop) (n : Nat), Ranked S T W k ∧ W x y n

theorem fit_iff (sim : Ranked S T R l) (start : R x y n) (det : Deterministic T) :
    Fits S x T y k ↔ ∀ as i, profile S x as i → i ≤ k := by
  constructor
  · rintro ⟨_,_,law,init⟩ _ _ ⟨_,_,cut,p⟩
    exact (law.local_tests det init).bound cut p
  · intro bound
    obtain ⟨f,atStart,code⟩ := sim.coding det start
    have tests : Local S x k :=
      ⟨fun cut delay => bound _ _ ⟨_,_,cut,delay⟩,(sim.local_tests det start).uniform⟩
    obtain ⟨i,law,init⟩ := code.realize det tests
    rw [atStart] at init
    exact ⟨_,i,law,init⟩

theorem joined_iff (left : Ranked S T R l) (right : Ranked P Q L m)
    (a : R x y i) (b : L u v j) (det : Deterministic (join r T Q)) :
    Fits (parallel r S P) (x,u,c) (join r T Q) (y,v,c) k ↔
      ∀ {es as bs d n t}, Routed r c es as bs d →
        profile S x as n → profile P u bs t → n + t ≤ k := by
  have init : product R L (x,u,c) (y,v,c) (i+j) := ⟨rfl,i,j,rfl,a,b⟩
  rw [fit_iff (left.parallel right r) init det]
  constructor
  · intro bound es as bs d n t routed h g
    exact bound es _ (profile_iff.mpr ⟨_,_,_,_,_,routed,h,g,rfl⟩)
  · intro test es n p
    obtain ⟨_,_,_,_,_,routed,h,g,rfl⟩ := profile_iff.mp p
    exact test routed h g

#koto_audit profile_iff
#koto_audit fit_iff
#koto_audit joined_iff

/-! A broadcast selects the player who performs the next update.
    Both must be ready for the next decision. A router tick leaves
    both residuals alone. Each number is a count of internal steps. -/

def player (cost : Bool → Nat) : Machine Nat Bool where
  silent x y := x = y + 1
  act x b y := x = 0 ∧ y = cost b

def dispatch : Action Unit Bool := fun _ _ _ => True

def sync : Router Unit Bool Bool (Option Bool) :=
  fun _ a b event _ => a = event ∧ b = event

def cap (cost : Bool → Nat) := max (cost false) (cost true)

def pending (cost : Bool → Nat) (x : Nat) (_ : Unit) (n : Nat) :=
  x = n ∧ n ≤ cap cost

private theorem player_ranked (cost : Bool → Nat) :
    Ranked (player cost) dispatch (pending cost) (cap cost) where
  bound h := h.2
  decrease := by
    rintro x _ n u ⟨rfl,le⟩ h
    change x = u + 1 at h
    exact ⟨u,by omega,rfl,by omega⟩
  progress := by
    rintro _ _ n ⟨rfl,_⟩
    exact ⟨n,rfl⟩
  forward := by
    rintro _ _ _ b _ _ ⟨_,rfl⟩
    exact ⟨(),_,trivial,rfl,by cases b <;> unfold cap <;> omega⟩
  backward := by
    rintro _ _ b _ ⟨rfl,_⟩ _
    exact ⟨cost b,_,⟨rfl,rfl⟩,rfl,by cases b <;> unfold cap <;> omega⟩

private theorem start (cost : Bool → Nat) : pending cost 0 () 0 := ⟨rfl,Nat.zero_le _⟩

private theorem current {as : List Bool} {cost : Bool → Nat} (h : profile (player cost) 0 as n) :
    n ≤ ((as.getLast?).map cost).getD 0 := by
  obtain ⟨u,v,cut,run⟩ := h
  have bound : u ≤ ((as.getLast?).map cost).getD 0 := by
    clear run v
    induction cut with
    | start => exact Nat.le_refl _
    | @silent _ x y _ step ih =>
      change x = y + 1 at step
      omega
    | event _ step =>
      obtain ⟨_,rfl⟩ := step
      simp
  apply Nat.le_trans _ bound
  clear cut bound
  induction run with
  | nil => exact Nat.zero_le _
  | @cons x y _ _ step _ ih =>
    change x = y+1 at step
    omega

private theorem full (cost : Bool → Nat) (b : Bool) :
    profile (player cost) 0 [b] (cost b) := by
  have drain (q : Nat) : Delay (player cost) q q 0 := by
    induction q with
    | zero => exact .nil
    | succ q ih => refine .cons ?_ ih; rfl
  exact ⟨_,_,Cut.start.event (e := b) ⟨rfl,rfl⟩,drain _⟩

private theorem equal_inputs {es : List (Option Bool)} {l r : List Bool} (h : Routed sync () es l r z) : l = r := by
  induction h with
  | start => rfl
  | step _ move ih =>
    obtain ⟨rfl,rfl⟩ := move
    rw [ih]

theorem shared_iff (a b : Bool → Nat) :
    Fits (parallel sync (player a) (player b)) (0,0,())
      (join sync dispatch dispatch) ((),(),()) k ↔ ∀ bit, a bit + b bit ≤ k := by
  have det : Deterministic (join sync dispatch dispatch) :=
    fun _ _ _ _ _ _ => Subsingleton.elim _ _
  rw [joined_iff (player_ranked a) (player_ranked b) (start a) (start b) det]
  constructor
  · intro h bit
    have route : Routed sync () [some bit,none] [bit] [bit] () :=
      ((Routed.start.step (a := some bit) (b := some bit) (e := some bit)
        (f := ()) ⟨rfl,rfl⟩).step (a := none) (b := none) (e := none) ⟨rfl,rfl⟩)
    exact h route (full a bit) (full b bit)
  · intro h es l r z i j route lcost rcost
    cases equal_inputs route
    have left := current lcost
    have right := current rcost
    cases eq : l.getLast? with
    | none => simp [eq] at left right; omega
    | some bit => simp [eq] at left right; exact Nat.le_trans (Nat.add_le_add left right) (h bit)

theorem one_winner (a b : Nat) :
    Fits (parallel sync (player (fun picked => if picked then a else 0))
        (player (fun picked => if picked then 0 else b))) (0,0,())
      (join sync dispatch dispatch) ((),(),()) k ↔ max a b ≤ k := by
  rw [shared_iff]
  simp [Bool.forall_bool]
  omega

theorem both_win (a b : Nat) :
    Fits (parallel sync (player (fun picked => if picked then a else 0))
        (player (fun picked => if picked then b else 0))) (0,0,())
      (join sync dispatch dispatch) ((),(),()) k ↔ a+b ≤ k := by
  rw [shared_iff]
  simp [Bool.forall_bool]

#koto_audit shared_iff
#koto_audit one_winner
#koto_audit both_win

/-! A context measuring only a budget can test one entry of the profile.
    It routes a chosen word to the endpoint and then starts a countdown
    at the partner. No test reads a rank or a hidden instruction. -/

inductive trial : Router (List A) A Bool (Option A) where
  | feed : trial (a :: w) (some a) none (some a) w
  | mark : trial [] none (some true) none []

private theorem deterministic_trial (det : Deterministic T) :
    Deterministic (join trial T dispatch) := by
  rintro ⟨p,⟨⟩,c⟩ e ⟨q,⟨⟩,d⟩ ⟨s,⟨⟩,f⟩ ⟨l,b,h,t,_⟩ ⟨m,g,j,u,_⟩
  change trial c l b e d at h
  change trial c m g e f at j
  cases h <;> cases j
  · have : q = s := det t u
    rw [this]
  · exact congrArg (fun z => (z,(),[])) ((show p = q from t).symm.trans u)

private theorem sampled {c d : List A} {es : List (Option A)} {bs : List Bool}
    (route : Routed trial c es as bs d) :
    c = as ++ d ∧ (bs = [] ∨ d = []) := by
  induction route with
  | start => exact ⟨rfl,.inl rfl⟩
  | step _ h ih =>
    cases h with
    | feed =>
      obtain ⟨eq,idle | impossible⟩ := ih
      · exact ⟨by simpa using eq,.inl (by simpa using idle)⟩
      · contradiction
    | mark => exact ⟨by simpa using ih.1,.inr rfl⟩

private theorem sample (w : List A) :
    ∃ es, Routed trial w es w [true] [] := by
  have drain {as es rest} (pre : Routed trial w es as [] rest) :
      ∃ events, Routed trial w events (as ++ rest) [true] [] := by
    induction rest generalizing as es with
    | nil =>
      exact ⟨_,pre.step .mark⟩
    | cons a rest ih =>
      obtain ⟨events,h⟩ := ih (pre.step .feed)
      exact ⟨events,by simpa using h⟩
  exact drain .start

private theorem shorter (p : profile S x as i) (le : n ≤ i) :
    profile S x as n := by
  obtain ⟨_,_,cut,run⟩ := p
  have takeSteps {a b : X} {m} (delay : Delay S a m b) (h : n ≤ m) :
      ∃ z, Delay S a n z := by
    clear le
    induction n generalizing a m with
    | zero => exact ⟨_,.nil⟩
    | succ n ih =>
      cases delay with
      | nil => omega
      | cons step rest =>
        obtain ⟨_,tail⟩ := ih rest (by omega)
        exact ⟨_,.cons step tail⟩
  obtain ⟨_,tail⟩ := takeSteps run le
  exact ⟨_,_,cut,tail⟩

theorem trial_iff (sim : Ranked S T R l) (init : R x y i) (det : Deterministic T)
    (ceiling : l ≤ k) (w : List A) (n : Nat) :
    Fits (parallel trial S (player (fun _ => k+1))) (x,0,w)
      (join trial T dispatch) (y,(),w) (k+n) ↔ ¬ profile S x w n := by
  rw [joined_iff sim (player_ranked _) init (start _) (deterministic_trial det)]
  constructor
  · intro law p
    obtain ⟨_,route⟩ := sample w
    have := law route p (full (fun _ => k+1) true)
    omega
  · intro no es a b d u v route left right
    have cost := current right
    obtain ⟨eq,idle | done⟩ := sampled route
    · have bound := (fit_iff (k := l) sim init det).mp ⟨_,_,sim,init⟩ a u left
      simp [idle] at cost
      omega
    · have addr : w = a := by simpa [done] using eq
      have lt : u < n := Nat.lt_of_not_le (fun le => no (addr.symm ▸ shorter left le))
      cases last : b.getLast? <;> simp [last] at cost <;> omega

#koto_audit trial_iff


variable {X' Y' : Type} {S' : Machine X' A} {T' : Action Y' A}
  {R' : X' → Y' → Nat → Prop} {x'₀ : X'} {y'₀ : Y'}

/-- A client may choose its own ranked implementation, visible alphabet,
    stateful router and ceiling. The two joint dispatches must be deterministic. -/
def SameBudgets (S : Machine X A) (x : X) (T : Action Y A) (y : Y)
    (S' : Machine X' A) (w : X') (T' : Action Y' A) (z : Y') :=
  ∀ {C B E U V : Type} (r : Router C A B E) (c : C)
    {P : Machine U B} {u : U} {Q : Action V B} {v : V} {m : Nat},
    Fits P u Q v m → Deterministic (join r T Q) → Deterministic (join r T' Q) →
    ∀ k, Fits (parallel r S P) (x,u,c) (join r T Q) (y,v,c) k ↔
      Fits (parallel r S' P) (w,u,c) (join r T' Q) (z,v,c) k

theorem same_budgets_iff (impl : Ranked S T R l) (a : R x y i) (det : Deterministic T)
    (impl' : Ranked S' T' R' m) (b : R' x'₀ y'₀ j) (det' : Deterministic T') :
    SameBudgets S x T y S' x'₀ T' y'₀ ↔ ∀ w n, profile S x w n ↔ profile S' x'₀ w n := by
  constructor
  · intro eq w n
    let cost := fun (_ : Bool) => max l m + 1
    have partner : Fits (player cost) 0 dispatch () (cap cost) :=
      ⟨_,_,player_ranked cost,start cost⟩
    have both := eq trial w partner (deterministic_trial det) (deterministic_trial det')
      (max l m+n)
    have iff := (trial_iff impl a det (Nat.le_max_left l m) w n).symm.trans
      (both.trans (trial_iff impl' b det' (Nat.le_max_right l m) w n))
    exact ⟨fun h => Classical.byContradiction (fun g => iff.mpr g h),
      fun h => Classical.byContradiction (fun g => iff.mp g h)⟩
  · rintro eq C B E U V router c D u F v count ⟨_,_,sim,init⟩ d d' k
    rw [joined_iff impl sim a init d,joined_iff impl' sim b init d']
    constructor
    · exact fun p _ _ _ _ _ _ path left right => p path ((eq _ _).mpr left) right
    · exact fun p _ _ _ _ _ _ path left right => p path ((eq _ _).mp left) right

#koto_audit same_budgets_iff

end Koto.Observation.Broadcast
