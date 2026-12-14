import Proof.PhaseRoutes
import Proof.RoleGrowthResumeTarget

/-! Least information at each site for every permitted continuation.
    The sender may examine the whole source residual. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Growth.Route
open Phase (Routes)
open Koto.UtilityBinding (Matches Extends)
open Resume (Supports canonical active_length separates slot_bound)

variable [DecidableEq Q] (r : Routes Q) (g : Growth (Fin n)) (name : Q → Fin n → String)

def size (x : Q) := (g.map (name x)).modulus

def retain := r.need (size g name)

def Ready (e : Term) (x : Q) (R : Q → String → Type)
    (send : Residual n e → M) : Prop :=
  ∀ y, r.Reach x y → Cycle.Adequate (name y) (R y) send

theorem required (x : Q) {R : Q → String → Type} (reply : ∀ y a, R y a)
    (send : Residual n g.program → M) :
    Ready r name g.program x R send ↔
    ∀ p q, send p = send q →
      p.word.length % retain r g name x = q.word.length % retain r g name x := by
  simp only [Ready,g.required _ (reply _),retain,r.same,size]
  exact ⟨fun h p q eq y reach => h y reach p q eq,fun h y reach p q eq => h p q eq y reach⟩

theorem silent (x : Q) (empty : g.period = []) : retain r g name x = 1 := by
  apply Nat.dvd_one.mp
  apply (r.divides ..).mpr
  intro y _
  simp [size,g.silent _ empty]

theorem budget (x : Q) {R : Q → String → Type} (reply : ∀ y a, R y a) (m : Nat) :
    (∃ send : Residual n g.program → Fin m, Ready r name g.program x R send) ↔
    ∃ k, alphabet (retain r g name x) = some k ∧ k ≤ m := by
  simp only [required r g name x reply]
  exact g.budget _ m (silent r g name x)

/-- Relate the computed fields to arbitrary encodings of the original
    term. Each future installation may choose its own reply types. -/
structure Contract (n : Nat) (e : Term) (r : Routes Q) (name : Q → Fin n → String)
    (d w : Q → Nat) : Prop where
  memory (x : Q) {M : Type} {R : Q → String → Type} (reply : ∀ y a, R y a)
      (send : Residual n e → M) :
    Ready r name e x R send ↔ ∀ p q, send p = send q →
      p.word.length % w x = q.word.length % w x
  capacity (x : Q) {R : Q → String → Type} (reply : ∀ y a, R y a) (m : Nat) :
    (∃ send : Residual n e → Fin m, Ready r name e x R send) ↔
    ∃ k, alphabet (w x) = some k ∧ k ≤ m
  localChecks : r.Compatible d w
  minimum (other : Q → Nat) : r.Compatible d other → ∀ x, w x ∣ other x
  transport (s : Q × Nat) (events : List (Routes.Event Q)) :
    r.run w (Routes.report w s) events =
      (r.run (fun _ => 0) s events).map (Routes.report w)

theorem checked (c : Certified s g) :
    Contract n s.raw r name (size g name) (retain r g name) := by
  rw [← c.source]
  have ok := r.compatible (size g name)
  exact ⟨fun x _ _ reply send => required r g name x reply send,
    fun x _ reply => budget r g name x reply,ok,fun _ => r.least _,
    ((r.compatible_iff _ _).mp ok).2⟩

/-- A single sequence of imports can be installed at every later site
    and every cut of the source. Only the callback table can change. -/
def Everywhere (e : Term) (x : Q) (count : Nat) (js : List Nat) :=
  ∀ y, r.Reach x y → ∀ p : Residual n e, ∃ t : UtilityBinding.Table, t.size = count ∧
    ∃ w, UtilityBinding.Matches t js w ∧ ∀ u b,
      (Cycle.requests p.remaining (name y)).cut u b ↔ b = .pending ∧ reads w u

omit [DecidableEq Q] in
theorem everywhere_iff (c : Certified s g) (x : Q) (count : Nat) (js : List Nat) :
    Everywhere r name s.raw x count js ↔
    ∀ y, r.Reach x y → (g.map (name y)).commutes ∧ Supports (g.map (name y)) count js := by
  constructor
  · intro all y reach
    have h := all y reach
    have comm : (g.map (name y)).commutes := by
      apply (Resume.possible ..).mp
      rw [← c.source] at h
      obtain ⟨_,_,w,_,trace⟩ := h (g.atRound 0)
      refine ⟨w,fun u => ?_⟩
      have seen := trace u .pending
      rw [g.live] at seen
      simpa [atRound,word] using seen
    exact ⟨comm,(Resume.supports_iff c _ comm ..).mpr h⟩
  · intro good y reach
    obtain ⟨comm,all⟩ := good y reach
    exact (Resume.supports_iff c _ comm ..).mp all

/-- Silence has one possible report and needs no code slots. -/
def calls (x : Q) := if g.period = [] then 0 else retain r g name x

theorem universal (c : Certified s g) (x : Q) (pos : 0 < retain r g name x) :
    Everywhere r name s.raw x (calls r g name x) (List.range (calls r g name x)) := by
  apply (everywhere_iff r g name c ..).mpr
  intro y reach
  have div := (r.divides (size g name) x (retain r g name x)).mp (Nat.dvd_refl _) y reach
  have comm : (g.map (name y)).commutes := by
    by_cases h : (g.map (name y)).commutes
    · exact h
    · simp [size,modulus,h] at div
      exact False.elim ((Nat.ne_of_gt pos) div)
  refine ⟨comm,canonical _ comm ?_⟩
  have silent : (g.map (name y)).period = [] ↔ g.period = [] := by simp [period,map]
  unfold Resume.LengthOK calls
  by_cases empty : g.period = []
  · simp [silent.mpr empty,empty]
  · rw [ite_eq_right (mt silent.mp empty),ite_eq_right empty]
    exact ⟨pos,div⟩

/-- The first complete repetition must distinguish every reachable
    phase. The table may depend on the entire source history. -/
theorem necessary (c : Certified s g) (x : Q) {count : Nat} {js : List Nat}
    (ok : Everywhere r name s.raw x count js) :
    0 < retain r g name x ∧ calls r g name x ≤ js.length ∧ calls r g name x ≤ count := by
  by_cases empty : g.period = []
  · simp [calls,empty,silent r g name x empty]
  have all := (everywhere_iff r g name c ..).mp ok
  have len (y) (reach : r.Reach x y) : 0 < js.length ∧ size g name y ∣ js.length :=
    active_length _ (all y reach).1 (by simpa [period,map] using empty) (all y reach).2
  have div : retain r g name x ∣ js.length := (r.divides ..).mpr fun y reach => (len y reach).2
  have nonempty := (len x .here).1
  have le := Nat.le_of_dvd nonempty div
  rw [calls,ite_eq_right empty]
  refine ⟨Nat.pos_of_ne_zero (fun h => ?_),le,slot_bound _ (all x .here).2 le ?_⟩
  · rw [h] at div
    obtain ⟨k,hk⟩ := div
    simp [hk] at nonempty
  · intro i j hi hj eq
    apply (r.same ..).mpr
    exact fun y reach => separates _ (all y reach).1 (all y reach).2 hi hj eq

theorem installs (c : Certified s g) (x : Q) (pos : 0 < retain r g name x)
    (path : r.Reach x y) (image : Resume.native "wasm" (calls r g name x) = .ok bytes)
    (phase : t < (g.map (name y)).modulus) :
    ∃ table, Resume.infer bytes (g.map (name y),t) = some table :=
  Resume.installs (((everywhere_iff r g name c ..).mp
    (universal r g name c x pos) y path).2) image phase

/-- A receiver with only the entry report can install the actual
    module after any path of moves and invoke it repeatedly with the selected table. -/
theorem decoded (c : Certified s g) (x y : Q)
    (finite : 0 < retain r g name x) (path : r.Reach x y)
    (image : UtilityBytes.read bytes = some (calls r g name x,List.range (calls r g name x))) :
    ∀ p : Residual n s.raw,
      let received := p.word.length % retain r g name x
      let phase := (received % retain r g name y) % size g name y
      ∃ table, Resume.infer bytes (g.map (name y),phase) = some table ∧
        ∀ k : Nat, ∃ w, Matches table (copies (List.range (calls r g name x)) k) w ∧
           (Cycle.requests p.remaining (name y)).cut w .pending ∧
           ∀ v, (∀ f : String → List String → List String,
             UtilityTarget.run f v [] = UtilityTarget.run f w []) →
             v = w ∧ v.length = k * calls r g name x := by
  obtain ⟨comm,all⟩ := (everywhere_iff r g name c ..).mp
    (universal r g name c x finite) y path
  have proj : retain r g name y ∣ retain r g name x := r.projects _ path
  have small : size g name y ∣ retain r g name y := r.local_dvd _ _
  have pos : 0 < size g name y :=
    Nat.pos_of_dvd_of_pos (Nat.dvd_trans small proj) finite
  rw [← c.source]
  intro p
  dsimp only
  rw [Nat.mod_mod_of_dvd _ proj, Nat.mod_mod_of_dvd _ small]
  let t := p.word.length % size g name y
  obtain ⟨full,count,inst⟩ := all t
  have certified : Resume.Realizes bytes (g.map (name y),t) full := by
    simp only [Resume.Realizes,image]
    exact ⟨Nat.mod_lt _ pos,count,inst⟩
  obtain ⟨table,ok,_⟩ := (Resume.principal ..).mpr certified
  have real := (Resume.bindings_iff ok table).mpr (Extends.refl table)
  simp only [Resume.Realizes,image] at real
  refine ⟨table,ok,fun k => ?_⟩
  simpa only [List.length_range] using Resume.exact_calls g (name y) comm p real.2.2 k

end Koto.RecursiveFunctions.Usage.Roles.Growth.Route
