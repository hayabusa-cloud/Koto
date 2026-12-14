import Proof.PhaseTransfer
import Proof.RoleGrowthReuse

/-! Changing policies at an arbitrary reply boundary of one checked body.
    The order on sufficient reports agrees with inclusion of reusable
    call layouts. A particular module can still work after information
    needed for its installation has been discarded. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Growth.Route
open Phase (Routes)
open Koto.UtilityBinding (Layout)

variable [DecidableEq Q] [DecidableEq P] (g : Growth (Fin n))
    (old : Routes Q) (prior : Q → Fin n → String) (x : Q)
    (next : Routes P) (labels : P → Fin n → String) (y : P)

/-- Every possible history at this old rank has the same future
    under the new policy, even after a given number of further replies. -/
theorem delay_iff (c : Certified s g) (age delay : Nat) :
    (∀ p q : Residual n s.raw,
      p.word.length % retain old g prior x = age % retain old g prior x →
      q.word.length % retain old g prior x = age % retain old g prior x →
      (p.word.length + delay) % retain next g labels y =
        (q.word.length + delay) % retain next g labels y) ↔
    retain next g labels y ∣ retain old g prior x := by
  rw [← c.source]
  constructor
  · intro ok
    by_cases empty : g.period = []
    · rw [silent next g labels y empty]
      exact Nat.one_dvd _
    apply (Phase.delay_iff _ _ age delay).mp
    intro u same
    obtain ⟨p,hp⟩ := g.at_age empty u
    obtain ⟨q,hq⟩ := g.at_age empty age
    simpa only [hp,hq] using ok p q (by rwa [hp]) (by rw [hq])
  · intro div p q hp hq
    have h := (Phase.delay_iff _ _ age delay).mpr div
    exact (h _ hp).trans (h _ hq).symm

/-- The comparison is independent of both encodings and reply types.
    For necessity it suffices to test the old canonical report. -/
theorem reports_iff (c : Certified s g)
    {R : Q → String → Type} {S : P → String → Type}
    (before : ∀ z a, R z a) (after : ∀ z a, S z a) :
    (∀ (M : Type) (send : Residual n s.raw → M),
      Ready old prior s.raw x R send → Ready next labels s.raw y S send) ↔
    retain next g labels y ∣ retain old g prior x := by
  simp only [(checked old g prior c).memory x before,(checked next g labels c).memory y after]
  constructor
  · intro ok
    have h := ok Nat (fun p => p.word.length % retain old g prior x) (fun _ _ eq => eq)
    apply (delay_iff g old prior x next labels y c 0 0).mp
    exact fun p q hp hq => h p q (hp.trans hq.symm)
  · intro div M send oldOK p q same
    simpa only [Nat.mod_mod_of_dvd _ div] using
      congrArg (· % retain next g labels y) (oldOK p q same)

def Includes (e : Term) :=
  ∀ (count : Nat) (js : List Nat), (∀ a ∈ js, a < count) →
    Everywhere old prior e x count js → Everywhere next labels e y count js

/-- This quantifies over unbounded abstract layouts. The shortest
    canonical old layout witnesses failure whenever divisibility fails. -/
theorem layouts_iff (c : Certified s g) :
    Includes old prior x next labels y s.raw ↔
    retain next g labels y ∣ retain old g prior x := by
  constructor
  · intro all
    by_cases empty : g.period = []
    · rw [silent next g labels y empty]
      exact Nat.one_dvd _
    by_cases zero : retain old g prior x = 0
    · rw [zero]
      exact Nat.dvd_zero _
    have h := universal old g prior c x (Nat.pos_of_ne_zero zero)
    have good := all _ _ (fun _ ha => List.mem_range.mp ha) h
    have bounds : ∀ a ∈ List.range (calls old g prior x), a < calls old g prior x :=
      fun _ ha => List.mem_range.mp ha
    have div := ((accepts_layout_iff next g labels c y bounds).mpr good).2
    simpa only [List.length_range,calls,ite_eq_right empty] using
      ((Layout.divides bounds _).mp div).1
  · intro div count js bounds h
    obtain ⟨empty,slots⟩ := (accepts_layout_iff old g prior c x bounds).mpr h
    exact (accepts_layout_iff next g labels c y bounds).mp ⟨empty,Nat.dvd_trans div slots⟩

/-- Minimum side field maintained beside the original report. The
    encoder may inspect the full residual before the old information is lost. -/
theorem additional_iff (c : Certified s g) {S : P → String → Type}
    (reply : ∀ z a, S z a) (m : Nat) :
    (∃ send : Residual n s.raw → Fin m, Ready next labels s.raw y S
      fun p => (p.word.length % retain old g prior x,send p)) ↔
      ∃ k, alphabet (Phase.extra (retain old g prior x) (retain next g labels y)) = some k ∧ k ≤ m := by
  rw [← c.source]
  simp only [required next g labels y reply]
  exact g.lift_budget _ _ _ (silent next g labels y)

/-- At a reachable site, factor out what the deployed module already
    guarantees. The extra report must divide the remaining factor. -/
theorem admits_transfer {start : Q} (arrived : old.Reach start x)
    (installed : Accepts old g prior start l) :
    Accepts next g labels y l ↔
      Phase.extra (retain old g prior x) (retain next g labels y) ∣
        l.divisor / retain old g prior x := by
  have present : retain old g prior x ∣ l.divisor :=
    Nat.dvd_trans (old.projects (size g prior) arrived) installed.2
  rw [Accepts,and_iff_right installed.1,Nat.dvd_div_iff_mul_dvd present,Phase.span,
    Nat.lcm_dvd_iff,and_iff_right present]

/-- Exact joint test for a fixed deployment. Extra report values
    can be left unused. Repeated slot positions must respect the new period. -/
theorem deployment_iff (c : Certified s g) {start : Q} {S : P → String → Type}
    (reply : ∀ z a, S z a) (m : Nat) (arrived : old.Reach start x)
    (image : UtilityBytes.read bytes = some (count,js))
    (installed : Accepts old g prior start (Layout.scan count js)) :
    let a := retain old g prior x
    let d := Phase.extra a (retain next g labels y)
    ((∃ send : Residual n s.raw → Fin m, Ready next labels s.raw y S
        fun p => (p.word.length % a,send p)) ∧ Everywhere next labels s.raw y count js) ↔
      0 < d ∧ d ≤ m ∧ d ∣ (Layout.scan count js).divisor / a := by
  dsimp only
  rw [additional_iff g old prior x next labels y c reply,← accepts_iff next g labels c y image,
    admits_transfer g old prior x next labels y arrived installed]
  generalize Phase.extra _ _ = d
  by_cases h : d = 0
  · simp [alphabet,h]
  · simp [alphabet,h,Nat.pos_of_ne_zero h]

/-- A prepared rank supports a switch even if the ordinary old
    rank no longer suffices. No history is read at installation. -/
theorem execute_prepared (c : Certified s g) {start : Q} {z : P}
    (arrived : old.Reach start x) (move : next.Reach y z)
    (image : UtilityBytes.read bytes = some (count,js))
    (installed : Accepts old g prior start (Layout.scan count js))
    (fits : Phase.extra (retain old g prior x) (retain next g labels y) ∣
      (Layout.scan count js).divisor / retain old g prior x) :
    ∀ p : Residual n s.raw,
      let held := p.word.length % Nat.lcm (retain old g prior x) (retain next g labels y)
      let received := held % retain next g labels y
      let phase := (received % retain next g labels z) % size g labels z
      let table := Resume.install (g.map (labels z)) phase (Layout.scan count js)
      ∀ k : Nat, ∃ w, UtilityBinding.Matches table (copies js k) w ∧
        (Cycle.requests p.remaining (labels z)).cut w .pending ∧
        ∀ v, (∀ f : String → List String → List String,
          UtilityTarget.run f v [] = UtilityTarget.run f w []) →
          v = w ∧ v.length = k * js.length := by
  have ok := (admits_transfer g old prior x next labels y arrived installed).mpr fits
  intro p
  dsimp only
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_lcm_right _ _)]
  exact execution next g labels c y z move image ok p

/-- A change that needs no extra history can reuse the deployed bytes
    even at a later old site. The old entry and new destination may differ. -/
theorem execute_transfer (c : Certified s g) {start : Q} {z : P}
    (arrived : old.Reach start x) (move : next.Reach y z)
    (image : UtilityBytes.read bytes = some (count,js))
    (installed : Accepts old g prior start (Layout.scan count js))
    (available : retain next g labels y ∣ retain old g prior x) :
    ∀ p : Residual n s.raw,
      let held := p.word.length % retain old g prior x
      let received := held % retain next g labels y
      let phase := (received % retain next g labels z) % size g labels z
      let table := Resume.install (g.map (labels z)) phase (Layout.scan count js)
      ∀ k : Nat, ∃ w, UtilityBinding.Matches table (copies js k) w ∧
        (Cycle.requests p.remaining (labels z)).cut w .pending ∧
        ∀ v, (∀ f : String → List String → List String,
          UtilityTarget.run f v [] = UtilityTarget.run f w []) →
          v = w ∧ v.length = k * js.length := by
  have fits : Phase.extra (retain old g prior x) (retain next g labels y) ∣
      (Layout.scan count js).divisor / retain old g prior x := by
    rw [(Phase.reuse_iff ..).mpr available]
    exact Nat.one_dvd _
  simpa only [Nat.lcm_eq_left_iff_dvd.mpr available] using
    execute_prepared g old prior x next labels y c arrived move image installed fits

/-- The report and layout orders coincide. Neither test depends on
    enumerating all histories or assuming a particular emitted module. -/
theorem transfer_iff (c : Certified s g)
    {R : Q → String → Type} {S : P → String → Type}
    (before : ∀ z a, R z a) (after : ∀ z a, S z a) :
    (∀ (M : Type) (send : Residual n s.raw → M),
      Ready old prior s.raw x R send → Ready next labels s.raw y S send) ↔
      Includes old prior x next labels y s.raw :=
  (reports_iff g old prior x next labels y c before after).trans
    (layouts_iff g old prior x next labels y c).symm

/-- The result of checking both policies against the same source. The
    new policy can take over at its entry from any old site. The host
    supplies the authorization and moves the held answer separately. -/
structure Transfer (n : Nat) (e : Term) (old : Routes Q) (prior : Q → Fin n → String)
    (next : Routes P) (labels : P → Fin n → String) (y : P)
    (a : Q → Nat) (b : Nat) : Prop where
  memory (x : Q) {R : Q → String → Type} {S : P → String → Type}
      (before : ∀ z k, R z k) (after : ∀ z k, S z k) :
    (∀ (M : Type) (send : Residual n e → M),
      Ready old prior e x R send → Ready next labels e y S send) ↔ b ∣ a x
  layouts (x : Q) : Includes old prior x next labels y e ↔ b ∣ a x
  delay (x : Q) (age k : Nat) :
    (∀ p q : Residual n e,
      p.word.length % a x = age % a x → q.word.length % a x = age % a x →
      (p.word.length + k) % b = (q.word.length + k) % b) ↔ b ∣ a x
  extra (x : Q) {S : P → String → Type} (reply : ∀ z k, S z k) (m : Nat) :
    (∃ send : Residual n e → Fin m, Ready next labels e y S
      fun p => (p.word.length % a x,send p)) ↔
        ∃ k, alphabet (Phase.extra (a x) b) = some k ∧ k ≤ m
  transport (s : Q × Nat) (events : List (Routes.Event Q)) :
    let w := fun x => Nat.lcm (a x) b
    old.run w (Routes.report w s) events =
      (old.run (fun _ => 0) s events).map (Routes.report w)

theorem transfer (c : Certified s g) :
    Transfer n s.raw old prior next labels y (retain old g prior) (retain next g labels y) where
  memory x _ _ before after := reports_iff g old prior x next labels y c before after
  layouts x := layouts_iff g old prior x next labels y c
  delay x := delay_iff g old prior x next labels y c
  extra x _ reply := additional_iff g old prior x next labels y c reply
  transport := old.prepared_run (size g prior) (retain next g labels y)

end Koto.RecursiveFunctions.Usage.Roles.Growth.Route
