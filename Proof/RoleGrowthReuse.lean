import Proof.ImportPeriod
import Proof.RoleGrowthRoutes

/-! Which existing modules can a policy reuse? The report is determined
    by reachable roles. The module is summarized independently of them. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Growth.Route
open Koto.UtilityBinding (Layout Matches Extends Table)
open Phase (Routes)

variable [DecidableEq Q] (r : Routes Q) (g : Growth (Fin n)) (name : Q → Fin n → String)

def Accepts (x : Q) (l : Layout) : Prop :=
  (g.period = [] ↔ l.calls = 0) ∧ retain r g name x ∣ l.divisor

instance (x : Q) (l : Layout) : Decidable (Accepts r g name x l) := by
  unfold Accepts
  infer_instance

/-- A closed set is enough to certify a layout. The proof checker can
    verify the finite witness without reducing the graph search. -/
theorem accepts_of_cover (x : Q) (l : Layout) (sites : List Q)
    (entry : x ∈ sites) (closed : ∀ y ∈ sites, ∀ z ∈ r.next y, z ∈ sites)
    (silent : g.period = [] ↔ l.calls = 0)
    (fits : ∀ y ∈ sites, size g name y ∣ l.divisor) :
    Accepts r g name x l := by
  refine ⟨silent,(r.divides ..).mpr ?_⟩
  intro y reached
  apply fits
  induction reached with
  | here => exact entry
  | move _ edge ih => exact closed _ ih _ edge

variable {js : List Nat} {count : Nat} {bytes : ByteArray}

/-- This test is necessary even if the installer sees the entire residual.
    It includes the silent case and rejects exact-age sites for positive blocks. -/
theorem accepts_layout_iff (c : Certified s g) (x : Q) (bounds : ∀ a ∈ js, a < count) :
    Accepts r g name x (Layout.scan count js) ↔ Everywhere r name s.raw x count js := by
  rw [everywhere_iff r g name c,Accepts,(Layout.correct bounds).count,retain,r.divides]
  simp only [Resume.reusable_iff bounds]
  have same (y) : (g.map (name y)).period = [] ↔ g.period = [] := by simp [period,map]
  simp only [same]
  exact ⟨fun ⟨empty,div⟩ y path => ⟨empty,div y path⟩,
    fun all => ⟨(all x .here).1,fun y path => (all y path).2⟩⟩

theorem accepts_iff (c : Certified s g) (x : Q)
    (image : UtilityBytes.read bytes = some (count,js)) :
    Accepts r g name x (Layout.scan count js) ↔ Everywhere r name s.raw x count js :=
  accepts_layout_iff r g name c x (UtilityBytes.read_bounds image)

/-- Sharing across two entry policies takes the lcm of the required
    periods. Requiring either of two binaries takes the gcd on code. -/
theorem sharing (c : Certified s g) (x y : Q)
    (image : UtilityBytes.read bytes = some (count,js))
    (other : UtilityBytes.read more = some (m,ks)) :
    (Everywhere r name s.raw x count js ∧ Everywhere r name s.raw y count js) ∧
    (Everywhere r name s.raw x m ks ∧ Everywhere r name s.raw y m ks) ↔
      (g.period = [] ↔ js.length = 0) ∧ (g.period = [] ↔ ks.length = 0) ∧
      Nat.lcm (retain r g name x) (retain r g name y) ∣
        Nat.gcd (Layout.scan count js).divisor (Layout.scan m ks).divisor := by
  simp only [← accepts_iff r g name c x image,← accepts_iff r g name c y image,
    ← accepts_iff r g name c x other,← accepts_iff r g name c y other,
    Accepts,(Layout.correct (UtilityBytes.read_bounds image)).count,
    (Layout.correct (UtilityBytes.read_bounds other)).count,Nat.dvd_gcd_iff,Nat.lcm_dvd_iff]
  exact ⟨fun ⟨⟨⟨h,a⟩,_,b⟩,⟨k,p⟩,_,q⟩ => ⟨h,k,⟨a,b⟩,p,q⟩,
    fun ⟨h,k,⟨a,b⟩,p,q⟩ => ⟨⟨⟨h,a⟩,h,b⟩,⟨k,p⟩,k,q⟩⟩

/-- The labels computed at the receiving site determine exactly the same
    set of installations as the single-phase byte checker. -/
theorem bindings_iff (c : Certified s g) (x y : Q) (path : r.Reach x y)
    (image : UtilityBytes.read bytes = some (count,js))
    (ok : Accepts r g name x (Layout.scan count js)) (age : Nat) (table : Table) :
    let plan := g.map (name y)
    let phase := ((age % retain r g name x) % retain r g name y) % size g name y
    Resume.Realizes bytes (plan,phase) table ↔
      Extends (Resume.install plan phase (Layout.scan count js)) table := by
  obtain ⟨comm,all⟩ := (everywhere_iff r g name c ..).mp
    ((accepts_iff r g name c x image).mp ok) y path
  have pos : 0 < size g name y := by
    simpa [size,modulus,comm] using (width_spec (g.map (name y)).period).1
  simp only [Resume.Realizes,image]
  refine (and_iff_right (Nat.mod_lt _ pos)).trans ?_
  exact Resume.installation_iff (UtilityBytes.read_bounds image) _ comm all _ _

/-- A projected report and the module offsets suffice at every reachable
    site. Any implementation agreeing on all callback tests has this cost. -/
theorem execution (c : Certified s g) (x y : Q) (path : r.Reach x y)
    (image : UtilityBytes.read bytes = some (count,js))
    (ok : Accepts r g name x (Layout.scan count js)) :
    ∀ p : Residual n s.raw,
      let received := p.word.length % retain r g name x
      let phase := (received % retain r g name y) % size g name y
      let table := Resume.install (g.map (name y)) phase (Layout.scan count js)
      ∀ k : Nat, ∃ w, Matches table (copies js k) w ∧
        (Cycle.requests p.remaining (name y)).cut w .pending ∧
        ∀ v, (∀ f : String → List String → List String,
          UtilityTarget.run f v [] = UtilityTarget.run f w []) →
          v = w ∧ v.length = k * js.length := by
  obtain ⟨comm,all⟩ := (everywhere_iff r g name c ..).mp
    ((accepts_iff r g name c x image).mp ok) y path
  have proj : retain r g name y ∣ retain r g name x := r.projects _ path
  have small : size g name y ∣ retain r g name y := r.local_dvd _ _
  rw [← c.source]
  intro p
  dsimp only
  rw [Nat.mod_mod_of_dvd _ proj,Nat.mod_mod_of_dvd _ small]
  have inst := (Resume.installation_iff (UtilityBytes.read_bounds image) _ comm all
    (p.word.length % size g name y) _).mpr (Extends.refl _)
  exact Resume.exact_calls g (name y) comm p inst.2

end Koto.RecursiveFunctions.Usage.Roles.Growth.Route
