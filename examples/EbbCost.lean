import EbbSource

/-! The one-message frontier forces a coherent choice around every
sponsor orbit. Neither finiteness nor a single cycle is assumed. -/
namespace Koto.EbbCost
open EbbSplit EbbView MovingNeeds
variable {A V R : Type} [DecidableEq A]

structure Rotation (A : Type) where
  next : A → A
  prev : A → A
  back : ∀ i, prev (next i) = i
  forth : ∀ i, next (prev i) = i

variable (σ : Rotation A)

def choose (side : A → Bool) (i : A) := if side i then σ.next i else i
def origin (side : A → Bool) (i : A) := if side i then σ.prev i else i
def Coherent (side : A → Bool) := ∀ i, side (σ.next i) = side i
def Inverse (f g : A → A) := (∀ i, g (f i) = i) ∧ (∀ i, f (g i) = i)

omit [DecidableEq A] in
theorem rotation {side : A → Bool} (ok : Coherent σ side) :
    Inverse (choose σ side) (origin σ side) := by
  have e (i) : side (σ.prev i) = side i := by simpa [σ.forth] using (ok (σ.prev i)).symm
  constructor <;> intro i <;> cases h : side i <;>
    simp [choose,origin,h,ok i,e i,σ.forth,σ.back]

omit [DecidableEq A] in
theorem orbit (side : A → Bool) :
    (∃ inv, Inverse (choose σ side) inv) ↔ Coherent σ side := by
  refine ⟨?_,fun h => ⟨_,rotation σ h⟩⟩
  rintro ⟨inv,l,r⟩ i
  cases a : side i <;> cases b : side (σ.next i) <;> try rfl
  · obtain ⟨j,h⟩ : ∃ j, choose σ side j = σ.next i := ⟨_,r _⟩
    unfold choose at h
    split at h
    next y =>
      have e : j = i := by simpa only [σ.back] using congrArg σ.prev h
      subst j
      exact y.symm.trans a
    next n => subst j; contradiction
  · have e : choose σ side i = choose σ side (σ.next i) := by simp [choose,a,b]
    have same : i = σ.next i := (l _).symm.trans ((congrArg inv e).trans (l _))
    rw [← same] at b
    exact b.symm.trans a

def result (i : A) := settle (V:=V) (R:=R) (fun u k => u (σ.next k)) i

theorem parents (i : A) (v w : V) (ne : v ≠ w) (d : R) (j : A) :
    Need (result (V:=V) (R:=R) σ i) j ↔ j = i ∨ j = σ.next i := by
  constructor
  · apply MovingNeeds.necessary
    intro u t agree
    simp only [result,settle,agree i (.inl rfl),agree (σ.next i) (.inr rfl)]
  rintro (rfl|rfl)
  · let x : Row V R := ⟨v,fun _ => (v,d),fun _ => (w,d)⟩
    refine ⟨fun _ => still v d,put (fun _ => still v d) j x,
      fun a e => by simp [put,e],?_⟩
    simp [result,settle,finish,send,put,x,still,ne]
  refine ⟨fun _ => still v d,fun a => still (if a = σ.next i then w else v) d,
    fun a e => by simp [e],?_⟩
  simp [result,settle,finish,send,still,ne]

/-- Read the row at the selected home and one additional sender.
The admission test is exact even for unrestricted decoders. -/
theorem placement (i home peer : A) (v w : V) (ne : v ≠ w) (d : R) :
    Reads (result (V:=V) (R:=R) σ i) (fun a => a = home ∨ a = peer) ↔
      (i = home ∨ i = peer) ∧ (σ.next i = home ∨ σ.next i = peer) := by
  have loc : Local (result (V:=V) (R:=R) σ i) :=
    EbbSplit.finite (i:=i) (f:=fun u k => u (σ.next k))
      ⟨[σ.next i],fun _ _ h => h _ (.head _)⟩
  rw [MovingNeeds.principal loc]
  simp only [parents σ i v w ne d]
  exact ⟨fun h => ⟨h _ (.inl rfl),h _ (.inr rfl)⟩,by
    rintro ⟨l,r⟩ a (rfl|rfl)
    · exact l
    exact r⟩

/-- End-to-end placement classification. No choice of opaque one-peer
code can depend on more than those two rows. -/
theorem frontier (h : A → A) (away : ∀ i, i ≠ σ.next i)
    (v w : V) (ne : v ≠ w) (d : R) :
    ((∃ inv, Inverse h inv) ∧ ∀ i, ∃ peer,
      Reads (result (V:=V) (R:=R) σ i) (fun a => a = h i ∨ a = peer)) ↔
      ∃ side, Coherent σ side ∧ h = choose σ side := by
  constructor
  · rintro ⟨bij,cover⟩
    let side := fun i => decide (h i ≠ i)
    have e : h = choose σ side := by
      funext i
      obtain ⟨p,read⟩ := cover i
      have pair := (placement σ i _ _ v w ne d).mp read
      by_cases a : h i = i
      · simp [choose,side,a]
      have m := pair.1.resolve_left (Ne.symm a)
      have n := pair.2.resolve_right (fun e => away i (m.trans e.symm))
      simpa [choose,side,a] using n.symm
    exact ⟨side,(orbit σ side).mp (e ▸ bij),e⟩
  rintro ⟨side,ok,rfl⟩
  refine ⟨(orbit σ side).mpr ok,fun i => ?_⟩
  refine ⟨if side i then i else σ.next i,(placement σ i _ _ v w ne d).mpr ?_⟩
  cases e : side i <;> simp [choose,e]

theorem noLocal (i : A) (away : i ≠ σ.next i) (home : A)
    (v w : V) (ne : v ≠ w) (d : R) :
    ¬ Reads (result (V:=V) (R:=R) σ i) (· = home) := by
  intro localOnly
  have one := MovingNeeds.necessary localOnly i ((parents σ i v w ne d _).mpr (.inl rfl))
  have two := MovingNeeds.necessary localOnly _ ((parents σ i v w ne d _).mpr (.inr rfl))
  exact away (one.trans two.symm)

end Koto.EbbCost
