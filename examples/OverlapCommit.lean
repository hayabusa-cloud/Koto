import OverlapOrder
import OverlapTags

/-! Positive observations of prerequisites survive arbitrary interference
that only enlarges the ideal. A single conditional update decides the
negative fact that the effect has not happened. -/
namespace Koto.OverlapCommit
open OverlapOrder OverlapTags
variable {E A L V : Type} (p : Order E) (loc : E → A)

def Sub (s t : Cut E) := ∀ e, s e → t e
def localPast (a : A) (d : Cut E) := fun e => loc e = a ∧ d e

def Serial := ∀ x y, loc x = loc y → x = y ∨ p.prior x y ∨ p.prior y x

def Offer (r s : Cut E) (e : E) :=
  ¬s e ∧ ∀ y, r y → p.prior y e → ∃ k : Cut E, k y ∧ Sub k s

/-- A request is ready if the predecessor observations have arrived and
the event was still absent when the destination was read. -/
theorem prepare {s r : Cut E} {e} (closed : Ideal p s) (enough : Enough p r e) :
    Offer p r s e ↔ Enabled p s e := by
  refine ⟨fun h => scattered p enough closed h.1 h.2,?_⟩
  intro h
  exact ⟨h.1,fun x _ earlier => ⟨s,h.2 x earlier,fun _ a => a⟩⟩

theorem unchanged (order : Serial p loc) {s t : Cut E} {e}
    (ready : Enabled p s e) (later : Sub s t) (closed : Ideal p t) :
    localPast loc (loc e) s = localPast loc (loc e) t ↔ ¬t e := by
  constructor
  · intro same done
    have v : localPast loc (loc e) t e := ⟨rfl,done⟩
    rw [← same] at v
    exact ready.1 v.2
  intro fresh
  funext x
  apply propext
  refine ⟨fun h => ⟨h.1,later x h.2⟩,fun h => ⟨h.1,?_⟩⟩
  rcases order x e h.1 with rfl|d|d
  · exact False.elim (fresh h.2)
  · exact ready.2 x d
  exact False.elim (fresh (closed _ _ d h.2))

def add (t : Cut E) (e : E) := fun x => t x ∨ x = e

theorem close {t : Cut E} {e} (closed : Ideal p t) (enabled : Enabled p t e) :
    Ideal p (add t e) := by
  rintro x y xy (m|rfl)
  · exact .inl (closed _ _ xy m)
  exact .inl (enabled.2 _ xy)

theorem frame {e : E} {a : A} (away : a ≠ loc e) (t : Cut E) :
    localPast loc a (add t e) = localPast loc a t := by
  funext x
  apply propext
  refine ⟨?_,fun h => ⟨h.1,.inl h.2⟩⟩
  rintro ⟨eq,h|rfl⟩
  · exact ⟨eq,h⟩
  exact False.elim (away eq.symm)

variable (values : A → Cut E → V → Prop) (tag : A → Cut E → L)

def Permitted (e : E) (s : Cut E) (v : V) :=
  values (loc e) (localPast loc (loc e) s) v

def word (e : E) (s : Cut E) (v : V) :=
  (tag (loc e) (localPast loc (loc e) s),v)

/-- Exact success condition for a noisy and arbitrarily late attempt.
The caller can re-read after a client change. Any successful write
extends the source cut by exactly the requested event. -/
theorem commit (order : Serial p loc)
    (safe : ∀ a, StaleFree Sub (values a) (tag a))
    {r s t : Cut E} {e : E} {x y : V}
    (enough : Enough p r e) (observed : Offer p r s e)
    (start : Ideal p s) (finish : Ideal p t) (wait : Sub s t)
    (orig : Permitted loc values e s x) (now : Permitted loc values e t y) :
    word loc tag e s x = word loc tag e t y ↔
      Enabled p t e ∧ x = y ∧ Ideal p (add t e) := by
  have ready := (prepare p start enough).mp observed
  have iff := unchanged p loc order ready wait finish
  constructor
  · intro eq
    have sub : Sub (localPast loc (loc e) s) (localPast loc (loc e) t) :=
      fun z h => ⟨h.1,wait _ h.2⟩
    have same := safe (loc e) _ _ sub _ _ orig now eq
    have can : Enabled p t e := ⟨iff.mp same,fun z h => wait _ (ready.2 z h)⟩
    exact ⟨can,congrArg Prod.snd eq,close p finish can⟩
  rintro ⟨h,rfl,_⟩
  unfold word
  rw [iff.mpr h.1]

/-- Incomparable enabled effects occupy different fields. Their
successes commute and either proposal remains eligible after the other. -/
theorem diamond (order : Serial p loc) {s : Cut E} {e f : E}
    (r : Enabled p s e) (q : Enabled p s f) (ne : e ≠ f) :
    loc e ≠ loc f ∧ Enabled p (add s e) f ∧ Enabled p (add s f) e ∧
    add (add s e) f = add (add s f) e := by
  refine ⟨?_,⟨?_,fun x h => .inl (q.2 x h)⟩,⟨?_,fun x h => .inl (r.2 x h)⟩,?_⟩
  · intro eq
    rcases order _ _ eq with h|h|h
    · exact ne h
    · exact r.1 (q.2 e h)
    exact q.1 (r.2 f h)
  · exact fun h => h.elim q.1 (Ne.symm ne)
  · exact fun h => h.elim r.1 ne
  funext x
  simp only [add,or_assoc,or_comm (a := x = e) (b := x = f)]


/-- Exact placement criterion, quantified over every possible client
cut. A collision has a canonical witness built from two open pasts. -/
theorem placement :
    Serial p loc ↔ ∀ s, Ideal p s → ∀ e f, Enabled p s e → Enabled p s f →
      e ≠ f → loc e ≠ loc f := by
  constructor
  · exact fun order _ _ _ _ h k ne => (diamond p loc order h k ne).1
  intro ok e f eq
  by_cases ne : e = f
  · exact .inl ne
  by_cases ef : p.prior e f
  · exact .inr (.inl ef)
  by_cases fe : p.prior f e
  · exact .inr (.inr fe)
  let s := fun x => p.prior x e ∨ p.prior x f
  have closed : Ideal p s :=
    fun _ _ xy h => h.imp (p.trans xy) (p.trans xy)
  exact False.elim (ok s closed e f
    ⟨fun h => h.elim (p.irrefl _) ef,fun _ h => .inl h⟩
    ⟨fun h => h.elim fe (p.irrefl _),fun _ h => .inr h⟩ ne eq)

end Koto.OverlapCommit
