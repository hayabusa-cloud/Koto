import WeirMachine

/-! Interleave any finite number of changes with the effective steps.
A change is an external installation event. It costs no application
post or take and leaves the physical store untouched. -/
namespace Koto.WeirRun
open WeirMachine RippleClock RippleCut RipplePorts RippleExec
variable {A V W R : Type} [DecidableEq A] (p : Program A V W R)

inductive Live : Bank p → State A V W → List (Event A) →
    Bank p → State A V W → List (Option R) → Prop where
  | nil (a x) : Live a x [] a x []
  | step {a x e y o es b z os} : Step (install p a) x e y o →
      Live a y es b z os → Live a x (e::es) b z (o::os)
  | swap {a x b es c z os} : keep p (history x) a b →
      Live b x es c z os → Live a x es c z os

variable {a b c : Bank p} {x y z : State A V W}
    {s t : Seen (Event A)} {es fs : List (Event A)} {os us : List (Option R)}

theorem join (l : Live p a x es b y os) (r : Live p b y fs c z us) :
    Live p a x (es ++ fs) c z (os ++ us) := by
  induction l with
  | nil => exact r
  | step h _ ih => exact .step h (ih r)
  | swap h _ ih => exact .swap h (ih r)

theorem embed (run : Exec (install p a) x es y os) : Live p a x es a y os := by
  induction run with
  | nil => exact .nil _ _
  | cons e _ ih => exact .step e ih

theorem recorded (rel : Related (install p a) x s) : s = history x :=
  funext fun e => propext (rel.cursor e)

theorem erase (rel : Related (install p a) x s) (run : Live p a x es b y os) :
    ∃ t, Steps (Dep p.src) s es t ∧ Related (install p b) y t ∧ os = es.map (reply p) := by
  induction run generalizing s with
  | nil => exact ⟨_,.nil _,rel,rfl⟩
  | @step a x e y o es b z os st _ ih =>
    obtain ⟨go,next,out⟩ := preserve _ rel st
    obtain ⟨t,steps,done,rest⟩ := ih next
    exact ⟨t,.cons go steps,done,by rw [List.map_cons,out,same,rest]⟩
  | swap h _ ih =>
    obtain rfl := recorded p rel
    exact ih (change p rel h)

theorem resume (rel : Related (install p a) x s) (legal : keep p s a b)
    (steps : Steps (Dep p.src) s es t) :
    ∃ y, Live p a x es b y (es.map (reply p)) ∧ Related (install p b) y t := by
  obtain ⟨y,run,after⟩ := lower (install p b) (change p rel legal) steps
  rw [funext (same p b)] at run
  rw [recorded p rel] at legal
  exact ⟨y,.swap legal (embed p run),after⟩

theorem continueAt (xs : List A) (all : ∀ i, i ∈ xs) (n : Nat)
    (rel : Related (install p a) x s) (within : Sub s (before n)) (legal : keep p s a b) :
    ∃ es y, Live p a x es b y (es.map (reply p)) ∧ Done n y ∧
      y.localVal = value p n ∧ ∀ i j, y.inbox i j = none := by
  obtain ⟨es,steps⟩ := finish _ xs all n within
  obtain ⟨u,run,endRel⟩ := resume p rel legal steps
  obtain ⟨reg,empty⟩ := final _ _ endRel
  exact ⟨es,u,run,(stop _ n endRel).mpr rfl,reg.trans (unchanged p b n),empty⟩

/-- With the inbox drained, all bindings describe the same actual
store. The requested final plan is arbitrary. -/
theorem equivalence (n : Nat) (done : Done n y) :
    Live p a (start p) es b y os ↔ Exec p (start p) es y os := by
  have empty (b : Bank p) : keep p RippleCut.empty a b :=
    fun _ _ h => False.elim h.1
  have initialA : Related (install p a) (start p) RippleCut.empty :=
    initial (install p a)
  have clear (a b : Bank p) : keep p (before n) a b :=
    fun _ _ h => False.elim (h.2 h.1)
  constructor
  · intro run
    obtain ⟨t,steps,rel,rfl⟩ := erase _ initialA run
    obtain rfl := (stop _ n rel).mp done
    obtain ⟨u,exec,fin⟩ := lower p (initial p) steps
    have eq : u = y := by
      obtain ⟨state,blank⟩ := final _ _ fin
      obtain ⟨v,bare⟩ := final _ _ rel
      have reg := state.trans (v.trans (unchanged p b n)).symm
      have cells := funext fun i => funext fun j => (blank i j).trans (bare i j).symm
      have pc := funext fun i => ((stop _ n fin).mpr rfl i).trans (done i).symm
      cases u;cases y
      simp_all only
    exact eq ▸ exec
  intro run
  obtain ⟨t,_,rel,_⟩ := reflect _ (initial p) run
  obtain rfl := (stop _ n rel).mp done
  have h : history y = before n := by
    funext e
    exact propext (rel.cursor e).symm
  have enter := empty p.binding
  rw [recorded p initialA] at enter
  have exit : keep p (history y) p.binding b := h.symm ▸ clear _ _
  have last : Live p p.binding y [] b y [] := .swap exit (.nil _ _)
  refine .swap enter ?_
  simpa only [List.append_nil] using join p (embed p (a:=p.binding) run) last

end Koto.WeirRun
