import Proof.KernelJointRun

/-! Open contextual soundness. Inspecting an exposed request requires
    agreement at the port where it escapes, not at unrelated sorts. -/
namespace Koto.Kernel.Joint
open Sequence (Resource)
open Installed (Slots)
open Relational (History read)
variable {V U W B : Type} {I : Signature V U} {P : Program V} {Q : Program U}
  {ambient : W → Prop} {R : V → U → Prop} {g : Gate V W} {f : Gate U W}
  {slots : Slots} {loans : Lifetime.Loans} {initial : List Resource} {X Z : Port (V × U)}
  {left : V → B} {right : U → B}

structure Observes (I : Signature V U) (Z : Port (V × U)) (left : V → B) (right : U → B) : Prop where
  result : ∀ x y, Z.result (x,y) → left x = right y
  request : ∀ o s x y, Z.effects o s → I.input o (x,y) → left x = right y

theorem Cut.read_eq (cut : Cut I ambient slots loans initial Z m n)
    (env : Definitions word I P Q) (view : Observes I Z left right) :
    read P left m = read Q right n := by
  cases cut with
  | atCut _ _ pos =>
    cases pos with
    | parked arg row _ => simp [Relational.read,view.request _ _ _ _ row arg]
    | @active p q body =>
      have law := inspection env body
      simp only [Relational.read]
      generalize inspect P p = a, inspect Q q = b at *
      cases law with
      | done _ v => simp [view.result _ _ v]
      | save arg row _ => simp [view.request _ _ _ _ row arg]
      | _ => rfl

theorem soundness (env : Definitions word I P Q) (gates : Gates I ambient R g f)
    (cut : Cut I ambient slots loans initial Z m n) (events : History R ls rs) :
    (execute P g loans m ls = none ∧ execute Q f loans n rs = none) ∨
    ∃ x y, execute P g loans m ls = some x ∧ execute Q f loans n rs = some y ∧
      Run P g loans m ls x ∧ Run Q f loans n rs y ∧ Cut I ambient slots loans initial Z x y ∧
      Frontier P g loans (fst.port Z) x ∧ Frontier Q f loans (snd.port Z) y := by
  have law := execution env gates cut events
  generalize execute P g loans m ls = a, execute Q f loans n rs = b at *
  cases law with
  | none => exact .inl ⟨rfl,rfl⟩
  | both h =>
    exact .inr ⟨_,_,rfl,rfl,h.2.1,h.2.2,h.1,h.1.project.1.frontier,h.1.project.2.frontier⟩

/-- One derivation under a related environment, followed by arbitrary
    typed binds and handlers. Every accepted prefix yields a reusable cut.
    No termination or scheduling assumption is made. -/
theorem fundamental {t : Clock W}
    (env : Definitions word I P Q) (gates : Gates I ambient R g f)
    (body : Terms I Γ X.effects s p q X.result X.finish) (args : Assign Γ [] σ τ)
    (outer : Stacks I X ks js Z) (world : ambient t.world)
    (phys : Physical slots loans initial s h) (events : History R ls rs)
    (view : Observes I Z left right) :
    let m : Node V W := ⟨.active (plug ks (p.sub σ)),t,h⟩
    let n : Node U W := ⟨.active (plug js (q.sub τ)),t,h⟩
    (execute P g loans m ls = none ∧ execute Q f loans n rs = none) ∨
    ∃ x y, execute P g loans m ls = some x ∧ execute Q f loans n rs = some y ∧
      Run P g loans m ls x ∧ Run Q f loans n rs y ∧ Cut I ambient slots loans initial Z x y ∧
      Frontier P g loans (fst.port Z) x ∧ Frontier Q f loans (snd.port Z) y ∧
      read P left x = read Q right y := by
  have cut := Cut.atCut world phys (.active (outer.plug (body.sub args)))
  rcases soundness env gates cut events with reject | ⟨x,y,ex,ey,l,r,next,a,b⟩
  · exact .inl reject
  · exact .inr ⟨x,y,ex,ey,l,r,next,a,b,next.read_eq env view⟩

open Independent (Merge run)
open Sites (signal label compile settle)

/-- Follow the worker commands through a merge with the owner's private
    events. Resumption may carry a different representation. It cannot
    change the release word or reorder the owner's events. -/
theorem align {cs : List (Sites.Command V W)} {ds : List (Sites.Command U W)}
    (merge : Merge signal cs os es)
    (commands : History R (cs.map (fun c => label (.inl c))) (ds.map (fun c => label (.inl c)))) :
    ∃ fs, Merge signal ds os fs ∧ History R (es.map label) (fs.map label) := by
  induction merge generalizing ds with
  | nil =>
    cases ds with
    | nil => exact ⟨[],.nil,.nil⟩
    | cons => cases commands
  | owner _ ih =>
    obtain ⟨_,m,h⟩ := ih commands
    exact ⟨_,.owner m,.cons .io h⟩
  | @worker a _ _ _ no _ ih | @joint a _ _ _ _ no _ ih =>
    cases ds with
    | nil => cases commands
    | cons b ds =>
      cases commands with
      | cons pair rest =>
        obtain ⟨_,m,h⟩ := ih rest
        have same : signal a = signal b := by
          cases a <;> cases b <;> cases pair <;> rfl
        rw [same] at no
        first | exact ⟨_,.worker no m,.cons pair h⟩ | exact ⟨_,.joint no m,.cons pair h⟩

/-- A successful independent implementation can be replaced on the same
    owner history. The second merge and source runs are derived. -/
theorem replace {cs : List (Sites.Command V W)} {ds : List (Sites.Command U W)}
    (env : Definitions word I P Q) (gates : Gates I ambient R g f)
    (cut : Cut I ambient slots loans initial Z m n)
    (worker : run (Sites.step P g) (compile P m).1 cs = some u)
    (owner : run (settle loans) m.host os = some h) (merge : Merge signal cs os es)
    (commands : History R (cs.map (fun c => label (.inl c))) (ds.map (fun c => label (.inl c)))) :
    ∃ fs x y v, Merge signal ds os fs ∧ run (Sites.step Q f) (compile Q n).1 ds = some v ∧
      Run P g loans m (es.map label) x ∧ Run Q f loans n (fs.map label) y ∧
      compile P x = (u,h) ∧ compile Q y = (v,h) ∧ Cut I ambient slots loans initial Z x y := by
  obtain ⟨fs,aligned,events⟩ := align merge commands
  obtain ⟨x,ran,hx⟩ := (Sites.exact_cut merge m u h).mpr ⟨worker,owner⟩
  rcases soundness env gates cut events with reject | ⟨z,y,ez,ey,l,r,next,_,_⟩
  · rw [ran] at reject
    cases reject.1
  cases Option.some.inj (ran.symm.trans ez)
  have host : y.host = h :=
    (show y.host = x.host by cases next; rfl).trans (congrArg Prod.snd hx)
  have hy : compile Q y = ((compile Q y).1,h) := Prod.ext rfl host
  have other := (Sites.exact_cut (g := f) (loans := loans) aligned n _ h).mp ⟨_,ey,hy⟩
  exact ⟨fs,x,y,_,aligned,other.1,l,r,hx,hy,next⟩

end Koto.Kernel.Joint
