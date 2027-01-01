import Proof.RunnerBoundary
import Proof.LexicalOwnership
import Proof.ExecutionSoundness

/-! Frame the unused part of an input row through a projection, a lexical
    binding and a running endpoint. Only the framed judgment can return an
    untouched outer handle at a variable, function or suspension. -/
namespace Koto.RunnerBoundary
open Sequence (Resource)

def owners : Term → List Resource
  | .handle r => [r]
  | .pure _ | .observe => []
  | .pair e f => owners e ++ owners f
  | .fst e | .snd e => owners e

/-- Split the input between the operands. Exchange operates on whole
    bindings. Input uniqueness is checked at the root by Judgment. -/
inductive Uses (framed : Bool) : List Resource → Term → Ty → List Resource → Prop where
  | handle : Uses framed [r] (.handle r) (.handle r.kind) []
  | unit : Uses framed rs (.pure .unit) (.pure .unit) rs
  | pure : Pure.Typed [] e t → Uses framed [] (.pure e) (.pure t) []
  | observe : Uses framed [] .observe .frontier []
  | pair : Uses framed l e a l' → Uses framed r f b r' →
      Uses framed (l ++ r) (.pair e f) (.pair a b) (l' ++ r')
  | fst : Uses framed l e (.pair a b) r → unrestricted b → Uses framed l (.fst e) a r
  | snd : Uses framed l e (.pair a b) r → unrestricted a → Uses framed l (.snd e) b r
  | exchange : l.Perm m → r.Perm n → Uses framed m e t n → Uses framed l e t r
  | frame : framed = true → Uses framed l e t r → Uses framed (l ++ more) e t (r ++ more)

def Judgment (framed : Bool) (l : List Resource) (e : Term) (t : Ty) (r : List Resource) :=
  l.Nodup ∧ Uses framed l e t r

theorem raw_handle (h : Uses false l (.handle x) t r) : r = [] := by
  generalize eq : Term.handle x = e at h
  induction h <;> try cases eq
  case handle => rfl
  case exchange _ perm _ ih => simpa [ih rfl] using perm
  case frame h _ _ => contradiction

/-- Even allowing exchange or a change of input row cannot recover the
    missing output in a singleton-only reading of the variable rule. -/
theorem projection_needs_frame (x y : Resource) (unique : x ≠ y) :
    ∃ e, Judgment false [x,y] e (.handle x.kind) [y] ∧
      Step e (.handle x) ∧ ∀ l, ¬ Judgment false l (.handle x) (.handle x.kind) [y] := by
  refine ⟨.fst (.pair (.handle x) (.pure .unit)),⟨by simp [unique],?_⟩,
    .first .handle (.pure .unit), ?_⟩
  · exact .fst (.pair (l := [x]) (r := [y]) .handle .unit) trivial
  · intro l h
    cases raw_handle h.2

theorem Uses.exact (d : Uses flag l e t r) :
    Typed e t ∧ l.Perm (owners e ++ r) := by
  induction d with
  | handle => exact ⟨.handle,.refl _⟩
  | unit => exact ⟨.pure .unit,.refl _⟩
  | pure h => exact ⟨.pure h,.refl _⟩
  | observe => exact ⟨.observe,.refl _⟩
  | pair _ _ a b =>
    refine ⟨.pair a.1 b.1, (a.2.append b.2).trans ?_⟩
    simp only [owners,List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_right _ (List.perm_append_comm ..) |>
      fun h => by simpa [List.append_assoc] using h)
  | fst _ u h => exact ⟨.fst h.1 u,h.2⟩
  | snd _ u h => exact ⟨.snd h.1 u,h.2⟩
  | exchange l r _ h => exact ⟨h.1,l.trans (h.2.trans (r.symm.append_left _))⟩
  | frame _ _ h => exact ⟨h.1,by simpa [List.append_assoc] using h.2.append_right _⟩

theorem Typed.minimal (h : Typed e t) : Uses true (owners e) e t [] := by
  induction h with
  | pure ty => exact .pure ty
  | handle => exact .handle
  | observe => exact .observe
  | pair _ _ l r => exact .pair l r
  | fst _ u h => exact .fst h u
  | snd _ u h => exact .snd h u

theorem judgment_iff :
    Judgment true l e t r ↔ l.Nodup ∧ Typed e t ∧ l.Perm (owners e ++ r) := by
  constructor
  · exact fun h => ⟨h.1,h.2.exact⟩
  · rintro ⟨unique,ty,perm⟩
    exact ⟨unique,.exchange perm (.refl _) (.frame (more := r) rfl ty.minimal)⟩

theorem unrestricted_empty (v : Value e) (ty : Typed e t) (u : unrestricted t) :
    owners e = [] := by
  induction v generalizing t with
  | handle => cases ty; contradiction
  | pure => rfl
  | pair _ _ ih jh =>
    cases ty with
    | pair a b => simp [owners,ih a u.1,jh b u.2]

theorem Step.keeps (s : Step e f) (ty : Typed e t) : owners e = owners f := by
  induction s generalizing t with
  | pure => rfl
  | left _ ih =>
    cases ty with | pair a _ => simp [owners,ih a]
  | right _ _ ih =>
    cases ty with | pair _ b => simp [owners,ih b]
  | fst _ ih => cases ty with | fst h _ => exact ih h
  | snd _ ih => cases ty with | snd h _ => exact ih h
  | first _ v =>
    cases ty with
    | fst h u => cases h with | pair _ b => simp [owners,unrestricted_empty v b u]
  | second v _ =>
    cases ty with
    | snd h u => cases h with | pair a _ => simp [owners,unrestricted_empty v a u]

theorem Judgment.preservation (h : Judgment true l e t r) (step : Step e f) :
    Judgment true l f t r := by
  obtain ⟨u,ty,perm⟩ := judgment_iff.mp h
  exact judgment_iff.mpr ⟨u,RunnerBoundary.preservation ty step,by rwa [← step.keeps ty]⟩

theorem Judgment.progress (h : Judgment true l e t r) :
    Value e ∨ Boundary e ∨ ∃ f, Step e f ∧ Judgment true l f t r := by
  obtain v | b | ⟨f,s⟩ := RunnerBoundary.progress h.2.exact.1
  · exact .inl v
  · exact .inr (.inl b)
  · exact .inr (.inr ⟨f,s,h.preservation s⟩)

theorem Judgment.unique (h : Judgment true l e t r) :
    (owners e ++ r).Nodup := h.2.exact.2.nodup h.1

end Koto.RunnerBoundary

namespace Koto.LexicalOwnership

/-- Frames contain no names bound by the term. Bound names may always
    be chosen fresh before extending a judgment. -/
def Apart (extra : Row) : {t : Ground.Ty} → Term t → Prop
  | _, .unit | _, .get _ => True
  | _, .release e => Apart extra e
  | _, .pair e f => Apart extra e ∧ Apart extra f
  | _, .bind p e f =>
    (∀ x ∈ p.locals, x ∉ names extra) ∧ Apart extra e ∧ Apart extra f

theorem Eval.frame (d : Eval .lexical input e v out freed) (fresh : Apart extra e) :
    Eval .lexical (input ++ extra) e v (out ++ extra) freed := by
  induction d with
  | unit => exact .unit
  | get pre post x n k h =>
    simpa [List.append_assoc] using Eval.get (sc := .lexical) pre (post ++ extra) x n k h
  | pair _ _ left right => exact .pair (left fresh.1) (right fresh.2)
  | release _ ih => exact .release (ih fresh)
  | bind p distinct new _ _ close rhs body =>
    obtain ⟨never,first,last⟩ := fresh
    refine .bind p distinct ?_ (rhs first) (by simpa [List.append_assoc] using body last) ?_
    · intro x hx
      rw [names,List.map_append,List.mem_append]
      exact fun member => member.elim (new x hx) (never x hx)
    · intro x hx
      rw [names,List.map_append,List.mem_append]
      exact fun member => member.elim (close x hx) (never x hx)

theorem check_frame (ok : check e (shape input) = some result) (fresh : Apart extra e) :
    check e (shape input ++ shape extra) = some (result ++ shape extra) := by
  obtain ⟨_,_,_,d,rfl⟩ := check_realizes _ _ ok
  simpa only [shape_append] using (d.frame fresh).checks

end Koto.LexicalOwnership

namespace Koto.Installed
open Sequence (Resource)
open BranchExecution (Event)

def Host.frame (extra : List Resource) (h : Host) : Host := ⟨h.held ++ extra,h.ledger⟩

def Separate (loans : Lifetime.Loans) (extra : List Resource) : Event → Prop
  | .host (.admit k) => ∀ r ∈ loans k, r ∉ extra
  | .poll (.release r) _ => r ∉ extra
  | _ => True

private theorem can_admit (sep : Separate loans extra (.host (.admit k))) :
    (∀ r ∈ loans k, r ∈ rs ++ extra) ↔ ∀ r ∈ loans k, r ∈ rs := by
  constructor
  · intro ok r h
    exact (List.mem_append.mp (ok r h)).resolve_right (sep r h)
  · exact fun ok r h => List.mem_append_left _ (ok r h)

theorem observe_frame (h : Host) (sep : Separate loans extra e) :
    observe loans (h.frame extra) e = (observe loans h e).map (Host.frame extra) := by
  cases e with
  | host e =>
    cases e with
    | admit k =>
      simp only [observe, Host.frame, Execution.HostAllowed, can_admit sep]
      split <;> simp [Host.frame,Option.map_map,Function.comp_def]
    | _ => simp [observe,Host.frame,Execution.HostAllowed,Option.map_map,Function.comp_def]
  | poll a r =>
    by_cases ok : r.observation.control = .ok
    · cases a with
      | release x =>
        have eq : (h.held ++ extra).erase x = h.held.erase x ++ extra := by
          by_cases has : x ∈ h.held
          · exact List.erase_append_left _ has
          · rw [List.erase_of_not_mem has,List.erase_of_not_mem]
            exact fun m => (List.mem_append.mp m).elim has sep
        simp [observe,ok,Host.frame,eq,Option.map_map,Function.comp_def]
      | _ => simp [observe,ok,Host.frame,Execution.retire]
    · simp [observe,ok]

theorem replay_frame (h : Host) (locality : ∀ e ∈ es, Separate loans extra e) :
    replay loans (h.frame extra) es = (replay loans h es).map (Host.frame extra) := by
  induction es generalizing h with
  | nil => rfl
  | cons e es ih =>
    rw [replay,observe_frame h (locality e (by simp)),replay]
    cases seen : observe loans h e with
    | none => rfl
    | some t => exact ih t (fun a ha => locality a (by simp [ha]))

theorem Ready.frame (h : Ready slots code pc s out)
    (wf : (s.source.state.frame extra).WF) (schema : fits slots extra) :
    Ready slots code pc ⟨⟨s.source.program,s.source.state.frame extra⟩,s.lifetime⟩
      (out.frame extra) := by
  refine ⟨Branch.checked_frame h.1 extra wf,?_,h.2.2⟩
  intro r mem
  exact (List.mem_append.mp mem).elim (h.2.1 r) (schema r)

/-- No new host admission and no failure masked by an unrelated owner.
    The same code runs at the same address without any frame operation. -/
theorem execution_frame (h : Ready slots code pc s out)
    (wf : (s.source.state.frame extra).WF) (schema : fits slots extra)
    (locality : ∀ e ∈ es, Separate loans extra e) :
    (BranchExecution.execute loans
      ⟨⟨s.source.program,s.source.state.frame extra⟩,s.lifetime⟩ es).isSome =
    (BranchExecution.execute loans s es).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [← exact_run (h.frame wf schema),← exact_run h]
  change (_ ∧ (replay loans ((view s).frame extra) es).isSome) ↔ _
  rw [replay_frame _ locality,Option.isSome_map]

/-- Without locality the extended owner can lend an extra handle. -/
theorem cross_loan (r : Resource) (k : Lifetime.Key) :
    observe (fun _ => [r]) ⟨[],{}⟩ (.host (.admit k)) = none ∧
    (observe (fun _ => [r]) ⟨[r],{}⟩ (.host (.admit k))).isSome := by
  simp [observe,Execution.HostAllowed,Lifetime.advance]

end Koto.Installed
