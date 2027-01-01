import MastNet

/-! Exact interfaces under cyclic linking. A context may observe and
release boundary events, with arbitrary monotone feedback among them.
The implementation can have private internal events. -/
namespace Koto.MastSpan
open RippleCut MastNet
variable {A : Type} (g : Rules A) (ports : Seen A)

def visible (s : Seen A) := fun i => ports i ∧ s i
def summary (s : Seen A) := visible ports (reach g (visible ports s))

theorem visible_mono {s t} (h : Sub s t) : Sub (visible ports s) (visible ports t) :=
  fun i m => ⟨m.1,h i m.2⟩

def link (ctx : Rules A) : Rules A where
  ready s i := g.ready s i ∨ (ports i ∧ ctx.ready (visible ports s) i)
  mono sub i h := h.imp (g.mono sub i)
    (fun m => ⟨m.1,ctx.mono (visible_mono ports sub) i m.2⟩)

def box : Rules A where
  ready := summary g ports
  mono sub := visible_mono ports (MastNet.mono _ _ (visible_mono ports sub))

/-- Internal saturation can be moved through any surrounding feedback
loop. Nothing assumes the environment reaches a fixed point first. -/
theorem eliminate (ctx : Rules A) (s : Seen A) :
    summary (link g ports ctx) ports s = summary (link (box g ports) ports ctx) ports s := by
  let a := reach (link g ports ctx) (visible ports s)
  let b := reach (link (box g ports) ports ctx) (visible ports s)
  let c := reach g (visible ports b)
  have ca : MastNet.Closed (link g ports ctx) a := stable _ _
  have cb : MastNet.Closed (link (box g ports) ports ctx) b := stable _ _
  have bc : Sub (visible ports b) c := start _ _
  have cb' : Sub (visible ports c) b := fun i h => cb i (.inl h)
  have ac : Sub a c := by
    apply least
    · exact fun i m => bc i ⟨m.1,start _ _ _ m⟩
    intro i h
    rcases h with own|⟨p,env⟩
    · exact stable _ _ _ own
    exact bc i ⟨p,cb _ (.inr ⟨p,ctx.mono (fun j m => ⟨m.1,cb' j m⟩) _ env⟩)⟩
  have ba : Sub b a := by
    apply least
    · exact start _ _
    intro i h
    rcases h with own|env
    · exact least g (visible ports a) (t:=a) (fun _ m => m.2)
        (fun j r => ca j (.inl r)) _ own.2
    exact ca i (.inr env)
  funext i
  exact propext ⟨fun m => ⟨m.1,cb' i ⟨m.1,ac i m.2⟩⟩,visible_mono ports ba i⟩

def quiet (A : Type) : Rules A := ⟨fun _ _ => False,fun _ _ => id⟩

theorem silent (s : Seen A) : summary (link g ports (quiet A)) ports s = summary g ports s := by
  have eq : ∀ t, MastNet.Closed (link g ports (quiet A)) t ↔ MastNet.Closed g t :=
    fun _ => ⟨fun h i m => h i (.inl m),
      fun h i x => x.elim (h i) (fun a => False.elim a.2)⟩
  funext i
  simp only [summary,visible,reach,eq]

theorem contextual (h : Rules A) :
    summary g ports = summary h ports ↔
      ∀ ctx, summary (link g ports ctx) ports = summary (link h ports ctx) ports := by
  constructor
  · intro same ctx
    have eq : box g ports = box h ports := by
      unfold box
      congr 1
    funext s
    rw [eliminate,eliminate h,eq]
  intro all
  funext s
  simpa only [silent] using congrFun (all (quiet A)) s

end Koto.MastSpan
