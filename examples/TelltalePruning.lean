import TelltaleGraph

namespace Koto.Telltale

abbrev Node (V : Type) := V × List V
variable {V I : Type}

noncomputable def parent (child : Rel V) : Node V → Option (Node V)
  | (_,[]) => none
  | (v,u::xs) => by
    classical
    exact if child u v then some (u,xs) else none

theorem children (child : Rel V) (p : V → Prop) (i : Node V) :
    (∃ j, parent child j = some i ∧ p j.1) ↔ ∃ y, child i.1 y ∧ p y := by
  classical
  constructor
  · rintro ⟨⟨y,_|⟨x,xs⟩⟩,h,k⟩
    · contradiction
    simp only [parent] at h
    split at h
    next e => cases h; exact ⟨_,e,k⟩
    contradiction
  rintro ⟨y,h,k⟩
  exact ⟨(y,i.1::i.2),by simp [parent,h],k⟩

abbrev Arena (V : Type) := Mark (Node V)
def start (V : Type) : State Bool (Arena V) := pairs (fun _ => True)

noncomputable def game (child : Rel V) := network (parent child)

theorem pruning [Nonempty I] (child : Rel V) (h : Horizon I) :
    stage (game child) (start V) h = pairs (fun i => live child h i.1) := by
  induction h with
  | now => rfl
  | later a ih =>
    rw [stage,ih,game,tickPair]
    congr 1
    funext i
    simp only [children,live]
  | limit f ih =>
    funext s x y
    simp only [stage,ih,pairs,live]
    obtain ⟨j⟩ := ‹Nonempty I›
    apply propext
    constructor
    · intro e
      refine ⟨(e j).1,(e j).2.1,?_⟩
      by_cases b : x.bit = y.bit
      · exact .inl b
      exact .inr ⟨((e j).2.2.resolve_left b).1,fun a => ((e a).2.2.resolve_left b).2⟩
    rintro ⟨k,l,r⟩ a
    exact ⟨k,l,r.imp_right fun d => ⟨d.1,d.2 a⟩⟩

def root (v : V) (b : Bool) : Arena V := ⟨true,(v,[]),b⟩

theorem rootLive [Nonempty I] (child : Rel V) (h : Horizon I) (v : V) :
    stage (game child) (start V) h true (root v false) (root v true) ↔ live child h v := by
  rw [pruning]
  simp [pairs,root]

/-- Fix a nonempty branching type. A single two-link network strictly
improves after every observation stage describable with this type. -/
theorem unbounded [Nonempty I] (h : Horizon I) :
    let atStage := stage (game (Horizon.branch (I:=I))) (start (Horizon I)) (I:=I)
    atStage h ≠ atStage (.later h) := by
  dsimp only
  intro e
  have k := (rootLive Horizon.branch h h).mpr h.present
  rw [e] at k
  exact h.strict ((rootLive _ _ _).mp k)

end Koto.Telltale
