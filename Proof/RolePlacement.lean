import Proof.RoleGuard

namespace Koto.Link.Buffered.RoleGuard
open QueuedReplacement (view Equivalent)

variable {n : Nat}

/-- Observations include the wire and every local view after every prefix.
The code at the two destinations can differ. -/
def Preserves (old next : Capacity) (s d : Room n) : Prop :=
  ∀ w, (∀ {f}, Run old s w f → ∃ g, Run next d w g ∧ f.queues = g.queues ∧
      ∀ i, view (f.roles i) = view (g.roles i)) ∧
    (∀ {g}, Run next d w g → ∃ f, Run old s w f ∧ f.queues = g.queues ∧
      ∀ i, view (f.roles i) = view (g.roles i))

/-- A change of capacity alone can block a prefix but cannot change its result. -/
private theorem replay {old next} {s u : Room n} {w}
    (path : Run old s w u) (possible : ∃ v, Run next s w v) : Run next s w u := by
  obtain ⟨v,other⟩ := possible
  obtain ⟨legal,fifo,localRuns⟩ := (run_iff ..).mp path
  have queue := ((run_iff ..).mp other).2.1
  have same : v.queues = u.queues := funext fun r =>
    (queue_after queue r).trans (queue_after fifo r).symm
  exact (run_iff ..).mpr ⟨legal,same ▸ queue,localRuns⟩

private theorem rest {old next} {s u : Room n} {w}
    (same : ∀ z, (∃ f, Run old s z f) ↔ ∃ g, Run next s z g)
    (endHere : Run old s w u ∧ Stopped old u) : Run next s w u ∧ Stopped next u := by
  have changed := replay endHere.1 ((same w).mp ⟨_,endHere.1⟩)
  refine ⟨changed,?_⟩
  intro e t step
  obtain ⟨_,longer⟩ := (same (w ++ [e])).mpr ⟨t,changed.append (.cons step .nil)⟩
  obtain ⟨_,_,len,_⟩ := complete_prefix longer endHere.1 endHere.2
  simp only [List.length_append,List.length_singleton] at len
  omega

/-- Once all role checks hold, changing code and widths together preserves
all prefix observations exactly when the width change alone is transparent.
No progress or final return is required. -/
theorem resize_iff {old next : Capacity} {s : Room n} {dest : Network n}
    (agree : ∀ i : Fin n, Equivalent (fun j => s.queues (j,i)) (s.roles i) (dest i)) :
    Preserves old next s ⟨dest,s.queues⟩ ↔ SameBehavior old next s s := by
  have atNext := install (cap := next) (s := s) (dest := dest) agree
  constructor
  · intro changed
    have words (w) : (∃ f, Run old s w f) ↔ ∃ g, Run next s w g := by
      constructor
      · rintro ⟨_,run⟩
        obtain ⟨_,newRun,_⟩ := (changed w).1 run
        obtain ⟨g,path,_⟩ := (atNext w).2 newRun
        exact ⟨g,path⟩
      · rintro ⟨_,run⟩
        obtain ⟨_,newRun,_⟩ := (atNext w).1 run
        obtain ⟨f,path,_⟩ := (changed w).2 newRun
        exact ⟨f,path⟩
    exact ⟨words,fun _ _ => ⟨rest words,rest (fun w => (words w).symm)⟩⟩
  · intro same w
    constructor
    · exact fun run => (atNext w).1 (replay run ((same.1 w).mp ⟨_,run⟩))
    · intro g run
      obtain ⟨f,path,qs,vs⟩ := (atNext w).2 run
      exact ⟨f,replay path ((same.1 w).mpr ⟨_,path⟩),qs,vs⟩

/-- The old room determines the entire admissible interval on every
route, even when all endpoint programs change at the same cut. -/
theorem placement_iff {old next : Capacity} {s : Room n} {dest : Network n}
    (fits : Fits old s.queues)
    (agree : ∀ i : Fin n, Equivalent (fun j => s.queues (j,i)) (s.roles i) (dest i)) :
    Fits next s.queues ∧ Preserves old next s ⟨dest,s.queues⟩ ↔
      ∀ r, (∀ u, Reachable old s u → (u.queues r).length ≤ next r) ∧
        (UnderPressure old s r → next r ≤ old r) := by
  rw [resize_iff agree,capacity_iff s fits]

end Koto.Link.Buffered.RoleGuard
