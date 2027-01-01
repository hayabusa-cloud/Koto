import HelmContract

/-! Dynamic matching language. Each local continuation consumes one
word. A sender knows that word and a receiver needs it. -/
namespace Koto.HelmPair
open HelmHead HelmCell HelmTrace HelmSolve HelmContract

structure Program (I X Y R : Type) where
  peer : Nat → I → I
  sends : Nat → I → Bool
  word : Nat → I → R → X
  react : Nat → I → R → X → Y × R

inductive Phase (Y R : Type) where
  | ready (epoch : Nat) (r : R)
  | result (epoch : Nat) (value : Y × R)

variable {I X Y R : Type} (p : Program I X Y R)

def lower : Local I Unit X Y (Phase Y R) := fun i state =>
  match state with
  | .ready n r =>
    let next x := Phase.result n (p.react n i r x)
    if p.sends n i then
      let x := p.word n i r
      .send (p.peer n i) () x (next x)
    else .read (p.peer n i) () next
  | .result n v => .give v.1 (.ready (n+1) v.2)

def beginAt (n : Nat) (z : I → R) : State I Unit X (Phase Y R) :=
  ⟨fun i => .ready n (z i),fun _ => []⟩

def reveal : Act I Unit X Y → Option Y
  | .give y => some y
  | _ => none

variable (n : Nat) (z : I → R)

def source (i : I) := if p.sends n i then i else p.peer n i
def token (i : I) := p.word n (source p n i) (z (source p n i))
def result (i : I) := p.react n i (z i) (token p n z i)

def Linked (i : I) :=
  p.sends n i = true ∧ p.sends n (p.peer n i) = false ∧ p.peer n (p.peer n i) = i

theorem separate {i} (r : Linked p n i) : i ≠ p.peer n i := by
  intro eq
  have h := r.2.1
  rw [← eq,r.1] at h
  contradiction

def pair (i : I) : List (I × Act I Unit X Y) :=
  let j := p.peer n i
  let x := p.word n i (z i)
  [(i,.send j () x),(j,.read i () x),(i,.give (result p n z i).1),(j,.give (result p n z j).1)]

variable [DecidableEq I] (cap : Wire I Unit → Nat)
  {s : State I Unit X (Phase Y R)}

theorem step (empty : ∀ k, s.mail k = []) (i : I) (r : Linked p n i)
    (room : 0 < cap (i,p.peer n i,()))
    (l : s.reg i = .ready n (z i)) (h : s.reg (p.peer n i) = .ready n (z (p.peer n i))) :
    ∃ t, Run (compile cap (lower p)) s (pair p n z i) t ∧ (∀ k, t.mail k = []) ∧
      ∀ k, t.reg k = if k = i ∨ k = p.peer n i then
        .ready (n+1) (result p n z k).2 else s.reg k := by
  let j := p.peer n i
  let x := p.word n i (z i)
  have ne := separate p n r
  have a : result p n z i = p.react n i (z i) x := by simp [result,token,source,r.1,x]
  have b : result p n z j = p.react n j (z j) x := by simp [result,token,source,r.2.1,r.2.2,x,j]
  let u := update (Y:=Y) s i (.send j () x) (.result n (result p n z i))
  let v := update (Y:=Y) u j (.read i () x) (.result n (result p n z j))
  let w := update (Y:=Y) v i (.give (result p n z i).1) (.ready (n+1) (result p n z i).2)
  let t := update (Y:=Y) w j (.give (result p n z j).1) (.ready (n+1) (result p n z j).2)
  refine ⟨t,.cons (t:=u) (fires.mpr ⟨.result n (result p n z i),?_,rfl⟩)
    (.cons (t:=v) (fires.mpr ⟨.result n (result p n z j),?_,rfl⟩)
    (.cons (t:=w) (fires.mpr ⟨.ready (n+1) (result p n z i).2,?_,rfl⟩)
    (.cons (fires.mpr ⟨.ready (n+1) (result p n z j).2,?_,rfl⟩) (.nil _)))),?_,?_⟩
  · simp [l,lower,r.1,inspect,empty,room,a,x]
  · simp [u,update,j,Ne.symm ne,h,lower,r.2.1,r.2.2,inspect,edit,empty]
    exact ⟨rfl,b.symm⟩
  · simp [v,u,update,j,ne,lower,inspect]
  · simp [w,v,update,j,Ne.symm ne,lower,inspect]
  · intro k
    simp only [t,w,v,u,update,edit,empty]
    split <;> rfl
  intro k
  by_cases e : k = i
  · subst k; simp [t,w,j,update,ne]
  by_cases d : k = j
  · subst k; simp [t,j,update]
  simp [t,w,v,u,update,d,e,show k ≠ p.peer n i from d]


def seats : List I → List I
  | [] => []
  | i::xs => i :: p.peer n i :: seats xs

def epoch (xs : List I) := xs.flatMap (pair p n z)

def Valid (xs : List I) :=
  (seats p n xs).Nodup ∧ ∀ i, i ∈ xs → Linked p n i ∧ 0 < cap (i,p.peer n i,())

theorem batch (xs : List I) (ok : Valid p n cap xs) (empty : ∀ k, s.mail k = [])
    (init : ∀ i, i ∈ seats p n xs → s.reg i = .ready n (z i)) :
    ∃ t, Run (compile cap (lower p)) s (epoch p n z xs) t ∧ (∀ k, t.mail k = []) ∧
      ∀ k, t.reg k = if k ∈ seats p n xs then .ready (n+1) (result p n z k).2 else s.reg k := by
  induction xs generalizing s with
  | nil => exact ⟨s,.nil _,empty,by simp [seats]⟩
  | cons i xs ih =>
    have a := ok.2 i (by simp)
    obtain ⟨u,r,e,g⟩ := step p n z cap empty i a.1 a.2
      (init _ (by simp [seats])) (init _ (by simp [seats]))
    have d := ok.1
    rw [seats,List.nodup_cons,List.nodup_cons] at d
    have start (k) (h : k ∈ seats p n xs) : u.reg k = .ready n (z k) := by
      have x : k ≠ i := fun eq => d.1 (by simp [← eq,h])
      have y : k ≠ p.peer n i := fun eq => d.2.1 (eq ▸ h)
      rw [g,ite_eq_right_iff.mpr (by simp [x,y]),init _ (by simp [seats,h])]
    obtain ⟨t,q,m,b⟩ := ih ⟨d.2.2,fun k h => ok.2 k (by simp [h])⟩ e start
    refine ⟨t,by rw [epoch,List.flatMap_cons]; exact append r q,m,?_⟩
    intro k
    simp only [b,g,seats,List.mem_cons]
    grind

def advance := fun i => (result p n z i).2

theorem wave (xs : List I) (ok : Valid p n cap xs) (full : ∀ k, k ∈ seats p n xs) :
    Run (compile cap (lower p)) (beginAt n z) (epoch p n z xs)
      (beginAt (n+1) (advance p n z)) := by
  obtain ⟨⟨r,q⟩,run,e,g⟩ := batch p n z cap (s:=beginAt n z) xs ok (fun _ => rfl) (fun _ _ => rfl)
  have a : r = fun i => Phase.ready (n+1) (advance p n z i) := by
    funext i
    exact (g i).trans (ite_eq_left (full i))
  have b : q = fun _ => [] := funext e
  subst r q
  exact run

end Koto.HelmPair
