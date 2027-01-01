import HelmChange

/-! Contexts observe the first requested publications at each site.
Their predicates may relate all of those lists. The private labels
and extra actions of an implementation remain unobservable. -/
namespace Koto.HelmContract
open HelmHead HelmTrace HelmSolve HelmJoin HelmChange
variable {I O S V : Type} [DecidableEq I] (see : O → Option V)

def marks (a : O) := (see a).isSome
def out (i : I) (xs : List (I × O)) := (view i xs).filterMap see
def window (g : List I) (xs : List (I × O)) (i : I) := (out see i xs).take (g.count i)

variable {g : List I} {xs ys : List (I × O)} {f : Code I O S}
  {s t u : S} {n : Nat}

theorem counts (i : I) :
    (due (marks see) g xs).count i = g.count i - (out see i xs).length := by
  induction xs generalizing g with
  | nil => simp [due,out,view]
  | cons e xs ih =>
    obtain ⟨j,b⟩ := e
    rw [show due (marks see) g ((j,b)::xs) = due (marks see) (pay (marks see) g (j,b)) xs from rfl,ih]
    by_cases h : j = i
    · subst j
      cases e : see b <;> simp [out,view,pay,marks,e] <;> omega
    cases e : see b <;> simp [out,view,pay,marks,e,Ne.symm h]

theorem enough (h : due (marks see) g xs = []) (i : I) :
    g.count i ≤ (out see i xs).length := by
  have k := counts see (g:=g) (xs:=xs) i
  rw [h,List.count_nil] at k
  omega

theorem settled (h : due (marks see) g xs = []) (ys) :
    window see g (xs ++ ys) = window see g xs := by
  funext i
  have v : out see i (xs ++ ys) = out see i xs ++ out see i ys := by simp [out,view]
  rw [window,window,v,List.take_append_of_le_length (enough see h i)]

/-- A single successful finite completion settles all other
executions of the same demand, even with arbitrary extra work. -/
theorem independent (law : Laws f) (x : Covers f (marks see) s g xs t)
    (y : Covers f (marks see) s g ys u) : window see g xs = window see g ys := by
  obtain ⟨rs,qs,_,_,_,sh,_⟩ := join law x.1 y.1
  rw [← settled see x.2 qs,← settled see y.2 rs]
  funext i
  simp only [window,out,same sh]

theorem context (law : Laws f) (P : (I → List V) → Prop) :
    (∃ xs t, solve f (marks see) n s g = some (xs,t) ∧ P (window see g xs)) ↔
    ∃ xs t, Covers f (marks see) s g xs t ∧ xs.length ≤ n ∧ P (window see g xs) := by
  constructor
  · rintro ⟨xs,t,h,p⟩
    exact ⟨_,_,(least law h).1,(least law h).2.1,p⟩
  rintro ⟨xs,t,w,l,p⟩
  obtain ⟨ys,u,e⟩ := complete law w l
  exact ⟨_,_,e,(independent see law w (least law e).1) ▸ p⟩

/-- Append the new version's projected results after the executing
prefix. Any old and new witnesses can be used at a switch. -/
theorem split (g : List I) (xs ys : List (I × O)) (i : I) :
    window see g (xs ++ ys) i =
    window see g xs i ++ window see (due (marks see) g xs) ys i := by
  have v : out see i (xs ++ ys) = out see i xs ++ out see i ys := by simp [out,view]
  simp only [window,counts,v,List.take_append]

variable {a b : Frame I O S} (e : Interval (marks see) a b)

def Matches (a : Frame I O S) (obs : I → List V) :=
  ∃ xs t, Covers a.code (marks see) a.state a.need xs t ∧ window see a.need xs = obs

def Sound (e : Interval (marks see) a b) :=
  ∃ xs t ys u,
    Covers a.code (marks see) e.finish b.need xs t ∧
    Covers b.code (marks see) b.state b.need ys u ∧
    window see b.need xs = window see b.need ys

theorem checkpoint (ok : Sound see e) {obs} (p : Matches see b obs) :
    Matches see a (fun i => window see a.need e.actions i ++ obs i) := by
  obtain ⟨xs,t,ys,u,w,h,eq⟩ := ok
  obtain ⟨zs,z,r,rfl⟩ := p
  refine ⟨e.actions ++ xs,t,⟨append e.ran w.1,?_⟩,?_⟩
  · rw [due,List.foldl_append]
    have d := w.2
    rw [e.balance] at d
    exact d
  funext i
  rw [split,e.balance.symm,eq,independent see b.law h r]


/-- Construct an admissible switch by running the replacement just
once, using the work of the old normal execution as the new bound. -/
def replace (r : Run a.code a.state xs t) (balance : b.need = due (marks see) a.need xs)
    {old new s' t'} (p : solve a.code (marks see) n t b.need = some (old,s'))
    (q : solve b.code (marks see) old.length b.state b.need = some (new,t')) :
    Interval (marks see) a b where
  actions := xs
  finish := t
  ran := r
  balance := balance
  exchange := by
    intro k h
    obtain ⟨zs,_,c,l⟩ := (HelmSolve.exact a.law).mp h
    obtain ⟨_,_,len,_⟩ := factor a.law p c
    have size := (least b.law q).2.1
    exact complete b.law (least b.law q).1 (by omega)

theorem check (r : Run a.code a.state xs t) (balance : b.need = due (marks see) a.need xs)
    {old new s' t'} (p : solve a.code (marks see) n t b.need = some (old,s'))
    (q : solve b.code (marks see) old.length b.state b.need = some (new,t')) :
    Sound see (replace (a:=a) (b:=b) see r balance p q) ↔
      window see b.need old = window see b.need new := by
  have h := (least a.law p).1
  have k := (least b.law q).1
  constructor
  · rintro ⟨_,_,_,_,m,u,eq⟩
    exact (independent see a.law h m).trans (eq.trans (independent see b.law u k))
  exact fun z => ⟨_,_,_,_,h,k,z⟩


theorem compose (a : Nat → Frame I O S)
    (edge : ∀ k, Interval (marks see) (a k) (a (k+1)))
    (ok : ∀ k, Sound see (edge k)) (history : Nat → List (I × O))
    (log : ∀ k, history (k+1) = history k ++ (edge k).actions)
    (start : history 0 = []) (k : Nat) (done : (a k).need = []) :
    Matches see (a 0) (window see (a 0).need (history k)) := by
  suffices ∀ m i, i+m = k → ∃ xs, history k = history i ++ xs ∧
      Matches see (a i) (window see (a i).need xs) by
    obtain ⟨xs,h,p⟩ := this k 0 (by omega)
    rw [start,List.nil_append] at h
    exact h.symm ▸ p
  intro m
  induction m with
  | zero =>
    intro i l
    rw [show i = k by omega]
    exact ⟨[],by simp,[],_,⟨.nil _,done⟩,rfl⟩
  | succ m ih =>
    intro i l
    obtain ⟨ys,h,q⟩ := ih (i+1) (by omega)
    have p := checkpoint see (edge i) (ok i) q
    rw [log,List.append_assoc] at h
    refine ⟨_,h,?_⟩
    have u := funext (split see (a i).need (edge i).actions ys)
    rw [u,← (edge i).balance]
    exact p

end Koto.HelmContract
