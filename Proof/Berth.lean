import Proof.Travel

/-! Compile a restriction on each address and a budget into the least
fixed probe relation covering every admissible hidden deployment.
No finiteness or decidability assumption on the space of addresses. -/
namespace Koto.Berth
open Travel

variable {A H : Type} {R S : A → A → Prop} {x y z : A} {xs ys : List A}
  {b d : Nat} {cs : List (Cycle A)} {c : Cycle A}

/-- Departures, excluding the final vertex. -/
inductive Walk (R : A → A → Prop) : A → List A → A → Prop where
  | stop {x : A} : Walk R x [] x
  | step {x y z : A} {xs : List A} : R x y → Walk R y xs z → Walk R x (x::xs) z

theorem join (h : Walk R x xs y) (k : Walk R y ys z) :
    Walk R x (xs ++ ys) z := by
  induction h with
  | stop => exact k
  | step e _ ih => exact .step e (ih k)

private theorem dropLoop (h : Walk R x xs z) (m : y ∈ xs) (nd : xs.Nodup) :
    ∃ l, Walk R y l z ∧ l ⊆ xs ∧ l.Nodup ∧ l.length ≤ xs.length := by
  induction h with
  | stop => contradiction
  | step e p ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,.step e p,fun _ a => a,nd,Nat.le_refl _⟩
    obtain ⟨l,q,s,n,k⟩ := ih m (List.nodup_cons.mp nd).2
    exact ⟨l,q,fun _ a => List.mem_cons_of_mem _ (s a),n,Nat.le_succ_of_le k⟩

theorem simplify (h : Walk R x xs z) :
    ∃ l, Walk R x l z ∧ l.Nodup ∧ z ∉ l ∧ l.length ≤ xs.length := by
  induction h with
  | stop => exact ⟨[],.stop,by simp⟩
  | @step a j k t e _ ih =>
    by_cases eq : a = k
    · subst a; exact ⟨[],.stop,by simp⟩
    obtain ⟨l,q,n,off,len⟩ := ih
    by_cases m : a ∈ l
    · obtain ⟨u,f,s,g,d⟩ := dropLoop q m n
      exact ⟨u,f,g,fun v => off (s v),Nat.le_succ_of_le (Nat.le_trans d len)⟩
    exact ⟨a::l,.step e q,List.nodup_cons.mpr ⟨m,n⟩,
      fun v => (List.mem_cons.mp v).elim (Ne.symm eq) off,Nat.succ_le_succ len⟩

def Within (R : A → A → Prop) (d : Nat) (x y : A) :=
  ∃ xs, Walk R x xs y ∧ xs.length ≤ d

theorem zero : Within R 0 x y ↔ x = y := by
  constructor
  · rintro ⟨xs,h,l⟩
    cases h with
    | stop => rfl
    | step => simp at l
  rintro rfl; exact ⟨[],.stop,Nat.le_refl _⟩

theorem layer : Within R (d+1) x y ↔ x = y ∨ ∃ z, R x z ∧ Within R d z y := by
  constructor
  · rintro ⟨xs,h,l⟩
    cases h with
    | stop => exact .inl rfl
    | step e q => exact .inr ⟨_,e,_,q,Nat.le_of_succ_le_succ l⟩
  rintro (rfl|⟨_,e,_,h,l⟩)
  · exact ⟨[],.stop,Nat.zero_le _⟩
  exact ⟨_,.step e h,Nat.succ_le_succ l⟩

def Core (R : A → A → Prop) (b : Nat) (x y : A) :=
  x = y ∨ R x y ∧ ∃ xs, Walk R y xs x ∧ xs.length + 2 ≤ b

def Legal (R : A → A → Prop) (b : Nat) (cs : List (Cycle A)) :=
  Separate cs ∧ bill cs ≤ b ∧ ∀ c ∈ cs, ∀ x y, (x,y) ∈ turns c.walk → R x y

theorem budget : Core R (d+2) x y ↔ x = y ∨ R x y ∧ Within R d y x := by
  simp [Core,Within]


private theorem edges (p : Walk R x xs y) :
    ∀ i j, (i,j) ∈ turns (xs ++ [y]) → R i j := by
  induction p with
  | stop => simp [turns]
  | @step a k u t e p ih =>
    have next : ∃ l, t ++ [u] = k::l := by cases p <;> simp
    obtain ⟨l,q⟩ := next
    rw [q] at ih
    intro i j m
    simp only [List.cons_append,q,turns,List.tail_cons,List.zip_cons_cons,List.mem_cons,
      Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl⟩|m
    · exact e
    exact ih i j m

private theorem walkOf (ok : ∀ i j, (i,j) ∈ turns (xs ++ [z]) → R i j) :
    Walk R ((xs ++ [z]).head (by simp)) xs z := by
  induction xs with
  | nil => exact .stop
  | cons a t ih =>
    have nn : ∃ k ks, t ++ [z] = k::ks := by cases t <;> simp
    obtain ⟨k,ks,eq⟩ := nn
    have tail : ∀ i j, (i,j) ∈ turns (t ++ [z]) → R i j := by
      intro i j m
      rw [List.cons_append,eq] at ok
      rw [eq] at m
      exact ok i j (List.mem_cons_of_mem _ m)
    apply Walk.step _ (ih tail)
    simp only [List.cons_append,eq,List.head_cons] at ok ⊢
    exact ok a k (by simp [turns])

private theorem returns {z' : A} (p : Walk R z xs z') (q : Walk R z' ys z)
    (m : (x,y) ∈ turns (xs ++ [z'])) :
    ∃ l, Walk R y l x ∧ l.length + 1 = xs.length + ys.length := by
  induction p generalizing ys with
  | stop => simp [turns] at m
  | @step a k u t e p ih =>
    have next : ∃ l, t ++ [u] = k::l := by cases p <;> simp
    obtain ⟨l,h⟩ := next
    rw [List.cons_append,h] at m
    rcases List.mem_cons.mp m with eq|m
    · cases eq
      exact ⟨_,join p q,by simp;omega⟩
    have mem : (x,y) ∈ turns (t ++ [u]) := by rw [h];exact m
    obtain ⟨v,w,len⟩ := ih (join q (.step e .stop)) mem
    exact ⟨v,w,by simp at len ⊢;omega⟩

private theorem portion (m : c ∈ cs) : c.cells.length + 1 ≤ bill cs := by
  induction cs with
  | nil => contradiction
  | cons q cs ih =>
    rcases List.mem_cons.mp m with rfl|m
    · simp [bill];omega
    have l := ih m
    simp [bill] at l ⊢;omega

theorem permitted (ok : Legal R b cs) (m : c ∈ cs) (e : (x,y) ∈ turns c.walk) :
    Core R b x y := by
  have closed : Walk R c.first c.cells c.first := walkOf (xs := c.cells) (ok.2.2 c m)
  obtain ⟨l,h,d⟩ := returns closed .stop e
  have lim := Nat.le_trans (portion m) ok.2.1
  exact .inr ⟨ok.2.2 c m x y e,l,h,by simp at d;omega⟩

theorem support (ok : Legal R b cs) (r : Route cs x y) : Core R b x y := by
  rcases r with eq|⟨c,m,e⟩
  · exact .inl eq
  exact permitted ok m e

/-- A request never needs extra cycles. Prune the return path and
start the exchange at the requester, even when the budget is tight. -/
theorem witness (yes : Core R b x y) (ne : x ≠ y) :
    ∃ zs, Legal R b [⟨x,y,zs⟩] := by
  obtain ⟨e,xs,h,d⟩ := yes.resolve_left ne
  obtain ⟨l,q,n,off,len⟩ := simplify h
  cases q with
  | stop => contradiction
  | @step _ j _ rest f p =>
    refine ⟨rest,?_,?_,?_⟩
    · simpa [Separate,Cycle.cells] using List.nodup_cons.mpr ⟨off,n⟩
    · simp [bill,Cycle.cells] at len ⊢;omega
    intro c m
    have eq := List.mem_singleton.mp m
    subst c
    exact edges (.step e (.step f p))

theorem exact : Core R b x y ↔ ∃ cs, Legal R b cs ∧ Route cs x y := by
  constructor
  · intro yes
    by_cases h : x = y
    · exact ⟨[],by simp [Legal,Separate,bill],.inl h⟩
    obtain ⟨l,ok⟩ := witness yes h
    exact ⟨_,ok,.inr ⟨_,List.mem_cons_self,List.mem_cons_self⟩⟩
  rintro ⟨_,ok,h⟩;exact support ok h

def meet (R S : A → A → Prop) : A → A → Prop := fun i j => R i j ∧ S i j

theorem legalMeet : Legal (meet R S) b cs ↔ Legal R b cs ∧ Legal S b cs := by
  constructor
  · rintro ⟨n,l,h⟩
    exact ⟨⟨n,l,fun _ m _ _ e => (h _ m _ _ e).1⟩,⟨n,l,fun _ m _ _ e => (h _ m _ _ e).2⟩⟩
  rintro ⟨⟨n,l,h⟩,_,_,g⟩
  exact ⟨n,l,fun _ m _ _ e => ⟨h _ m _ _ e,g _ m _ _ e⟩⟩

private theorem strictAux {t : List A}
    (nd : (x::t).Nodup) (endNe : t ≠ [] ∨ x ≠ z) (off : z ∉ t)
    (loop : (y,y) ∈ turns (x::(t ++ [z]))) : False := by
  induction t generalizing x with
  | nil =>
    simp [turns] at loop
    exact endNe.elim (· rfl) (fun h => h (loop.1.symm.trans loop.2))
  | cons j t ih =>
    obtain ⟨fresh,n⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp loop with e|e
    · exact fresh (List.mem_cons.mpr (.inl ((Prod.mk.inj e).1.symm.trans (Prod.mk.inj e).2)))
    simp only [List.mem_cons,not_or] at off
    exact ih n (.inr (Ne.symm off.1)) off.2 e

private theorem cycleND (sep : Separate cs) (m : c ∈ cs) : c.cells.Nodup := by
  induction cs with
  | nil => contradiction
  | cons q cs ih =>
    obtain ⟨n,d,_⟩ := List.nodup_append.mp sep
    rcases List.mem_cons.mp m with rfl|m
    · exact n
    exact ih d m

theorem strict (sep : Separate cs) (m : c ∈ cs) (e : (x,y) ∈ turns c.walk) : x ≠ y := by
  rintro rfl
  have nd := cycleND sep m
  exact strictAux nd (.inl (List.cons_ne_nil _ _)) (List.nodup_cons.mp nd).1 e

/-- One may forget all unusable edges before receiving tighter offers. -/
theorem normalized (le : d ≤ b) : Legal (Core R b) d cs ↔ Legal R d cs := by
  constructor
  · rintro ⟨n,p,h⟩
    exact ⟨n,p,fun _ m _ _ e => ((h _ m _ _ e).resolve_left (strict n m e)).1⟩
  rintro ⟨n,p,h⟩
  exact ⟨n,p,fun _ m _ _ e => permitted ⟨n,Nat.le_trans p le,h⟩ m e⟩

theorem idem (le : d ≤ b) : Core (Core R b) d = Core R d := by
  funext i j
  apply propext
  simp only [exact,normalized le]

theorem link {u : Nat} (a : d ≤ b) (s : d ≤ u) :
    Core (meet (Core R b) (Core S u)) d = Core (meet R S) d := by
  funext i j
  apply propext
  simp only [exact,legalMeet,normalized a,normalized s]

def Accept (R : A → A → Prop) (b : Nat) (x : A) :=
  ∃ cs, Legal R b cs ∧ ∃ y, x ≠ y ∧ Route cs x y

private theorem departure (m : (x,y) ∈ turns (xs ++ [z])) : x ∈ xs := by
  induction xs with
  | nil => simp [turns] at m
  | cons a t ih =>
    cases t with
    | nil => simp [turns] at m;exact List.mem_cons.mpr (.inl m.1)
    | cons b l =>
      rcases List.mem_cons.mp m with e|e
      · exact List.mem_cons.mpr (.inl (Prod.mk.inj e).1)
      exact List.mem_cons_of_mem _ (ih e)

/-- Contexts only tighten permissions and work. Observing one bit,
whether a specified occupant may move at all, suffices for separation. -/
theorem contextual :
    Core R b = Core S b ↔
    ∀ T d, d ≤ b → ∀ x, Accept (meet R T) d x ↔ Accept (meet S T) d x := by
  constructor
  · intro eq T d le x
    have h : ∀ cs, Legal R d cs ↔ Legal S d cs := by
      intro cs
      rw [← normalized (R := R) le,eq,normalized le]
    simp only [Accept,legalMeet,h]
  intro same
  suffices sub : ∀ {P Q : A → A → Prop},
      (∀ T d, d ≤ b → ∀ x, Accept (meet P T) d x → Accept (meet Q T) d x) →
      ∀ x y, Core P b x y → Core Q b x y by
    funext i j
    exact propext ⟨sub (fun T d k x => (same T d k x).mp) i j,
      sub (fun T d k x => (same T d k x).mpr) i j⟩
  intro P Q inc i j yes
  by_cases eq : i = j
  · exact .inl eq
  let T := fun a v : A => a = i → v = j
  obtain ⟨zs,ok⟩ := witness yes eq
  have restriction : Legal T b [⟨i,j,zs⟩] := by
    refine ⟨ok.1,ok.2.1,?_⟩
    intro c m a v e k
    have h := List.mem_singleton.mp m
    subst c a
    rcases List.mem_cons.mp e with e|e
    · exact (Prod.mk.inj e).2
    have n := (List.nodup_cons.mp (cycleND ok.1 m)).1
    exact False.elim (n (departure (xs := j::zs) (z := i) e))
  obtain ⟨cs,h,v,n,p⟩ := inc T b (Nat.le_refl _) i
    ⟨_,legalMeet.mpr ⟨ok,restriction⟩,j,eq,.inr ⟨_,List.mem_cons_self,List.mem_cons_self⟩⟩
  obtain ⟨c,m,e⟩ := p.resolve_left n
  have id := (h.2.2 c m i v e).2 rfl
  subst v
  exact permitted (legalMeet.mp h).1 m e

theorem refusal (ne : x ≠ y) (allowed : R x y) :
    ¬Core R (b+2) x y ↔ ¬Within R b y x := by
  simp [budget,ne,allowed]

/-- Every return path has at least the descent in a feasible potential. -/
theorem distance (v : A → Nat) (localBound : ∀ i j, R i j → v i ≤ v j + 1)
    (p : Walk R x xs y) : v x ≤ v y + xs.length := by
  induction p with
  | stop => simp
  | step e _ ih =>
    have := localBound _ _ e
    simp only [List.length_cons]
    omega

variable [DecidableEq A] [DecidableEq H]

/-- A minimum certificate for a requested move. Competing programs
may realize any permitted completion and may have extra registers. -/
theorem minimum (ne : x ≠ y) {rest : List A}
    (ok : Legal R b [⟨x,y,rest⟩]) (v : A → Nat) (endAt : v x = 0)
    (bound : ∀ i j, R i j → v i ≤ v j + 1) (tight : v y = rest.length + 1)
    (h : H) {ops : List (Op A H)} {limit : Nat}
    (alt : Legal R limit cs) (want : Route cs x y) (done : Installs cs (run start ops)) :
    Installs [⟨x,y,rest⟩] (run start (compile [⟨x,y,rest⟩] h)) ∧
      (compile [⟨x,y,rest⟩] h).length ≤ ops.length := by
  have less : Legal R (bill cs) cs := ⟨alt.1,Nat.le_refl _,alt.2.2⟩
  obtain ⟨_,l,p,d⟩ := (support less want).resolve_left ne
  have := distance v bound p
  have low := lower alt.1 done.1
  refine ⟨install ok.1 h,?_⟩
  simp [cost,bill,Cycle.cells] at *;omega

/-- Least fixed address set when clients do not receive a choice
announcement and must cover every shared occurrence of a token. -/
theorem uniform (h : H) :
    (∀ cs, Legal R b cs → Corridor S start (compile cs h)) ↔
      ∀ x y, Core R b x y → S x y := by
  constructor
  · intro k x y edge
    obtain ⟨cs,ok,p⟩ := exact.mp edge
    exact (exactRoutes ok.1 h).mp (k _ ok) _ _ p
  exact fun k cs ok => (exactRoutes ok.1 h).mpr (fun _ _ p => k _ _ (support ok p))

variable {X V : Type}

theorem hidden (ok : Legal R b cs) (h : H) (view : X → A → V) (s : X) :
    Ready (Core R b) view (run start (compile cs h)) (load view s (compile cs h)) :=
  ⟨owner,rfl,(uniform h).mpr (fun _ _ k => k) cs ok,rfl,(install ok.1 h).2.2⟩

def Prefix (R : A → A → Prop) (b : Nat) (p : Table A Unit) :=
  ∃ cs l t, Legal R b cs ∧ compile cs () = l ++ t ∧ run start l = p

theorem possible :
    Core R b x y ↔ ∃ p, Prefix R b p ∧ p (.inl y) = some x := by
  constructor
  · intro yes
    by_cases eq : x = y
    · subst y
      exact ⟨start,⟨[],[],[],by simp [Legal,Separate,bill],rfl,rfl⟩,rfl⟩
    obtain ⟨l,ok⟩ := witness yes eq
    exact ⟨_,⟨_,compile [⟨x,y,l⟩] (),[],ok,(List.append_nil _).symm,rfl⟩,
      (install ok.1 ()).1 _ List.mem_cons_self _ _ List.mem_cons_self⟩
  rintro ⟨_,⟨cs,l,t,ok,e,rfl⟩,p⟩
  exact support ok (probes ok.1 () l t e _ _ p)

variable {G : Type}

/-- Separate rollout decisions, including arbitrary pauses. Each cohort
sees one common prefix. Different cohorts can use unrelated programs. -/
def Independent (R : A → A → Prop) (b : Nat) (g : A → G) :=
  ∀ p : G → Table A Unit, (∀ i, Prefix R b (p i)) →
    ∀ x y j, p (g x) (.inl j) = some x → p (g y) (.inl j) = some y → x = y

theorem coordination (g : A → G) :
    Independent R b g ↔ ∀ x y, Core R b x y → g x = g y := by
  classical
  constructor
  · intro free x y edge
    obtain ⟨p,ready,hit⟩ := possible.mp edge
    apply Classical.byContradiction
    intro neq
    let choose := fun i => if i = g x then p else start
    have ok : ∀ i, Prefix R b (choose i) := by
      intro i
      unfold choose
      split
      · exact ready
      exact ⟨[],[],[],by simp [Legal,Separate,bill],rfl,rfl⟩
    have a : choose (g x) (.inl y) = some x := by simpa [choose] using hit
    have c : choose (g y) (.inl y) = some y := by simp [choose,Ne.symm neq,start]
    exact neq (congrArg g (free choose ok x y y a c))
  intro all p ok x y j a c
  have hx := all x j (possible.mpr ⟨_,ok _,a⟩)
  have hy := all y j (possible.mpr ⟨_,ok _,c⟩)
  rw [hx] at a
  rw [hy] at c
  exact Option.some.inj (a.symm.trans c)

end Koto.Berth
