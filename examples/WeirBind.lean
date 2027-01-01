import WeirRun

/-! A receiver can install at a specified read count without surveying
its pipes. The maximal cut also proves that every listed commitment
is needed for a change covering all such prefixes. -/
namespace Koto.WeirBind
open RippleClock RippleCut RipplePorts WeirWindow WeirRepair WeirMachine

def frontier (lo : Code) (k n : Nat) :=
  (List.range n).filter fun r => decide (lo r ≤ k ∧ k ≤ r)

def reserve (lo : Code) (k n : Nat) (old : Code) :=
  (frontier lo k n).map fun r => (r,old r)

theorem reserved (lo : Code) (k n : Nat) (old : Code) (x : Pin) :
    x ∈ reserve lo k n old ↔ Region k n x.1 ∧ lo x.1 ≤ k ∧ old x.1 = x.2 := by
  rcases x with ⟨r,j⟩
  simp [reserve,frontier,Region]
  constructor
  · rintro ⟨i,⟨lt,a,b⟩,rfl,e⟩
    exact ⟨⟨b,lt⟩,a,e⟩
  rintro ⟨⟨b,lt⟩,a,e⟩
  exact ⟨r,⟨lt,a,b⟩,rfl,e⟩

variable {A V W R : Type} [DecidableEq A]

def Count (s : Seen (Event A)) (d : A) (k : Nat) :=
  ∀ r, s (.take r d) ↔ r < k

theorem observed (p : Program A V W R) (a : Bank p) {x s}
    (rel : Related (install p a) x s) (d : A) : Count s d (x.pc d / 2) := by
  intro r
  rw [rel.cursor,rank,site]
  omega

theorem crossing (src : Nat → A → A) (d : A) (k n : Nat) (r : Nat) :
    (∃ s, Closed (Dep src) s ∧ Sub s (before n) ∧ Count s d k ∧ pending src d s r) →
      r < n ∧ Across src d k r := by
  rintro ⟨s,cl,sub,count,posted,notTaken⟩
  refine ⟨sub _ posted,?_,Nat.le_of_not_gt fun lt => notTaken ((count _).mpr lt)⟩
  exact Nat.le_of_not_gt fun lt => Nat.lt_irrefl k
    ((count _).mp (forced _ _ _ cl posted k lt))

theorem sharp (src : Nat → A → A) (d : A) (k n : Nat) (_h : k ≤ n)
    (xs : List A) (all : ∀ i, i ∈ xs) (old new : Code) :
    Keeps (reserve (left src d) k n old) new ↔
      ∀ s es, Steps (Dep src) empty es s → Sub s (before n) → Count s d k →
        ∀ r, pending src d s r → new r = old r := by
  constructor
  · intro fixed s es run sub count r pendingAt
    have cl := closed (s:=empty) (fun _ _ dead _ => False.elim dead) run
    obtain ⟨lt,a,b⟩ := crossing src d k n r ⟨s,cl,sub,count,pendingAt⟩
    exact fixed (r,old r) ((reserved _ _ _ _ _).mpr ⟨⟨b,lt⟩,a,rfl⟩)
  intro allCuts x mem
  obtain ⟨⟨b,lt⟩,a,eq⟩ := (reserved _ _ _ _ _).mp mem
  obtain ⟨es,_,run,_⟩ := attain src d xs all n k
  have sub : Sub (maximal src d n k) (before n) := by
    intro e u; cases e <;> exact u.1
  have count : Count (maximal src d n k) d k := by
    intro r
    simp [maximal,clock];omega
  exact (allCuts _ _ run sub count _ ((live _ _ _ _ _).mpr ⟨lt,a,b⟩)).trans eq

theorem switch (p : Program A V W R) (a : Bank p) {x s} (d : A) (k n q : Nat)
    (rel : Related (install p a) x s) (sub : Sub s (before n)) (count : Count s d k)
    (room : RippleWidth.tail (p.guaranteed d) n k ≤ q)
    (retained : ∀ r, Region k n r → p.guaranteed d r ≤ k → (a d).val r < q) :
    let lo := p.guaranteed d
    let pins := reserve lo k n (a d).val
    ∃ b : Bank p, keep p s a b ∧ (∀ i, i ≠ d → b i = a i) ∧
      (∀ r, Region k n r → (b d).val r = rebuild lo k n pins r) ∧
      Inside (b d).val k n q ∧ AllWindows lo k n (b d).val := by
  let lo := p.guaranteed d
  let pins := reserve lo k n (a d).val
  have bound (z) (mem : z ∈ pins) : Locks lo k n q z := by
    obtain ⟨rg,le,eq⟩ := (reserved _ _ _ _ _).mp mem
    exact ⟨rg,le,eq ▸ retained _ rg le⟩
  have agree : Agree pins := by
    intro u hu v hv
    have valid : Valid lo k n (a d).val := fun i j _ => (a d).property n i j
    unfold Twin
    rw [← ((reserved _ _ _ _ _).mp hu).2.2,← ((reserved _ _ _ _ _).mp hv).2.2]
    exact ⟨congrArg _,distinct _ _ _ _ _ valid _ _ (bound _ hu) (bound _ hv)⟩
  refine installOne p a d k n q pins bound ⟨_,(construct _ _ _ _ _ bound room agree).1⟩ ?_
  intro r pend
  obtain ⟨lt,u,v⟩ := crossing p.src d k n r ⟨s,rel.closed,sub,count,pend⟩
  exact (reserved _ _ _ _ _).mpr ⟨⟨v,lt⟩,Nat.le_trans (p.sound d r) u,rfl⟩

end Koto.WeirBind
