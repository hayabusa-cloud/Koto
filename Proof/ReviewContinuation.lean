import Proof.ReviewComparison

/-! What an independently supplied callback can expose to the counted review receiver. -/

namespace Koto.OpenHandler.Discard.Recursive

namespace Source

def choice (left right : Source A) : Source A :=
  ⟨left.permits ∧ right.permits,fun w b => left.cut w b ∨ right.cut w b⟩

/-- A cut can still be waiting in the first callback. Normal return admits
    the handoff to the second callback, which supplies the final boundary. -/
def sequence (left right : Source A) : Source A :=
  ⟨left.permits ∧ right.permits,fun w b =>
    (b = .pending ∧ ∃ e, left.cut w e) ∨
    ∃ u v, w = u ++ v ∧ left.cut u .returned ∧ right.cut v b⟩

end Source

namespace ReviewContext
open ReviewDepth
variable {A : Type} [DecidableEq A] (p : ResumedClose.Probe A)

theorem returned_cut (w : List A) (n : Nat) :
    exposed p n w .returned = true ↔ n ≤ w.count p.review := by
  induction w generalizing n with
  | nil => cases n <;> simp [exposed]
  | cons a w ih => cases n <;> by_cases h : a = p.review <;> simp [exposed,h,ih]

private theorem enough (w : List A) (n : Nat) (b : Boundary) :
    exposed p n w b = true → n ≤ w.count p.review := by
  induction w generalizing n with
  | nil => cases n <;> simp [exposed]
  | cons a w ih =>
    cases n with
    | zero => simp
    | succ n =>
      by_cases same : a = p.review
      · simpa [exposed,same] using ih n
      · simpa [exposed,same] using ih (n+1)

private theorem saved_append (u v : List A) (n : Nat) :
    exposed p n (u ++ v) .pending =
      (exposed p n u .pending || exposed p (n-u.count p.review) v .pending) := by
  induction u generalizing n with
  | nil => cases n <;> simp [exposed]
  | cons a u ih =>
    cases n with
    | zero => simp [exposed,Bool.or_assoc,show (Boundary.pending == .returned) = false by rfl]
    | succ n => by_cases h : a = p.review <;> simp [exposed,h,ih]

/-- The thresholds for an internal stop and for actually reaching the next callback. -/
def Stops (s : Source A) (n : Nat) : Prop :=
  ∃ w b, s.cut w b ∧ exposed p n w .pending = true

def Returns (s : Source A) (n : Nat) : Prop :=
  ∃ w, s.cut w .returned ∧ n ≤ w.count p.review

/-- A returning path passes the still-unanswered portion of the threshold
    to the continuation. An internal stop can witness the threshold directly. -/
def transfer (s : Source A) (k : Nat → Prop) (n : Nat) : Prop :=
  Stops p s n ∨ ∃ w, s.cut w .returned ∧ k (n-w.count p.review)

def Down (k : Nat → Prop) : Prop := ∀ ⦃n m⦄, n ≤ m → k m → k n

theorem stops_down (s : Source A) : Down (Stops p s) := by
  intro n m le
  induction le with
  | refl => exact id
  | step _ ih =>
    rintro ⟨w,b,h,seen⟩
    exact ih ⟨w,b,h,lower p _ _ _ seen⟩

theorem transfer_down (s : Source A) {k : Nat → Prop} (down : Down k) : Down (transfer p s k) := by
  intro n m le
  rintro (hit | ⟨w,cut,rest⟩)
  · exact .inl (stops_down p s le hit)
  · exact .inr ⟨w,cut,down (Nat.sub_le_sub_right le _) rest⟩

theorem sequence (s t : Source A) (k : Nat → Prop) (n : Nat) :
    transfer p (s.sequence t) k n ↔ transfer p s (transfer p t k) n := by
  constructor
  · rintro (⟨w,b,(⟨_,e,cut⟩ | ⟨u,v,rfl,left,right⟩),hit⟩ |
      ⟨w,(⟨bad,_⟩ | ⟨u,v,rfl,left,right⟩),next⟩)
    · exact .inl ⟨w,e,cut,hit⟩
    · rw [saved_append,Bool.or_eq_true] at hit
      exact hit.elim (fun h => .inl ⟨u,.returned,left,h⟩)
        (fun h => .inr ⟨u,left,.inl ⟨v,b,right,h⟩⟩)
    · contradiction
    · exact .inr ⟨u,left,.inr ⟨v,right,by simpa [Nat.sub_sub,List.count_append] using next⟩⟩
  · rintro (⟨w,b,cut,hit⟩ | ⟨u,left,(⟨v,b,right,hit⟩ | ⟨v,right,next⟩)⟩)
    · exact .inl ⟨w,.pending,.inl ⟨rfl,b,cut⟩,hit⟩
    · exact .inl ⟨u++v,b,.inr ⟨u,v,rfl,left,right⟩,by rw [saved_append,Bool.or_eq_true]; exact .inr hit⟩
    · exact .inr ⟨u++v,.inr ⟨u,v,rfl,left,right⟩,by simpa [Nat.sub_sub,List.count_append] using next⟩

theorem choice (s t : Source A) (k : Nat → Prop) (n : Nat) :
    transfer p (s.choice t) k n ↔ transfer p s k n ∨ transfer p t k n := by
  simp [transfer,Stops,Source.choice,or_and_right,exists_or]
  grind

theorem installed (s : Source A) {R : A → Type} (r : R p.review) (skip : Nat) :
    Allows s (stack p r skip) ↔ s.permits ∧ ¬transfer p s (· = 0) (skip+1) := by
  simp only [Allows,stack_exact,Bool.not_eq_true']
  apply and_congr_right; intro _
  constructor
  · rintro all (⟨w,b,cut,hit⟩ | ⟨w,cut,within⟩)
    · cases b with
      | pending => rw [all _ _ cut] at hit; contradiction
      | returned =>
        have yes := (returned_cut p w _).mpr (enough p w _ _ hit)
        rw [all _ _ cut] at yes; contradiction
    · have yes := (returned_cut p w _).mpr (Nat.sub_eq_zero_iff_le.mp within)
      rw [all _ _ cut] at yes; contradiction
  · intro no w b cut
    apply Bool.eq_false_iff.mpr
    intro hit
    cases b with
    | pending => exact no (.inl ⟨w,.pending,cut,hit⟩)
    | returned => exact no (.inr ⟨w,cut,Nat.sub_eq_zero_of_le ((returned_cut p w _).mp hit)⟩)

/-- One occurrence of the replaced callback under arbitrary choices and
    sequencing on either side. Choice is symmetric in its source cuts. -/
inductive Context (A : Type) where
  | hole
  | before (left : Source A) (rest : Context A)
  | after (rest : Context A) (right : Source A)
  | choice (rest : Context A) (other : Source A)

def Context.plug (s : Source A) : Context A → Source A
  | .hole => s
  | .before l c => l.sequence (c.plug s)
  | .after c r => (c.plug s).sequence r
  | .choice c t => (c.plug s).choice t

def Context.coherent : Context A → Prop
  | .hole => True
  | .before s c => Coherent s ∧ c.coherent
  | .after c s | .choice c s => c.coherent ∧ Coherent s

def Includes (old new : Source A) : Prop :=
  ∀ k, Down k → ∀ n, transfer p new k n → transfer p old k n

private theorem monotone (s : Source A) {k l : Nat → Prop} (incl : ∀ n, k n → l n) (n : Nat) :
    transfer p s k n → transfer p s l n := by
  rintro (hit | ⟨w,cut,next⟩)
  · exact .inl hit
  · exact .inr ⟨w,cut,incl _ next⟩

theorem under_context {s t : Source A} (incl : Includes p s t) (c : Context A) :
    Includes p (c.plug s) (c.plug t) := by
  induction c with
  | hole => exact incl
  | before left _ ih =>
    intro k down n; rw [Context.plug,Context.plug,sequence,sequence]
    exact monotone p left (ih k down) n
  | after _ right ih =>
    intro k down n; rw [Context.plug,Context.plug,sequence,sequence]
    exact ih _ (transfer_down p right down) n
  | choice _ other ih =>
    intro k down n; rw [Context.plug,Context.plug,choice,choice]
    exact Or.imp_left (ih k down n)

def Preserves {R : A → Type} (r : R p.review) (s t : Source A) : Prop :=
  ∀ (c : Context A), c.coherent → ∀ skip,
    Allows (c.plug s) (stack p r skip) → Allows (c.plug t) (stack p r skip)

theorem preserves_of_includes {s t : Source A} (perm : s.permits → t.permits)
    (incl : Includes p s t) {R : A → Type} (r : R p.review) : Preserves p r s t := by
  intro c
  have keep : (c.plug s).permits → (c.plug t).permits := by
    induction c with
    | hole => exact perm
    | before _ _ ih => exact And.imp_right ih
    | after _ _ ih | choice _ _ ih => exact And.imp_left ih
  intro _ skip ok
  rw [installed] at ok ⊢
  exact ⟨keep ok.1,fun yes => ok.2 (under_context p incl c _ (fun h z => by omega) _ yes)⟩

/-- Some callers wait forever. The others ask for a fixed number of reviews
    and then return. All their pending prefixes are possible. -/
def reviewRun (a : A) (length : Option Nat) : Source A :=
  ⟨True,fun w b => match b with
    | .pending => ∃ i, i ≤ length.getD 0 ∧ w = List.replicate i a
    | .returned => ∃ i, length = some i ∧ w = List.replicate i a⟩

omit [DecidableEq A] in
theorem reviewRun_coherent (a : A) (length : Option Nat) : Coherent (reviewRun a length) := by
  refine ⟨⟨0,Nat.zero_le _,rfl⟩,?_⟩
  intro u v b cut
  have word : ∃ i, i ≤ length.getD 0 ∧ u ++ v = List.replicate i a := by
    cases b with
    | pending => exact cut
    | returned =>
      obtain ⟨i,rfl,h⟩ := cut
      exact ⟨i,Nat.le_refl _,h⟩
  obtain ⟨i,hi,h⟩ := word
  have size := congrArg List.length h
  simp at size
  refine ⟨u.length,by omega,?_⟩
  have take := congrArg (List.take u.length) h
  simpa [List.take_replicate,Nat.min_eq_left (show u.length ≤ i by omega)] using take

private theorem reviews_pending (i n : Nat) :
    exposed p n (List.replicate i p.review) .pending = false := by
  induction i generalizing n with
  | zero => cases n <;> rfl
  | succ i ih =>
    cases n <;> simp [List.replicate_succ,exposed,ResumedClose.stops,ih]

private theorem run_transfer (length : Option Nat) (k : Nat → Prop) (n : Nat) :
    transfer p (reviewRun p.review length) k n ↔ ∃ i, length = some i ∧ k (n-i) := by
  constructor
  · rintro (⟨w,b,cut,hit⟩ | ⟨w,⟨i,h,rfl⟩,rest⟩)
    · cases b with
      | pending | returned =>
        obtain ⟨i,_,rfl⟩ := cut
        simp [reviews_pending] at hit
    · exact ⟨i,h,by simpa using rest⟩
  · rintro ⟨i,h,rest⟩
    exact .inr ⟨List.replicate i p.review,⟨i,h,rfl⟩,by simpa using rest⟩

/-- Ask one review before entering the hole. Afterward, wait indefinitely
    or ask `suffix` more reviews and return. The receiver skips `skip` reviews. -/
structure Experiment where
  suffix : Option Nat
  skip : Nat
  deriving DecidableEq, Repr

def Experiment.context (e : Experiment) (a : A) : Context A :=
  .before (reviewRun a (some 1)) (.after .hole (reviewRun a e.suffix))

omit [DecidableEq A] in
theorem Experiment.coherent (e : Experiment) (a : A) : (e.context a).coherent :=
  ⟨reviewRun_coherent a _,trivial,reviewRun_coherent a _⟩

def Fits (suffix : Option Nat) (n : Nat) : Prop := ∃ m, suffix = some m ∧ n ≤ m

theorem experiment_exact (s : Source A) (e : Experiment) {R : A → Type} (r : R p.review) :
    Allows ((e.context p.review).plug s) (stack p r e.skip) ↔
      s.permits ∧ ¬transfer p s (Fits e.suffix) e.skip := by
  have last : transfer p (reviewRun p.review e.suffix) (· = 0) = Fits e.suffix := by
    funext n
    exact propext (by rw [run_transfer]; simp [Fits,Nat.sub_eq_zero_iff_le])
  rw [installed]
  change (True ∧ s.permits ∧ True) ∧
    ¬transfer p ((reviewRun p.review (some 1)).sequence (s.sequence (reviewRun p.review e.suffix)))
      (· = 0) (e.skip+1) ↔ _
  rw [sequence,run_transfer]
  simp [sequence,last]

theorem transfer_wait (s : Source A) (n : Nat) :
    transfer p s (Fits none) n ↔ Stops p s n := by simp [transfer,Fits]

theorem transfer_return (s : Source A) (n m : Nat) :
    transfer p s (Fits (some m)) (n+m) ↔ Stops p s (n+m) ∨ Returns p s n := by
  simp [transfer,Fits,Returns]
  apply or_congr Iff.rfl
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  omega

theorem includes_of_bounds {s t : Source A} (stops : ∀ n, Stops p t n → Stops p s n)
    (ret : (∀ n, Stops p s n) ∨ (∀ n, Returns p t n → Returns p s n)) : Includes p s t := by
  intro k down n hit
  rcases ret with all | returns
  · exact .inl (all n)
  rcases hit with stop | ⟨w,cut,rest⟩
  · exact .inl (stops n stop)
  obtain ⟨u,old,enough⟩ := returns (w.count p.review) ⟨w,cut,Nat.le_refl _⟩
  exact .inr ⟨u,old,down (Nat.sub_le_sub_left enough _) rest⟩

end ReviewContext
end Koto.OpenHandler.Discard.Recursive
