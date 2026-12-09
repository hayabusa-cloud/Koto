import Proof.CallbackGraphSearch
import Proof.ShallowCuts

/-! Check a typed path observation on a finite callback graph. Hidden requests
    may advance the graph arbitrarily far without advancing the observation. -/
namespace Koto.OpenHandler.Discard.Recursive.Projection
variable {A Q : Type} {R : A → Type} [DecidableEq A] [DecidableEq Q]
variable (alphabet : Enumeration A) (g : Graph A Q)

private def walk (hidden : A → Bool) (q : Option Q) (a : A) := if hidden a then g.step q a else none

omit [DecidableEq A] [DecidableEq Q] in
private theorem walk_word (h : A → Bool) (q : Option Q) (w : List A) :
    w.foldl (walk g h) q = if w.all h then w.foldl g.step q else none := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => cases ha : h a <;> simp [walk,ha,ih,g.dead]

/-- States reached from an admitted state by zero or more hidden requests. -/
def closure (hidden : A → Bool) (active : Q → Bool) (t : Q) : Bool :=
  g.states.values.any fun i => active i &&
    (Search.table alphabet g.states.option (walk g hidden) (some i)).any (fun n => n.state == some t)

omit [DecidableEq A] in
theorem closure_iff (h : A → Bool) (active : Q → Bool) (t : Q) :
    closure alphabet g h active t = true ↔
      ∃ i, ∃ u : List A, active i = true ∧ u.all h = true ∧ u.foldl g.step (some i) = some t := by
  simp only [closure,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨i,_,yes,n,hn,reaches⟩
    have path := (Search.table_paths alphabet g.states.option (walk g h) (some i) n hn).trans reaches
    rw [walk_word] at path
    split at path
    · exact ⟨i,_,yes,by assumption,path⟩
    · contradiction
  · rintro ⟨i,u,yes,hidden,path⟩
    obtain ⟨n,hn,eq⟩ := Search.table_covers alphabet g.states.option (walk g h) (some i) u
    exact ⟨i,g.states.covers _,yes,n,hn,by simpa [walk_word,hidden,path] using eq⟩

def advance (hidden : A → Bool) (active : Q → Bool) (a : A) (t : Q) : Bool :=
  !hidden a && g.states.values.any fun i => closure alphabet g hidden active i && g.next i a == some t

omit [DecidableEq A] in
private theorem advance_iff (h : A → Bool) (s : Q → Bool) (a : A) (t : Q) :
    advance alphabet g h s a t = true ↔ h a = false ∧
      ∃ i, ∃ u : List A, ∃ j, s i = true ∧ u.all h = true ∧ u.foldl g.step (some i) = some j ∧ g.next j a = some t := by
  simp only [advance,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,closure_iff]
  constructor
  · rintro ⟨ha,j,_,⟨i,u,yes,hidden,path⟩,next⟩; exact ⟨ha,i,u,j,yes,hidden,path,next⟩
  · rintro ⟨ha,i,u,j,yes,hidden,path,next⟩; exact ⟨ha,j,g.states.covers _,⟨i,u,yes,hidden,path⟩,next⟩

private def visible (hidden : A → Bool) (w : List A) := w.filter (fun a => !hidden a)

omit [DecidableEq A] in
private theorem visible_cons (h : A → Bool) (w : List A) (a : A) (v : List A) :
    visible h w = a::v ↔ ∃ u tail, w = u ++ a::tail ∧ u.all h = true ∧ h a = false ∧ visible h tail = v := by
  induction w with
  | nil => simp [visible]
  | cons b w ih =>
    constructor
    · intro eq
      cases hb : h b with
      | false =>
        obtain ⟨rfl,rest⟩ := List.cons.inj (by simpa [visible,hb] using eq : b :: visible h w = a :: v)
        exact ⟨[],w,rfl,rfl,hb,rest⟩
      | true =>
        obtain ⟨u,t,rfl,mask,ha,rest⟩ := ih.mp (by simpa [visible,hb] using eq)
        exact ⟨b::u,t,rfl,by simp [hb,mask],ha,rest⟩
    · rintro ⟨u,t,eq,hidden,ha,rest⟩
      have nil : visible h u = [] := by simpa [visible,List.filter_eq_nil_iff] using hidden
      rw [eq]; simpa [visible,List.filter_append,show u.filter (fun x => !h x) = [] from nil,ha] using rest

/-- The graph emits the visible word at the given boundary. -/
private def Emits (h : A → Bool) (s : Q → Bool) (v : List A) (b : Boundary) : Prop :=
  ∃ i w t, s i = true ∧ w.foldl g.step (some i) = some t ∧ g.visible (some t) b = true ∧ visible h w = v

omit [DecidableEq A] in
private theorem derivative (h : A → Bool) (s : Q → Bool) (a : A) (v : List A) (b : Boundary) :
    Emits g h s (a::v) b ↔ Emits g h (advance alphabet g h s a) v b := by
  constructor
  · rintro ⟨i,w,t,start,path,cut,vis⟩
    obtain ⟨u,tail,rfl,hidden,ha,rfl⟩ := (visible_cons ..).mp vis
    simp only [List.foldl_append,List.foldl_cons] at path
    cases hj : u.foldl g.step (some i) with
    | none => simp [hj,Graph.step,g.dead] at path
    | some j =>
      cases hn : g.next j a with
      | none => simp [hj,Graph.step,hn,g.dead] at path
      | some k => exact ⟨k,tail,t,(advance_iff ..).mpr ⟨ha,i,u,j,start,hidden,hj,hn⟩,
          by simpa [hj,Graph.step,hn] using path,cut,rfl⟩
  · rintro ⟨k,tail,t,arrived,path,cut,rfl⟩
    obtain ⟨ha,i,u,j,start,hidden,hj,hn⟩ := (advance_iff ..).mp arrived
    exact ⟨i,u ++ a::tail,t,start,by simpa [List.foldl_append,hj,Graph.step,hn] using path,cut,
      (visible_cons ..).mpr ⟨u,tail,rfl,hidden,ha,rfl⟩⟩

def Matches (h : A → Bool) (s : Q → Bool) (t : PathTest R) : Prop :=
  ∃ v b, Emits g h s v b ∧ t.detectsAt v b = true

def hide (h : A → Bool) (a : A) := fun x => h x || x == a

omit [DecidableEq Q] in
theorem hides (h : A → Bool) (s : Q → Bool) (a : A) (t : PathTest R) :
    Matches g h s (.ignoreLabel a t) ↔ Matches g (hide h a) s t := by
  have eq (w : List A) : visible (hide h a) w = (visible h w).filter (· != a) := by
    simp only [hide,visible,List.filter_filter]
    congr 1; funext x; cases h x <;> cases e : x == a <;> simp [e,bne]
  constructor <;> rintro ⟨_,b,⟨i,w,j,yes,path,cut,rfl⟩,hit⟩ <;>
    exact ⟨_,b,⟨i,w,j,yes,path,cut,rfl⟩,by simpa only [PathTest.at_ignore,eq] using hit⟩

theorem answers (h : A → Bool) (s : Q → Bool) (a : A) (r : R a) (t : PathTest R) :
    Matches g h s (.answer a r t) ↔ Matches g h (advance alphabet g h s a) t := by
  constructor
  · rintro ⟨(_ | ⟨x,v⟩),b,path,hit⟩
    · simp at hit
    · obtain ⟨rfl,ok⟩ : x = a ∧ t.detectsAt v b = true := by simpa using hit
      exact ⟨v,b,(derivative ..).mp path,ok⟩
  · rintro ⟨v,b,path,hit⟩; exact ⟨a::v,b,(derivative ..).mpr path,by simp [hit]⟩

/-- A named target needs a reachable edge. The private end marker needs a return. -/
def finish (h : A → Bool) (s : Q → Bool) : Option A → Bool
  | none => g.states.values.any fun t => closure alphabet g h s t && g.returns t
  | some a => g.states.values.any (advance alphabet g h s a)

theorem finish_iff (h : A → Bool) (s : Q → Bool) (z : Option A) :
    finish alphabet g h s z = true ↔ Matches g h s (.first z : PathTest R) := by
  cases z with
  | none =>
    simp only [finish,List.any_eq_true,Bool.and_eq_true,closure_iff]
    constructor
    · rintro ⟨j,_,⟨i,w,yes,hidden,path⟩,ret⟩
      exact ⟨[],.returned,⟨i,w,j,yes,path,ret,by simpa [visible,List.filter_eq_nil_iff] using hidden⟩,rfl⟩
    · rintro ⟨v,b,⟨i,w,j,yes,path,cut,vis⟩,hit⟩
      obtain ⟨rfl,rfl⟩ : b = .returned ∧ v = [] := by simpa using hit
      exact ⟨j,g.states.covers _,⟨i,w,yes,by simpa [visible,List.filter_eq_nil_iff] using vis,path⟩,cut⟩
  | some a =>
    simp only [finish,List.any_eq_true]
    constructor
    · rintro ⟨j,_,arrived⟩
      exact ⟨[a],.pending,(derivative ..).mpr ⟨j,[],j,arrived,rfl,rfl,rfl⟩,by simp⟩
    · rintro ⟨(_ | ⟨x,v⟩),b,path,hit⟩
      · simp at hit
      · obtain rfl : x = a := by simpa using hit
        obtain ⟨j,_,_,arrived,_⟩ := (derivative ..).mp path
        exact ⟨j,g.states.covers _,arrived⟩

def initial := fun q => q == g.initial

theorem initial_iff (t : PathTest R) :
    Matches g (fun _ => false) (initial g) t ↔ ShallowCuts.Matches g.source t := by
  have vis (w : List A) : visible (fun _ => false) w = w := List.filter_eq_self.mpr (by simp)
  constructor
  · rintro ⟨_,b,⟨i,w,j,yes,path,cut,rfl⟩,hit⟩
    obtain rfl : i = g.initial := by simpa [initial] using yes
    exact ⟨w,b,by simpa [Graph.source,show g.reached w = some j from path] using cut,by simpa [vis] using hit⟩
  · rintro ⟨w,b,cut,hit⟩
    cases e : g.reached w with
    | none => cases b <;> simp [Graph.source,e,Graph.visible] at cut
    | some j => exact ⟨w,b,⟨g.initial,w,j,by simp [initial],e,by simpa [Graph.source,e] using cut,vis w⟩,hit⟩

end Koto.OpenHandler.Discard.Recursive.Projection
