import CairnFinite

/-! Change the pair on which a missing distinction is tested. No extra
history, observation of the input by the sender, or shared choice at run time. -/
namespace Koto.Cairn

structure Base (W : Type) where
  s : W
  t : W
  apart : s ≠ t

variable {I W A : Type}

structure Switch (I : Type) {W : Type} (b : Base W) where
  i : I
  x : W
  y : W
  l : W
  r : W
  ends : (l = b.s ∧ r = b.t) ∨ (l = b.t ∧ r = b.s)
  xy : x ≠ y
  xr : x ≠ r
  ly : l ≠ y
  yr : y ≠ r

variable {b : Base W}

namespace Switch

variable (e : Switch I b)

theorem lr : e.l ≠ e.r := by
  rcases e.ends with ⟨h,k⟩|⟨h,k⟩
  · rw [h,k]; exact b.apart
  · rw [h,k]; exact Ne.symm b.apart

inductive View | common | inner | outer

noncomputable def sense (w : W) : View := by
  classical
  exact if w = e.y then .inner else if w = e.r then .outer else .common

theorem tie : e.sense e.x = e.sense e.l := by
  simp [sense,e.xy,e.xr,e.ly,e.lr]

theorem turn (f : W → A) : f b.s = f b.t ↔ f e.l = f e.r := by
  rcases e.ends with ⟨h,k⟩|⟨h,k⟩
  · rw [h,k]
  · rw [h,k,eq_comm]

/-- A Boolean reading can spend its distinction on the original pair
or on the common pair. The fixed reader consumes the third edge. -/
theorem block (f : W → Bool) (tie' : f e.x = f e.l)
    (edge : f e.y ≠ f e.r) (h : f e.x ≠ f e.y) : f b.s = f b.t := by
  rw [e.turn f,← tie']
  revert edge h
  cases f e.x <;> cases f e.y <;> cases f e.r <;> decide

def signal (d : Bool) : View → Bool
  | .common => false
  | .inner => d
  | .outer => !d

theorem send (d : Bool) :
    let f := fun w => signal d (e.sense w)
    f e.y ≠ f e.r ∧ (d = true → f e.x ≠ f e.y) ∧ (f b.s = f b.t → d = true) := by
  dsimp
  rw [e.turn (fun w => signal d (e.sense w))]
  cases d <;> simp [sense,signal,e.xy,e.xr,e.ly,e.lr,Ne.symm e.yr]

end Switch

abbrev Tap (I : Type) {W : Type} (b : Base W) := Sum I (Switch I b)

def whereAt (b : Base W) : Tap I b → Pair I W
  | .inl i => (i,b.s,b.t)
  | .inr e => (e.i,e.x,e.y)

/-- Equalities on the diagonal carry no information. Every other
observation can be oriented so that the two outer ends are distinct. -/
theorem orient (b : Base W) (i : I) (x y : W) (h : x ≠ y) :
    ∃ a : Tap I b, whereAt b a = (i,x,y) ∨ whereAt b a = (i,y,x) := by
  have move (u v : W) (uv : u ≠ v) (l r : W)
      (edge : l = b.s ∧ r = b.t ∨ l = b.t ∧ r = b.s)
      (ur : u ≠ r) (lv : l ≠ v) (vr : v ≠ r) :
      ∃ a : Tap I b, whereAt b a = (i,u,v) :=
    ⟨.inr ⟨i,u,v,l,r,edge,uv,ur,lv,vr⟩,rfl⟩
  by_cases xt : x = b.t
  · subst x
    by_cases ys : y = b.s
    · exact ⟨.inl i,.inr (by rw [ys]; rfl)⟩
    obtain ⟨a,t⟩ := move _ _ h b.t b.s (.inr ⟨rfl,rfl⟩) (Ne.symm b.apart) h ys
    exact ⟨a,.inl t⟩
  by_cases yt : y = b.t
  · subst y
    by_cases xs : x = b.s
    · exact ⟨.inl i,.inl (by rw [xs]; rfl)⟩
    obtain ⟨a,t⟩ := move _ _ (Ne.symm h) b.t b.s (.inr ⟨rfl,rfl⟩)
      (Ne.symm b.apart) (Ne.symm h) xs
    exact ⟨a,.inr t⟩
  by_cases ys : b.s = y
  · subst y
    obtain ⟨a,t⟩ := move _ _ (Ne.symm h) b.s b.t (.inl ⟨rfl,rfl⟩)
      b.apart (Ne.symm h) xt
    exact ⟨a,.inr t⟩
  obtain ⟨a,t⟩ := move _ _ h b.s b.t (.inl ⟨rfl,rfl⟩) xt ys yt
  exact ⟨a,.inl t⟩

def together (a : Stream I W A) (ts : List (Tap I b)) :=
  ∀ t ∈ ts, same a (whereAt b t)

theorem orientList (b : Base W) (l : List (Pair I W)) :
    ∃ ts : List (Tap I b), ∀ a : Stream I W A, together a ts ↔ holds (same a) l := by
  induction l with
  | nil => exact ⟨[],by simp [together,holds]⟩
  | cons p l ih =>
    obtain ⟨i,x,y⟩ := p
    obtain ⟨ts,h⟩ := ih
    by_cases d : x = y
    · subst y
      exact ⟨ts,fun a => by rw [h]; simp [holds,same]⟩
    obtain ⟨t,eq⟩ := orient b i x y d
    refine ⟨t::ts,fun a => ?_⟩
    have u : same a (whereAt b t) ↔ same a (i,x,y) := by
      rcases eq with e|e
      · rw [e]
      · rw [e]; exact eq_comm
    simp only [together,List.forall_mem_cons,u]
    exact and_congr Iff.rfl (h a) |>.trans (by simp [holds])

end Koto.Cairn
