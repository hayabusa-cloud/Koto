import KeelStore

/-! How much public information is needed to change an installation?
Readers may probe the entire board, adaptively and with repeats. -/
namespace Koto.KeelAdvice
open KeelCode KeelTrace KeelCut

variable {X V Q Y T : Type} {n : Nat}

def Cell (n j : Nat) := 0 < j ∧ j ≤ n

/-- Addresses are numbered from one. The installation is frozen during a read. -/
structure Plan (n : Nat) (X : Type) where
  code : Board X
  owner : Nat → Nat
  slot : Nat → Nat
  range : ∀ a, Cell n a → Cell n (owner a)
  valid : ∀ j, Cell n j → Cell n (slot j)
  left : ∀ a, Cell n a → slot (owner a) = a
  right : ∀ j, Cell n j → owner (slot j) = j

def image (p : Plan n X) (s : World X) (a : Nat) := word p.code s (p.owner a)

def Equal (p r : Plan n X) : Prop :=
  (∀ a, Cell n a → p.owner a = r.owner a) ∧
  ∀ j, Cell n j → ∀ x y, p.code j x y = r.code j x y

/-- Only the entire family needs to distinguish paths. Each individual
continuation can ask a very small question. -/
def Separates (n : Nat) (obs : Q → World X → Y) :=
  ∀ s t, (∀ q, obs q s = obs q t) ↔ (∀ j, j ≤ n → s j = t j)

def ask (n : Nat) (d : Board X) (j : Nat) (s : World X) :=
  (s n, Value d s (min j n))

theorem questions (n : Nat) {d : Board X} (diff : Difference d) :
    Separates n (ask n d) := by
  intro s t
  constructor
  · intro e j hj
    induction j with
    | zero => simpa [ask,Value] using congrArg Prod.snd (e 0)
    | succ j ih =>
      have h := congrArg Prod.snd (e (j+1))
      simp only [ask,show min (j+1) n = j+1 by omega,Value,Nat.succ_ne_zero,ite_false,word,
        Nat.add_sub_cancel,ih (by omega)] at h
      exact diff.after _ _ h
  intro h q
  have lo := h (min q n - 1) (by omega)
  have hi := h (min q n) (by omega)
  simp only [ask,Value,word,h n (Nat.le_refl n),lo,hi,h 0 (Nat.zero_le n)]

/-- The public tag depends on the version alone. No probe sees a tag. -/
def Serves (p : V → Plan n X) (tag : V → T) (obs : Q → World X → Y) :=
  ∃ r : T → Q → Nat → X → X → Reader X Y,
    ∀ v q i, i ≤ n → ∀ s, let a := run (image (p v) s) (r (tag v) q i (s (i-1)) (s i))
                        (∀ j, j ∈ a.1 → Cell n j) ∧ a.2 = obs q s

def Identifies (p : V → Plan n X) (tag : V → T) :=
  ∀ v w, tag v = tag w → Equal (p v) (p w)

variable {p r : Plan n X} {plans : V → Plan n X} {tag : V → T} {obs : Q → World X → Y}

theorem recover (sep : Separates n obs) (ok : Serves plans tag obs)
    {v w} (e : tag v = tag w) {s t : World X} {i} (hi : i ≤ n) (held : Pair i s t)
    (same : ∀ a, Cell n a → image (plans v) s a = image (plans w) t a) :
    ∀ j, j ≤ n → s j = t j := by
  apply (sep s t).mp
  obtain ⟨prog,u⟩ := ok
  intro q
  have l := u v q i hi s
  have b := u w q i hi t
  rw [← e,← held.1,← held.2] at b
  exact l.2.symm.trans ((congrArg Prod.snd
    (replay _ _ _ (fun a m => same a (l.1 _ m)))).trans b.2)

theorem complete (sep : Separates n obs) (ok : Serves plans tag obs) (v : V) :
    Full n (plans v).code := by
  intro s t a i hi held
  apply recover sep ok (v:=v) (w:=v) rfl hi held
  intro j m
  exact a _ ((plans v).range _ m).1 ((plans v).range _ m).2

/-- With the first checkpoint fixed, every physical image is possible. -/
theorem saturate (fin : FiniteWords X) (full : Full n p.code)
    (b : X) (mem : World X) :
    ∃ s, s 0 = b ∧ ∀ a, Cell n a → image p s a = mem a := by
  suffices ∀ l, l ≤ n → ∃ s : World X, s 0 = b ∧
      ∀ j, Cell l j → word p.code s j = mem (p.slot j) by
    obtain ⟨s,z,e⟩ := this n (Nat.le_refl n)
    exact ⟨s,z,fun a m => (e _ (p.range _ m)).trans (congrArg mem (p.left _ m))⟩
  intro l
  induction l with
  | zero => exact fun _ => ⟨fun _ => b,rfl,fun _ h => by unfold Cell at h; omega⟩
  | succ l ih =>
    intro le
    obtain ⟨s,z,e⟩ := ih (by omega)
    obtain ⟨x,u⟩ := fin _ (forward fin full (by omega) le (s l)) (mem (p.slot (l+1)))
    refine ⟨fun j => if j = l+1 then x else s j,by simp [z],?_⟩
    intro j m
    unfold Cell at m
    by_cases eq : j = l+1
    · subst j
      simpa [word] using u
    simp only [word,ite_eq_right eq,ite_eq_right (show j-1 ≠ l+1 by omega)]
    exact e _ ⟨m.1,by omega⟩

theorem exposed (fin : FiniteWords X) (sep : Separates n obs) (ok : Serves plans tag obs)
    {v w} (e : tag v = tag w) (s : World X) (a) (m : Cell n a) :
    image (plans v) s a = image (plans w) s a := by
  obtain ⟨t,z,h⟩ := saturate fin (complete sep ok w) (s 0) (image (plans v) s)
  have eq := recover sep ok e (Nat.zero_le n) (s:=s) (t:=t) ⟨z.symm,z.symm⟩
    fun j u => (h j u).symm
  have b := ((plans w).range a m).2
  rw [← h _ m]
  unfold image word
  rw [eq _ b,eq _ (by omega : (plans w).owner a - 1 ≤ n)]

/-- The greatest coordinate that can influence a cell is its owner. -/
theorem ownerLe (fin : FiniteWords X) (alt : Varies X) (base : X)
    (full : Full n p.code) {a} (m : Cell n a)
    (e : ∀ s, image p s a = image r s a) : p.owner a ≤ r.owner a := by
  apply Nat.le_of_not_gt
  intro h
  have b := p.range a m
  obtain ⟨y,ne⟩ := alt base
  have u := (e (fun _ => base))
  have v := e (fun j => if j = p.owner a then y else base)
  simp only [image,word,ite_eq_right (show r.owner a ≠ p.owner a by omega),
    ite_eq_right (show r.owner a - 1 ≠ p.owner a by omega),
    ite_eq_right (show p.owner a - 1 ≠ p.owner a by have := b.1; omega),ite_true] at v
  exact ne (forward fin full b.1 b.2 _ (u.trans v.symm))

theorem identify (fin : FiniteWords X) (alt : Varies X) (base : X)
    (sep : Separates n obs) (ok : Serves plans tag obs) : Identifies plans tag := by
  intro v w e
  have own : ∀ a, Cell n a → (plans v).owner a = (plans w).owner a := by
    intro a m
    exact Nat.le_antisymm
      (ownerLe fin alt base (complete sep ok v) m fun s => exposed fin sep ok e s a m)
      (ownerLe fin alt base (complete sep ok w) m fun s => exposed fin sep ok e.symm s a m)
  refine ⟨own,?_⟩
  intro j c x y
  have m := (plans v).valid _ c
  have z := exposed fin sep ok e (fun l => if l = j then y else x) _ m
  have h : j-1 ≠ j := by have := c.1; omega
  simpa only [image,← own _ m,(plans v).right _ c,word,ite_eq_right h,ite_true] using z

theorem matchImage (same : Equal p r) (s : World X) (a) (m : Cell n a) :
    image p s a = image r s a := by
  unfold image word
  rw [same.1 a m]
  exact same.2 _ (r.range _ m) _ _

theorem realize (sep : Separates n obs)
    (full : ∀ v, Full n (plans v).code) (id : Identifies plans tag) :
    Serves plans tag obs := by
  classical
  let ls := (List.range n).map Nat.succ
  have cells : ∀ a, a ∈ ls ↔ Cell n a := by
    intro a
    simp only [ls,List.mem_map,List.mem_range,Cell]
    constructor
    · rintro ⟨j,h,rfl⟩
      omega
    · intro m
      exact ⟨a-1,by omega,by omega⟩
  let fit := fun label i b x (mem : World X) (s : World X) =>
    s (i-1) = b ∧ s i = x ∧ ∃ v, tag v = label ∧
      ∀ a, Cell n a → image (plans v) s a = mem a
  let pick := fun label i b x mem =>
    if h : ∃ s, fit label i b x mem s then Classical.choose h else fun _ => x
  refine ⟨fun label q i b x =>
    loadAll ls (fun _ => x) (fun mem => obs q (pick label i b x mem)),?_⟩
  intro v q i hi s
  dsimp only
  rw [loads]
  refine ⟨fun j => (cells j).mp,?_⟩
  let mem := overlay ls (fun _ => s i) (image (plans v) s)
  have ms : ∀ a, Cell n a → image (plans v) s a = mem a :=
    fun a m => (ite_eq_left ((cells a).mpr m)).symm
  have witness : ∃ t, fit (tag v) i (s (i-1)) (s i) mem t :=
    ⟨s,rfl,rfl,v,rfl,ms⟩
  let t := pick (tag v) i (s (i-1)) (s i) mem
  have good : fit (tag v) i (s (i-1)) (s i) mem t := by
    dsimp only [t,pick]
    rw [dite_eq_left witness]
    exact Classical.choose_spec witness
  obtain ⟨l,b,w,e,mt⟩ := good
  apply (sep t s).mpr _ q
  refine full v ?_ i hi ⟨l,b⟩
  intro j lo le
  have cj := (plans v).valid j ⟨lo,le⟩
  have u := ((matchImage (id w v e) t _ cj).symm.trans (mt _ cj)).trans (ms _ cj).symm
  simpa only [image,(plans v).right j ⟨lo,le⟩] using u

/-- Exact metadata criterion. The cost is independent of the probe budget. -/
theorem version (fin : FiniteWords X) (alt : Varies X) (base : X)
    (sep : Separates n obs) :
    Serves plans tag obs ↔ (∀ v, Full n (plans v).code) ∧ Identifies plans tag :=
  ⟨fun ok => ⟨complete sep ok,identify fin alt base sep ok⟩,
    fun h => realize sep h.1 h.2⟩

theorem slots (eq : Equal p r) {j} (c : Cell n j) : p.slot j = r.slot j := by
  have m := p.valid _ c
  have h := r.left _ m
  rw [← eq.1 _ m,p.right _ c] at h
  exact h.symm

/-- Any list of distinct installations must fit in the tag alphabet. -/
theorem capacity (fin : FiniteWords X) (alt : Varies X) (base : X)
    (sep : Separates n obs) (ok : Serves plans tag obs)
    (vs : List V) (apart : vs.Pairwise fun v w => ¬ Equal (plans v) (plans w))
    (symbols : List T) (all : ∀ v, tag v ∈ symbols) : vs.length ≤ symbols.length := by
  have nd : (vs.map tag).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact apart.imp (fun h e => h (identify fin alt base sep ok _ _ e))
  have sub : vs.map tag ⊆ symbols := by
    intro y m
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    exact all v
  simpa using nd.length_le_of_subset sub

open KeelRead KeelStore

/-- Convert the zero-based cyclic bank to the positive addresses of Plan. -/
def rotate (n : Nat) (p : Steps X) (shift : Nat) : Plan n X where
  code := publish p n
  owner a := (n-shift%n+(a-1))%n + 1
  slot j := home n shift j + 1
  range a c := by
    unfold Cell at *
    have h := Nat.mod_lt (n-shift%n+(a-1)) (show 0 < n by omega)
    omega
  valid j c := by
    unfold Cell home at *
    have h := Nat.mod_lt (shift%n+(j-1)) (show 0 < n by omega)
    omega
  left a c := by
    unfold Cell at c
    have h := Nat.mod_lt shift (show 0 < n by omega)
    simp only [home,Nat.add_sub_cancel]
    rw [Nat.add_mod_mod,← Nat.add_assoc,Nat.add_sub_cancel' (by omega),
      Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    omega
  right j c := by
    rw [Nat.add_sub_cancel,inverse shift c.1 c.2,Nat.sub_add_cancel c.1]

/-- For arbitrary histories and any separating family, the exact observable
quotient of the previous score is its residue. This includes n = 1. -/
theorem rotation (p : Steps X) (fin : FiniteWords X) (alt : Varies X) (base : X)
    (pos : 0 < n) (sep : Separates n obs) (shift : V → Nat) :
    Serves (fun v => rotate n p (shift v)) tag obs ↔
    ∀ v w, tag v = tag w → shift v % n = shift w % n := by
  rw [version fin alt base sep]
  constructor
  · intro h v w e
    have u := slots (h.2 v w e) (j:=1) ⟨by omega,pos⟩
    simpa [rotate,home] using u
  intro ok
  refine ⟨fun _ => (classify fin).mpr (lawful p n),?_⟩
  intro v w e
  constructor
  · intro a _
    simp only [rotate,ok v w e]
  exact fun _ _ _ _ => rfl

end Koto.KeelAdvice
