import TelltaleProgram

namespace Koto.Telltale
open Braid

variable {S A B : Type} {n m : Nat}

def lookup [BEq A] (key : Fin n → A) (out : Fin n → B) (fallback : B) (a : A) :=
  match (List.finRange n).find? (fun x => key x == a) with
  | some x => out x
  | none => fallback

theorem lookup_ok [BEq A] [LawfulBEq A] (key : Fin n → A) (out : Fin n → B)
    (fallback : B) (sound : ∀ u v, key u = key v → out u = out v) (x : Fin n) :
    lookup key out fallback (key x) = out x := by
  unfold lookup
  split
  next y e =>
    have k := List.find?_some e
    exact sound y x (eq_of_beq k)
  next e => simpa using List.find?_eq_none.mp e x (List.mem_finRange x)

structure Image (S : Type) (n m : Nat) where
  src : S
  publish : Vector (Fin n) n
  settle : Vector (Fin n × Fin n) (n*(n*m))

variable [NeZero n] [NeZero m]

def build (q : Board S n) (f : Frame S n m) (i : S) : Image S n m :=
  let a := f i
  let wire := emit q a
  let next := update q f i
  let key := fun x => (memory a (q i x),wire x,a.observe x)
  let result := fun x => (next x,a.reply x)
  ⟨a.sender,Vector.ofFn (lookup (q a.sender) wire 0),
    flat fun old j => lookup key result (0,0) (memory a old, unpack j)⟩

/-- Each counted operation needs only the installed image and a local address. -/
def publish (h : Image S n m) (old : Fin n) := read h.publish old

def settle (h : Image S n m) (old wire : Fin n) (fresh : Fin m) :=
  read h.settle (index old (index wire fresh))

theorem sent (q : Board S n) (f : Frame S n m) (i : S) (x : Fin n) :
    publish (build q f i) (q (f i).sender x) = (emit q (f i) x,1) := by
  change (tab _ _,1) = _
  rw [tab_eq]
  exact congrArg (fun z => (z,1)) (lookup_ok _ _ _
    (fun _ _ e => (signal_eq _ _ _ _).mpr (.localEq e)) x)

theorem received (q : Board S n) (f : Frame S n m) (i : S) (x : Fin n)
    (d : refines (know (update q f)) (slot f).due) :
    settle (build q f i) (q i x) (emit q (f i) x) ((f i).observe x) =
      ((update q f i x,(f i).reply x),1) := by
  unfold settle build
  simp only [one,unpackIndex]
  congr 1
  apply lookup_ok (x:=x)
  intro u v e
  simp only [Prod.mk.injEq] at e
  have h := (update_eq q f i u v).mpr e
  exact Prod.ext h (d i u v h)

end Koto.Telltale
