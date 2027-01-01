import GrovePromise

/-! Two-phase target. Saved data are exactly the local samples and child bids.
A paired word is one read under the explicit packed-cell assumption. -/
namespace Koto.Grove
open Braid

variable {X Y U D Z T : Type} {a b c f n m j : Nat}

structure Machine (X Y U D : Type) where
  Image : Type
  Saved : Type
  send : Image → X → U × Saved × Nat
  returnTo : Image → Saved → D → Y × Nat

structure Compiler (p : Port X Y U D) extends Machine X Y U D where
  emit : p.Body → Image
  nodes : Nat
  exactCost : ∀ k x,
    let msg := send (emit k) x
    msg.1 = p.ask x ∧ msg.2.2 = nodes ∧
    ∀ d, returnTo (emit k) msg.2.1 d = (p.play k x d,nodes)

def endpoint (u : Fin n → Fin a) (Y : Type) (b : Nat) [NeZero b] :
    Compiler (leaf u Y (Fin b)) where
  Image := Vector (Fin a) n × Vector Y (n*b)
  Saved := Fin n
  send code x := ((read code.1 x).1,x,(read code.1 x).2)
  returnTo code x d := read code.2 (index x d)
  emit k := (Vector.ofFn u,flat k)
  nodes := 1
  exactCost k x := by
    refine ⟨?_,rfl,fun d => one k x d⟩
    simp [Braid.read,Vector.get,Vector.ofFn,leaf]
    rfl

def ternary [NeZero c] [NeZero m] (h : Fin a → Fin c → Fin m → Y) :=
  flat (fun ac d => h (unpack ac).1 (unpack ac).2 d)

theorem one3 [NeZero c] [NeZero m] (h : Fin a → Fin c → Fin m → Y)
    (i : Fin a) (k : Fin c) (d : Fin m) :
    read (ternary h) (index (index i k) d) = (h i k d,1) := by
  simp only [ternary,one,unpackIndex]

variable {l : Port X Y (Fin a) (Fin b)} {r : Port Z T (Fin c) (Fin f)}
  (s : Compiler l) (t : Compiler r) [NeZero c]

def relay (u : Fin a → Fin c → Fin n) (m : Nat) [NeZero m] :
    Compiler (join l r u (Fin m)) where
  Image := s.Image × t.Image × Vector (Fin n) (a*c) × Vector (Fin b × Fin f) (a*c*m)
  Saved := s.Saved × t.Saved × Fin a × Fin c
  send code w :=
    let i := s.send code.1 w.1
    let k := t.send code.2.1 w.2
    let v := read code.2.2.1 (index i.1 k.1)
    (v.1,(i.2.1,k.2.1,i.1,k.1),i.2.2 + k.2.2 + v.2)
  returnTo code held d :=
    let pair := read code.2.2.2 (index (index held.2.2.1 held.2.2.2) d)
    let i := s.returnTo code.1 held.1 pair.1.1
    let k := t.returnTo code.2.1 held.2.1 pair.1.2
    ((i.1,k.1),i.2+k.2+pair.2)
  emit k := (s.emit k.1,t.emit k.2.1,flat u,ternary k.2.2)
  nodes := s.nodes + t.nodes + 1
  exactCost k w := by
    obtain ⟨h,i,d⟩ := s.exactCost k.1 w.1
    obtain ⟨g,j,e⟩ := t.exactCost k.2.1 w.2
    simp only [h,i,g,j,one,one3,d,e]
    exact ⟨rfl,trivial,fun _ => rfl⟩

/-- Fuse the root offer and return into a single table indexed by both
children's messages and the late request. No dummy root transmission. -/
def fuse {u : Fin a → Fin c → U} [NeZero j] (k : Plan (join l r u D) (Fin j)) :=
  (s.emit k.body.1,t.emit k.body.2.1,
    ternary (fun i v q => k.body.2.2 i v (k.reply (u i v) q)))

def run {j : Nat}
    (code : s.Image × t.Image × Vector (Fin b × Fin f) (a*c*j))
    (w : X × Z) (q : Fin j) :=
  let i := s.send code.1 w.1
  let v := t.send code.2.1 w.2
  let pair := read code.2.2 (index (index i.1 v.1) q)
  let x := s.returnTo code.1 i.2.1 pair.1.1
  let z := t.returnTo code.2.1 v.2.1 pair.1.2
  ((x.1,z.1),i.2.2 + v.2.2 + pair.2 + x.2 + z.2)

theorem direct {u : Fin a → Fin c → U} [NeZero j] {k : Plan (join l r u D) (Fin j)}
    {g : Fin j → X × Z → Y × T} (ok : Works g k) (w : X × Z) (q : Fin j) :
    run s t (fuse s t k) w q = (g q w,2 * (s.nodes + t.nodes) + 1) := by
  obtain ⟨h,i,d⟩ := s.exactCost k.body.1 w.1
  obtain ⟨v,z,e⟩ := t.exactCost k.body.2.1 w.2
  simp only [run,fuse,h,i,v,z,one3,d,e]
  exact Prod.ext (ok q w) (by dsimp; omega)

end Koto.Grove
