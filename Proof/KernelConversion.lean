import Proof.KernelImage

/-! Converting execution state uses no equality test on the concrete
    carrier. Constants move forward and callbacks take operands back. -/
namespace Koto.Kernel

structure Conversion (U X : Type) where
  encode : U → X
  decode : X → U

namespace Conversion
open Relational
variable {U X W : Type} (C : Conversion U X)

def atom : Atom U → Atom X
  | .var i => .var i
  | .lit v => .lit (C.encode v)
  | .map f a => .map (fun x => C.encode (f (C.decode x))) (atom a)
  | .pair f a b => .pair (fun x y => C.encode (f (C.decode x) (C.decode y)))
      (atom a) (atom b)

def arguments : Arguments U → Arguments X
  | .nil => .nil
  | .cons a f xs => .cons (C.atom a) (f ∘ C.decode) (arguments xs)

def term : Term U → Term X
  | .ret a => .ret (C.atom a)
  | .bind p q => .bind (term p) (term q)
  | .branch f a p q => .branch (f ∘ C.decode) (C.atom a) (term p) (term q)
  | .perform o a => .perform o (C.atom a)
  | .handle h p => .handle h (term p)
  | .call addr a => .call (addr ∘ C.decode) (C.atom a)
  | .runPure e xs => .runPure e (C.arguments xs)
  | .action a => .action a

def clause : Clause U → Clause X
  | .stop p => .stop (C.term p)
  | .resume a p => .resume (C.atom a) (C.term p)
  | .bind p c => .bind (C.term p) (clause c)
  | .branch f a p q => .branch (f ∘ C.decode) (C.atom a) (clause p) (clause q)

def stack (ks : Stack U) : Stack X :=
  ks.map fun
    | .bind p => .bind (C.term p)
    | .handler h => .handler h

def program (P : Program U) : Program X where
  code i := C.term (P.code i)
  handler h := ⟨C.term (P.handler h).onReturn,
    fun o => ((P.handler h).lookup o).map fun (d,c) => (d,C.clause c)⟩
  pureValue e := C.encode (P.pureValue e)
  reply a b := C.encode (P.reply a b)

def gate (g : Gate U W) : Gate X W :=
  ⟨g.extendsTo,fun w o a v => g.permits w o (C.decode a) (C.decode v)⟩

def decodeLabel : Label X W → Label U W
  | .silent => .silent
  | .save => .save
  | .resume n w u => .resume n w (C.decode u)
  | .io e => .io e

/-- Both representations implement one source. In particular U may be
    the source itself with its observational equivalence. -/
structure Respects {V : Type} (R : V → U → Prop) (T : V → X → Prop) : Prop where
  encode : ∀ {x y}, R x y → T x (C.encode y)
  decode : ∀ {x z}, T x z → R x (C.decode z)

namespace Respects
variable {V : Type} {C : Conversion U X} {R : V → U → Prop} {T : V → X → Prop}
  (ok : C.Respects R T)
include ok

theorem atoms (r : Atoms R a b) : Atoms T a (C.atom b) := by
  induction r with
  | var => exact .var
  | lit v => exact .lit (ok.encode v)
  | map f _ ih => exact .map (fun _ _ h => ok.encode (f _ _ (ok.decode h))) ih
  | pair f _ _ ih jh =>
    exact .pair (fun _ _ _ _ h k => ok.encode (f _ _ _ _ (ok.decode h) (ok.decode k))) ih jh

theorem operands (r : Operands R xs ys) : Operands T xs (C.arguments ys) := by
  induction r with
  | nil => exact .nil
  | cons a f _ ih => exact .cons (ok.atoms a) (fun _ _ h => f _ _ (ok.decode h)) ih

theorem terms (r : Terms R p q) : Terms T p (C.term q) := by
  induction r with
  | ret a => exact .ret (ok.atoms a)
  | bind _ _ ih jh => exact .bind ih jh
  | branch f a _ _ ih jh => exact .branch (fun _ _ h => f _ _ (ok.decode h)) (ok.atoms a) ih jh
  | perform a => exact .perform (ok.atoms a)
  | handle _ ih => exact .handle ih
  | call f a => exact .call (fun _ _ h => f _ _ (ok.decode h)) (ok.atoms a)
  | runPure args => exact .runPure (ok.operands args)
  | action => exact .action

theorem arms (r : Arms R c e) : Arms T c (C.clause e) := by
  induction r with
  | stop p => exact .stop (ok.terms p)
  | resume a p => exact .resume (ok.atoms a) (ok.terms p)
  | bind p _ ih => exact .bind (ok.terms p) ih
  | branch f a _ _ ih jh => exact .branch (fun _ _ h => f _ _ (ok.decode h)) (ok.atoms a) ih jh

theorem frames (r : Frames R ks js) : Frames T ks (C.stack js) := by
  induction r with
  | nil => exact .nil
  | bind p _ ih => exact .bind (ok.terms p) ih
  | handler _ ih => exact .handler ih

theorem programs {P : Program V} {Q : Program U} (env : Programs R P Q) :
    Programs T P (C.program Q) := by
  refine ⟨fun i => ok.terms (env.code i),fun i => ok.terms (env.returns i),?_,
    fun e => ok.encode (env.pureValue e),fun a b => ok.encode (env.reply a b)⟩
  intro h o
  have r := env.cuts h o
  simp only [program]
  generalize (P.handler h).lookup o = a, (Q.handler h).lookup o = b at *
  cases r with
  | none => exact .none
  | some c => exact .some (ok.arms c)

theorem gates {g : Gate V W} {f : Gate U W} (law : Gates R g f) :
    Gates T g (C.gate f) where
  world := law.world
  answer w o a b x y h k := law.answer w o a (C.decode b) x (C.decode y)
    (ok.decode h) (ok.decode k)

end Respects

theorem history {R : U → X → Prop} (covers : ∀ x, R (C.decode x) x)
    (ls : List (Label X W)) : History R (ls.map C.decodeLabel) ls := by
  induction ls with
  | nil => exact .nil
  | cons l _ ih =>
    refine .cons ?_ ih
    cases l with
    | silent => exact .silent
    | save => exact .save
    | resume => exact .resume (covers _)
    | io => exact .io

end Conversion
end Koto.Kernel
