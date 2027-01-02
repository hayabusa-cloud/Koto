import Proof.SourceFunction

/-! Ordinary and recursive call substitution. Passing a value under a
    bounded type binder weakens its membership evidence. The demand
    equation for each bound argument remains unchanged. -/
namespace Koto.SourceType
open RecursiveFunctions (under)
open RecursiveFunctions.Usage (Mode demand mark fresh)

def Maps (Γ Δ : List Ty) (r : Nat → Nat) :=
  ∀ i a, Γ[i]? = some a → Δ[r i]? = some a

def Values (rows : Rows) (Ξ : Context) (δ : Facts) (Γ Δ : List Ty) (s : Nat → Expr) :=
  ∀ i a u, Γ[i]? = some a → Forms rows Ξ a (.value u) → Has rows Ξ δ Δ (s i) a

variable {Γ Δ : List Ty} {r : Nat → Nat} {rows : Rows} {Ξ : Context} {δ : Facts}
  {a b : Ty} {e : Expr} {s : Nat → Expr} {u : Mode}

theorem Maps.up (m : Maps Γ Δ r) (a : Ty) : Maps (a::Γ) (a::Δ) (under r) := by
  intro i t hit; cases i with
  | zero => exact hit
  | succ i => exact m i _ hit

theorem Maps.types (m : Maps Γ Δ r) : Maps (raise Γ) (raise Δ) r := by
  intro i t hit
  simp only [raise,List.getElem?_map,Option.map_eq_some_iff] at *
  obtain ⟨v,p,q⟩ := hit
  exact ⟨v,m _ _ p,q⟩

theorem Parameter.rename (p : Parameter u e) (r : Nat → Nat) :
    Parameter u (e.rename (under r)) := by
  have eq : mark 0 ∘ under r = mark 0 := by funext i; cases i <;> rfl
  simpa only [Parameter,Expr.raw_rename,RecursiveFunctions.Usage.rename,eq] using p

theorem Has.rename (d : Has rows Ξ δ Γ e a) (m : Maps Γ Δ r) :
    Has rows Ξ δ Δ (e.rename r) a := by
  induction d generalizing Δ r with
  | var hit arg => exact .var (m _ _ hit) arg
  | unit => exact .unit
  | lam h p _ ih => exact .lam h (p.rename _) (ih (m.up _))
  | recFun h p _ ih => exact .recFun h (p.rename _) (ih ((m.up _).up _))
  | app _ _ f x => exact .app (f m) (x m)
  | tabs v q _ ih => exact .tabs (by rw [Val,Expr.raw_rename]; exact v.rename _) q fun u h => ih u h m.types
  | inst _ arg ok sat ih => exact .inst (ih m) arg ok sat
  | conv _ h ih => exact .conv (ih m) h

theorem Has.weaken (d : Has rows Ξ δ Γ e a) (b : Ty) :
    Has rows Ξ δ (b::Γ) (e.rename Nat.succ) a := d.rename fun _ _ h => h

theorem Has.raise (d : Has rows Ξ δ Γ e a) (u : Mode) (f : Ty) :
    Has rows (push u Ξ) (δ.enter f) (SourceType.raise Γ) (e.types (Ty.var ∘ Nat.succ)) (a.rename Nat.succ) := by
  have lift : Ty.sub (Ty.var ∘ Nat.succ) = Ty.rename Nat.succ :=
    funext fun t => (Ty.rename_eq t _).symm
  have eq : pull rows (Ty.var ∘ Nat.succ) (push u Ξ) = Ξ := by funext i; rfl
  rw [← eq] at d
  simpa only [lift,SourceType.raise] using d.types (Supplies.weaken _ _ f)

theorem Values.up (supply : Values rows Ξ δ Γ Δ s) (a : Ty) :
    Values rows Ξ δ (a::Γ) (a::Δ) (Expr.liftSub s) := by
  intro i t u hit ok; cases i with
  | zero => exact .var hit ok
  | succ i => exact (supply _ _ _ hit ok).weaken _

theorem Values.raise (supply : Values rows Ξ δ Γ Δ s) (u : Mode) (f : Ty) :
    Values rows (push u Ξ) (δ.enter f) (SourceType.raise Γ) (SourceType.raise Δ) (Expr.raise s) := by
  intro i t w hit ok
  rw [SourceType.raise,List.getElem?_map,Option.map_eq_some_iff] at hit
  obtain ⟨b,p,rfl⟩ := hit
  rw [← formed,shift,formed] at ok
  exact (supply i _ _ p ok).raise _ _

theorem Values.id (Γ : List Ty) : Values rows Ξ δ Γ Γ Expr.var :=
  fun _ _ _ h p => .var h p

theorem Values.cons (env : Values rows Ξ δ Γ Δ s) (d : Has rows Ξ δ Δ e a) :
    Values rows Ξ δ (a::Γ) Δ (Expr.push e s) := by
  intro i t u hit ok; cases i with
  | zero => cases Option.some.inj hit; exact d
  | succ i => exact env _ _ _ hit ok

theorem Parameter.sub (p : Parameter u e) (s : Nat → Expr) :
    Parameter u (e.sub (Expr.liftSub s)) := by simpa only [Parameter,Expr.raw_sub,Expr.raw_lift,fresh] using p

theorem raised_values (vs : ∀ i, Val (s i)) : ∀ i, Val (Expr.raise s i) := by
  intro i; rw [Val,Expr.raise,Expr.raw_types]; exact vs i

theorem lift_values (vs : ∀ i, Val (s i)) : ∀ i, Val (Expr.liftSub s i)
  | 0 => .var
  | i+1 => by rw [Val,Expr.liftSub,Expr.raw_rename]; exact (vs i).rename _

theorem Has.values (d : Has rows Ξ δ Γ e a) (vs : ∀ i, Val (s i))
    (env : Values rows Ξ δ Γ Δ s) : Has rows Ξ δ Δ (e.sub s) a := by
  induction d generalizing Δ s with
  | var hit arg => exact env _ _ _ hit arg
  | unit => exact .unit
  | lam h p _ ih => exact .lam h (p.sub _) (ih (lift_values vs) (env.up _))
  | recFun h p _ ih =>
    exact .recFun h (p.sub _) (ih (lift_values (lift_values vs)) ((env.up _).up _))
  | app _ _ f x => exact .app (f vs env) (x vs env)
  | tabs v q _ ih =>
    refine .tabs ?_ q fun u h => ih u h (raised_values vs) (env.raise _ _)
    rw [Val,Expr.raw_sub,Expr.raw_raise]; exact v.sub vs
  | inst _ arg ok sat ih => exact .inst (ih vs env) arg ok sat
  | conv _ h ih => exact .conv (ih vs env) h

end Koto.SourceType
