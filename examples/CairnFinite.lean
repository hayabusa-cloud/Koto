import CairnPort

namespace Koto.Cairn

variable {I E W D H O : Type}

def finitely (p : Facts I W) (xs : List (Pair I W)) : Facts I W :=
  fun t => t ∈ xs ∧ p t

namespace Net

inductive Law (I E W O : Type)
  | bound (e : E) (x : W)
  | step (e : E) (x y : W)
  | reader (r : Request I E W)
  | publish (o : Pair O W)

variable (n : Net I E W D H O)

def left : Law I E W O → List (Pair I W)
  | .step e x y => ask (n.hear e) x y
  | .reader r => ask r.ports r.x r.y
  | _ => []

def right : Law I E W O → List (Pair O W)
  | .publish o => [o]
  | _ => []

def test (p : Facts I W) (q : Facts O W) : Law I E W O → Code E W D → Prop
  | .bound e x, c => c (e,x) ∈ n.menu e
  | .step e x y, c => n.sense e x = n.sense e y → holds p (ask (n.hear e) x y) →
      EqualOn c (n.past e) x y → c (e,x) = c (e,y)
  | .reader r, c => n.need r → holds p (ask r.ports r.x r.y) → ¬ EqualOn c r.wires r.x r.y
  | .publish t, c => q t → ¬ same (out n c) t

variable {p : Facts I W} {q : Facts O W}

theorem all {c : Code E W D} :
    (∀ r, n.test p q r c) ↔ n.Legal p c ∧ ∀ t, q t → ¬ same (out n c) t := by
  constructor
  · exact fun h => ⟨⟨fun e x => h (.bound e x),fun e x y => h (.step e x y),
      fun r => h (.reader r)⟩,fun t => h (.publish t)⟩
  rintro ⟨⟨m,l,w⟩,a⟩ (⟨e,x⟩|⟨e,x,y⟩|⟨r⟩|⟨t⟩)
  · exact m e x
  · exact l e x y
  · exact w r
  · exact a t

def rows (es : List E) (x y : W) := es.map (·,x) ++ es.map (·,y)

theorem copy {es : List E} {x y : W} {c d : Code E W D}
    (eq : ∀ t ∈ rows es x y, c t = d t) (e : E) (m : e ∈ es) :
    c (e,x) = c (e,y) ↔ d (e,x) = d (e,y) := by
  rw [eq (e,x) (List.mem_append_left _ (List.mem_map.mpr ⟨e,m,rfl⟩)),
      eq (e,y) (List.mem_append_right _ (List.mem_map.mpr ⟨e,m,rfl⟩))]

theorem support (r : Law I E W O) : Loom.Local (n.test p q r) := by
  cases r with
  | bound e x =>
    refine ⟨[(e,x)],fun c d eq h => ?_⟩
    change d (e,x) ∈ n.menu e
    rw [← eq (e,x) List.mem_cons_self]
    exact h
  | step e x y =>
    refine ⟨rows (e :: n.past e) x y,fun c d eq h a b k => ?_⟩
    exact (copy eq e List.mem_cons_self).mp
      (h a b (fun j m => (copy eq j (.tail _ m)).mpr (k j m)))
  | reader r =>
    exact ⟨rows r.wires r.x r.y,fun c d eq h a b k =>
      h a b (fun j m => (copy eq j m).mpr (k j m))⟩
  | publish o =>
    exact ⟨rows [n.expose o.1] o.2.1 o.2.2,fun c d eq h a b =>
      h a ((copy eq _ List.mem_cons_self).mpr b)⟩

/-- A failed change can always be witnessed by a finite set of inherited
coincidences and a finite set of outstanding distinctions, jointly. -/
theorem finite :
    n.Fits p q ↔ ∀ l r, n.Fits (finitely p l) (finitely q r) := by
  constructor
  · rintro ⟨c,h,g⟩ l r
    exact ⟨c,n.strengthen (fun _ m => m.2) h,fun t m => g t m.2⟩
  intro sat
  have bound : ∀ a : E × W, ∃ r, ∀ c, n.test p q r c → c a ∈ n.menu a.1 :=
    fun a => ⟨.bound a.1 a.2,fun _ h => h⟩
  suffices ∃ c, ∀ r, n.test p q r c by
    obtain ⟨c,h⟩ := this
    exact ⟨c,(n.all.mp h).1,(n.all.mp h).2⟩
  apply (Loom.compact _ n.support (fun a => n.menu a.1) bound).mpr
  intro rs
  obtain ⟨c,h,g⟩ := sat (rs.flatMap n.left) (rs.flatMap right)
  refine ⟨c,fun r m => ?_⟩
  have pin : holds p (n.left r) → holds (finitely p (rs.flatMap n.left)) (n.left r) :=
    fun v t a => ⟨List.mem_flatMap.mpr ⟨r,m,a⟩,v t a⟩
  cases r with
  | bound e x => exact h.1 e x
  | step e x y => exact fun a b => h.2.1 e x y a (pin b)
  | reader r => exact fun a b => h.2.2 r a (pin b)
  | publish o => exact fun a => g o ⟨List.mem_flatMap.mpr ⟨_,m,List.mem_cons_self⟩,a⟩

end Net
end Koto.Cairn
