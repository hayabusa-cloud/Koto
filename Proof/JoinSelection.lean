import Proof.JoinArguments

/-! A join can move its choice into pure definitions when both predecessors
    move the same owners to the same parameters. Both original vectors are
    checked in their incoming scope before this choice of representation. -/
namespace Koto.JoinSelection

open Sequence (Ty Value Kind)
open Surface (Expr Env Context lookup lookupType)
open OwnedSurface (Line)
open JoinArguments (Params Scope Source)

inductive Column where
  | scalar (name : String) (ty : Ty) (yes no : Expr)
  | owner (name src : String)

def column : String × JoinArguments.ParamType → Line → Line → Option Column
  | (name,.scalar ty), .define x y, .define z n =>
    if x = name ∧ z = name then some (.scalar name ty y n) else none
  | (name,.owner _), .move x a, .move z b =>
    if x = name ∧ z = name ∧ a = b then some (.owner name a) else none
  | _, _, _ => none

def align : Params → List Line → List Line → Option (List Column)
  | [], [], [] => some []
  | f::ps, y::ys, n::ns => do
    let c ← column f y n
    return c :: (← align ps ys ns)
  | _, _, _ => none

inductive Choice where
  | edge (reply : Bool)
  | merged (guardExpr : Expr)

def Column.name : Column → String
  | .scalar n .. | .owner n _ => n

def valueAt : Choice → Ty → Expr → Expr → Expr
  | .edge b, _, y, n => if b then y else n
  | .merged t, .bool, y, n => .choose t y n
  | .merged _, .unit, _, _ => .literal .unit

def Column.line (choice : Choice) : Column → Line
  | .owner n src => .move n src
  | .scalar n ty y no => .define n (valueAt choice ty y no)

def bindColumns (cs : List Column) (choice : Choice) (tail : OwnedSurface.Source) : OwnedSurface.Source :=
  cs.foldr (fun c p => .seq (c.line choice) p) tail

def build : JoinArguments.Build := fun test ps yes no tail =>
  match align ps yes no with
  | some cs => bindColumns cs (.merged test) tail
  | none => JoinArguments.separate test ps yes no tail

abbrev compact := JoinArguments.expandWith build

def elaborate (ds : OwnedSurface.Inputs) (p : Source) : Option Surface.Program := do
  OwnedSurface.elaborate ds (← compact ⟨[],ds⟩ p)

private theorem column_edges {f : String × JoinArguments.ParamType} (ok : column f y n = some c) :
    c.line (.edge true) = y ∧ c.line (.edge false) = n := by
  rcases f with ⟨key,ty⟩
  cases ty <;> cases y <;> cases n <;> simp only [column] at ok <;> try contradiction
  all_goals split at ok <;> first | contradiction | cases Option.some.inj ok; simp_all [Column.line,valueAt]

/-- The representation choice retains the actual operands on both original edges. -/
theorem align_edges (ok : align ps ys ns = some cs) :
    cs.map (Column.line (.edge true)) = ys ∧ cs.map (Column.line (.edge false)) = ns := by
  induction ps generalizing ys ns cs with
  | nil =>
    cases ys <;> cases ns <;> simp_all [align]
  | cons f ps ih =>
    cases ys <;> cases ns <;> simp only [align] at ok <;> try contradiction
    obtain ⟨c,hc,hrest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest,hr,eq⟩ := Option.bind_eq_some_iff.mp hrest
    cases Option.some.inj eq
    obtain ⟨y,n⟩ := column_edges hc
    obtain ⟨ys,ns⟩ := ih hr
    simp [y,n,ys,ns]

def signature (s : Scope) (cs : List Column) : Prop :=
  ∀ c ∈ cs, match c with
  | .scalar name t y n =>
    lookupType name s.values = none ∧ y.infer s.values = some t ∧ n.infer s.values = some t
  | .owner _ _ => True

private def declared (s : Scope) : Params → List Line → Prop
  | [], [] => True
  | (key,.scalar ty)::ps, (.define x e)::ls =>
    x = key ∧ e.infer s.values = some ty ∧ declared s ps ls
  | (key,.owner k)::ps, (.move x src)::ls =>
    x = key ∧ s.owners.lookup src = some k ∧ declared s ps ls
  | _, _ => False

private theorem checked_lines {s : Scope} (ok : JoinArguments.arguments s ps es = some ls) :
    declared s ps ls := by
  induction ps generalizing es ls with
  | nil => cases es <;> simp_all [JoinArguments.arguments,declared]
  | cons f ps ih =>
    rcases f with ⟨key,ty⟩
    cases es with
    | nil => cases ty <;> cases ok
    | cons e es =>
      cases ty with
      | scalar t =>
        by_cases h : e.infer s.values = some t
        · simp [JoinArguments.arguments,h,guard,Option.bind_eq_some_iff] at ok
          obtain ⟨rest,hr,rfl⟩ := ok
          exact ⟨rfl,h,ih hr⟩
        · simp [JoinArguments.arguments,h,guard] at ok; cases ok
      | owner k =>
        cases e <;> try cases ok
        rename_i src
        by_cases h : s.owners.lookup src = some k
        · simp [JoinArguments.arguments,h,guard,Option.bind_eq_some_iff] at ok
          obtain ⟨rest,hr,rfl⟩ := ok
          exact ⟨rfl,h,ih hr⟩
        · simp [JoinArguments.arguments,h,guard] at ok; cases ok


/-- The ordered assignments of source owners to parameter names. -/
def ownerMoves : List Line → List (String × String)
  | [] => []
  | .move dst src :: ls => (dst,src)::ownerMoves ls
  | _::ls => ownerMoves ls

private theorem align_declared {s : Scope} (hy : declared s ps ys) (hn : declared s ps ns) :
    (align ps ys ns).isSome = true ↔ ownerMoves ys = ownerMoves ns := by
  induction ps generalizing ys ns with
  | nil => cases ys <;> cases ns <;> simp_all [declared,align,ownerMoves]
  | cons f ps ih =>
    rcases f with ⟨key,ty⟩
    cases ys with
    | nil => cases ty <;> contradiction
    | cons l ys =>
      cases ns with
      | nil => cases ty <;> contradiction
      | cons r ns =>
        cases ty <;> cases l <;> cases r <;> try contradiction
        all_goals
          obtain ⟨rfl,validLeft,hy⟩ := hy
          obtain ⟨rfl,validRight,hn⟩ := hn
          have tail := ih hy hn
        · cases h : align ps ys ns <;> simp_all [align,column,ownerMoves]
        · rename_i src dst other
          by_cases same : src = other
          · cases same
            cases h : align ps ys ns <;> simp_all [align,column,ownerMoves]
          · simp [align,column,ownerMoves,same]

/-- For admitted argument vectors the lowering chooses a single move prefix
    exactly when the two ordered owner assignments agree. -/
theorem align_iff_moves {s : Scope}
    (left : JoinArguments.arguments s ps y = some ys) (right : JoinArguments.arguments s ps n = some ns) :
    (align ps ys ns).isSome = true ↔ ownerMoves ys = ownerMoves ns :=
  align_declared (checked_lines left) (checked_lines right)

private theorem aligned_signature (found : align ps ys ns = some cs)
    (hy : declared s ps ys) (hn : declared s ps ns)
    (fresh : ∀ f ∈ ps, lookupType f.1 s.values = none) : signature s cs := by
  induction ps generalizing cs ys ns with
  | nil =>
    cases ys <;> cases ns <;> simp_all [align,signature]
  | cons f ps ih =>
    cases ys with
    | nil => cases found
    | cons l ys =>
      cases ns with
      | nil => cases found
      | cons r ns =>
        obtain ⟨c,head,hrest⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨rest,tail,eq⟩ := Option.bind_eq_some_iff.mp hrest
        cases Option.some.inj eq
        intro x hit
        rcases f with ⟨name,ty⟩
        have leftFresh := fresh (name,ty) List.mem_cons_self
        have tailFresh := fun (f' : String × JoinArguments.ParamType) (h : f' ∈ ps) =>
          fresh f' (List.mem_cons_of_mem _ h)
        cases ty <;> cases l <;> cases r <;> try contradiction
        all_goals
          simp only [column] at head
          split at head <;> try contradiction
          cases Option.some.inj head
          rcases List.mem_cons.mp hit with rfl | member
          · first | trivial | exact ⟨leftFresh,hy.2.1,hn.2.1⟩
          · exact ih tail hy.2.2 hn.2.2 tailFresh _ member

theorem checked_signature {s inner : Scope} (names : JoinArguments.extend s ps = some inner)
    (left : JoinArguments.arguments s ps y = some ys) (right : JoinArguments.arguments s ps n = some ns)
    (found : align ps ys ns = some cs) : signature s cs :=
  aligned_signature found (checked_lines left) (checked_lines right) (JoinArguments.extend_fresh_values names)

/-- Extending the evaluation environment at fresh names preserves every
    expression already typed in the incoming scope. -/
def AgreesOn (ctx : Context) (base later : Env) : Prop :=
  ∀ x ty, lookupType x ctx = some ty → lookup x base = lookup x later

private theorem AgreesOn.add (h : AgreesOn ctx base later) (fresh : lookupType name ctx = none)
    (v : Value) : AgreesOn ctx base ((name,v)::later) := by
  intro x ty read
  have ne : x ≠ name := by rintro rfl; simp [fresh] at read
  simp [lookup,ne,h x ty read]

private theorem eval_agrees {e : Expr} (typed : e.infer ctx = some ty) (agree : AgreesOn ctx base later) :
    e.eval base = e.eval later := by
  induction e generalizing ty with
  | literal => rfl
  | var x => exact agree x ty typed
  | choose t y n it iy ino =>
    simp only [Expr.infer] at typed
    split at typed
    next hs =>
      simp [Expr.eval, it hs.1,iy hs.2.1,ino hs.2.2]
    next => cases typed

private theorem value_select (models : Surface.EnvModels base ctx) (ag : AgreesOn ctx base env)
    (test : t.infer ctx = some .bool) (hv : t.eval base = some (.bool bit))
    (hy : y.infer ctx = some ty) (hn : n.infer ctx = some ty) :
    (valueAt (.merged t) ty y n).eval env = (valueAt (.edge bit) ty y n).eval env := by
  cases ty with
  | bool =>
    have tv := (eval_agrees test ag).symm.trans hv
    cases bit <;> simp [valueAt,Expr.eval,tv]
  | unit =>
    have unit (e : Expr) (he : e.infer ctx = some .unit) : e.eval env = some .unit := by
      obtain ⟨v,found,ht⟩ := Surface.Expr.eval_typed he models
      cases v with
      | unit => exact (eval_agrees he ag).symm.trans found
      | bool => cases ht
    cases bit <;> simp [valueAt,Expr.eval,unit y hy,unit n hn]

/-- The ordinary scalar definitions visible after lexical moves have erased. -/
def surfacePrefix (cs : List Column) (c : Choice) (p : Surface.Program) : Surface.Program :=
  match cs with
  | [] => p
  | .owner _ _ :: rest => surfacePrefix rest c p
  | .scalar name t y n :: rest =>
    .define name (valueAt c t y n) (surfacePrefix rest c p)

/-- Equality of specialized programs for every continuation, including
    continuations which later receive, suspend or release a physical slot. -/
theorem specializes_prefix (cs : List Column) (well : signature s cs)
    (models : Surface.EnvModels base s.values) (agree : AgreesOn s.values base env)
    (test : t.infer s.values = some .bool) (hv : t.eval base = some (.bool bit)) (tail : Surface.Program) :
    Surface.specialize (surfacePrefix cs (.merged t) tail) env =
      Surface.specialize (surfacePrefix cs (.edge bit) tail) env := by
  induction cs generalizing env with
  | nil => rfl
  | cons col cs ih =>
    have tailSig : signature s cs := fun c hc => well c (List.mem_cons_of_mem _ hc)
    cases col with
    | owner => exact ih tailSig agree
    | scalar name ty y n =>
      obtain ⟨fresh,hy,hn⟩ := well _ List.mem_cons_self
      simp only [surfacePrefix,Surface.specialize,value_select models agree test hv hy hn]
      cases ev : (valueAt (.edge bit) ty y n).eval env with
      | none => rfl
      | some v => exact ih tailSig (agree.add fresh v)


/-- A syntactic path through the source, including those excluded by a
    constant guard. Scalar right-hand sides do not change lexical ownership. -/
def HasWord (p : OwnedSurface.Source) (w : List Line) : Prop :=
  ∃ path, OwnedSurface.word p path = some w

private theorem seq_word (l : Line) (p : OwnedSurface.Source) (w : List Line) :
    HasWord (.seq l p) w ↔ ∃ tail, w = l.ownershipLine :: tail ∧ HasWord p tail := by
  constructor
  · rintro ⟨path,h⟩
    obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨tail,rfl,path,ht⟩
  · rintro ⟨tail,rfl,path,h⟩
    exact ⟨path, by simp [OwnedSurface.word,h]⟩

private theorem branch_word (t : Expr) (p q : OwnedSurface.Source) (w : List Line) :
    HasWord (.branch t p q) w ↔ HasWord p w ∨ HasWord q w := by
  constructor
  · rintro ⟨path,h⟩
    cases path with
    | nil => cases h
    | cons bit path => cases bit with
      | false => exact .inr ⟨path,h⟩
      | true => exact .inl ⟨path,h⟩
  · rintro (⟨path,h⟩ | ⟨path,h⟩)
    · exact ⟨true::path,h⟩
    · exact ⟨false::path,h⟩

private theorem bindings_word (ls : List Line) (p : OwnedSurface.Source) (w : List Line) :
    HasWord (ls.foldr .seq p) w ↔
      ∃ tail, w = ls.map Line.ownershipLine ++ tail ∧ HasWord p tail := by
  induction ls generalizing w with
  | nil => simp
  | cons l ls ih =>
    rw [List.foldr_cons,seq_word]
    constructor
    · rintro ⟨rest,rfl,h⟩
      obtain ⟨tail,rfl,ht⟩ := (ih _).mp h
      exact ⟨tail,rfl,ht⟩
    · rintro ⟨tail,rfl,ht⟩
      exact ⟨_,rfl,(ih _).mpr ⟨tail,rfl,ht⟩⟩

theorem bind_lines (cs : List Column) (ch : Choice) (p : OwnedSurface.Source) :
    bindColumns cs ch p = (cs.map (Column.line ch)).foldr .seq p := by
  simp [bindColumns,List.foldr_map]


private def nextEnv (env : OwnedSurface.Env) : List Column → Option OwnedSurface.Env
  | [] => some env
  | col::cs => (OwnedSurface.bindingEnv env (col.line (.edge true))).bind (fun next => nextEnv next cs)

/-- Resolving the actual ownership prefixes gives one lexical environment for
    the body on both edges. Only the ordinary scalar definitions can differ. -/
private theorem program_bindings (cs : List Column) (ch : Choice) (env : OwnedSurface.Env)
    (p : OwnedSurface.Source) :
    OwnedSurface.programAt env (bindColumns cs ch p) = (do
      let inner ← nextEnv env cs
      let tail ← OwnedSurface.programAt inner p
      return surfacePrefix cs ch tail) := by
  induction cs generalizing env with
  | nil => simp [bindColumns,nextEnv,surfacePrefix]
  | cons col cs ih =>
    change OwnedSurface.programAt env (.seq (col.line ch) (bindColumns cs ch p)) = _
    cases col with
    | owner name src =>
      simp only [Column.line,OwnedSurface.program_move,nextEnv]
      cases h : OwnedSurface.bindingEnv env (.move name src) with
      | none => rfl
      | some outer => exact ih outer
    | scalar name ty y n =>
      simp only [Column.line,OwnedSurface.program_define,nextEnv]
      rw [OwnedSurface.binding_define env name (valueAt ch ty y n) (valueAt (.edge true) ty y n)]
      cases h : OwnedSurface.bindingEnv env (.define name (valueAt (.edge true) ty y n)) with
      | none => rfl
      | some outer =>
        simp only [Option.bind_some,ih]
        cases i : nextEnv outer cs with
        | none => rfl
        | some inner => cases result : OwnedSurface.programAt inner p <;> simp [result,surfacePrefix]

/-- For an arbitrary body, one application of the actual lowering preserves
    its entire specialized endpoint on every modeled predecessor valuation.
    Resolution may fail before a body is available on either side. -/
theorem specializes_build {s inner : Scope}
    (test : t.infer s.values = some .bool) (names : JoinArguments.extend s ps = some inner)
    (left : JoinArguments.arguments s ps y = some ys) (right : JoinArguments.arguments s ps n = some ns)
    (models : Surface.EnvModels env s.values) (lex : OwnedSurface.Env) (body : OwnedSurface.Source) :
    (OwnedSurface.programAt lex (build t ps ys ns body)).bind (fun p => Surface.specialize p env) =
    (OwnedSurface.programAt lex (JoinArguments.separate t ps ys ns body)).bind (fun p => Surface.specialize p env) := by
  cases ha : align ps ys ns with
  | none => simp [build,ha]
  | some cs =>
    have sig := checked_signature names left right ha
    obtain ⟨v,hv,ht⟩ := Surface.Expr.eval_typed test models
    cases v with
    | unit => cases ht
    | bool bit =>
      obtain ⟨yes,no⟩ := align_edges ha
      simp only [build,ha,JoinArguments.separate,OwnedSurface.program_branch]
      rw [← yes,← no,← bind_lines,← bind_lines]
      simp only [program_bindings]
      cases en : nextEnv lex cs with
      | none => rfl
      | some i =>
        simp only [bind,Option.bind_some]
        cases inside : OwnedSurface.programAt i body with
        | none => rfl
        | some tail =>
          have eq := specializes_prefix cs sig models (fun _ _ _ => rfl) test hv tail
          cases bit <;> simpa [Surface.specialize,hv] using eq


/-- Both versions check each continuation under the same scalar types even
    when its branch will never be taken at execution time. -/
private theorem infer_prefix (cs : List Column) (well : signature s cs) (test : t.infer s.values = some .bool)
    (le : ∀ x a, lookupType x s.values = some a → lookupType x ctx = some a)
    (bit : Bool) (tail : Surface.Program) (forbidden : List String) (state : Sequence.State) :
    Surface.infer forbidden (surfacePrefix cs (.merged t) tail) ctx state =
      Surface.infer forbidden (surfacePrefix cs (.edge bit) tail) ctx state := by
  induction cs generalizing ctx with
  | nil => rfl
  | cons c cs ih =>
    have sig : signature s cs := fun x hx => well x (List.mem_cons_of_mem _ hx)
    cases c with
    | owner => exact ih sig le
    | scalar n ty y no =>
      obtain ⟨_,ly,ln⟩ := well _ List.mem_cons_self
      have ht := Expr.infer_mono le test
      have hy := Expr.infer_mono le ly
      have hn := Expr.infer_mono le ln
      have merged : (valueAt (.merged t) ty y no).infer ctx = some ty := by
        cases ty <;> simp [valueAt,Expr.infer,ht,hy,hn,Sequence.Value.type]
      have edge : (valueAt (.edge bit) ty y no).infer ctx = some ty := by
        cases bit <;> simp [valueAt,hy,hn]
      by_cases fresh : Surface.Fresh forbidden ctx n
      · have le' : ∀ x a, lookupType x s.values = some a → lookupType x ((n,ty)::ctx) = some a := by
          intro x a found
          have old := le x a found
          have ne : x ≠ n := by rintro rfl; simp [fresh.2] at old
          simp [lookupType,ne,old]
        simpa [surfacePrefix,Surface.infer,fresh,merged,edge] using ih sig le'
      · simp [surfacePrefix,Surface.infer,fresh]

/-- The all-arm surface type checker reports the same result and the same
    residual resources and session on the actual two forms of each join. -/
theorem infers_build {s inner : Scope}
    (test : t.infer s.values = some .bool) (names : JoinArguments.extend s ps = some inner)
    (left : JoinArguments.arguments s ps y = some ys) (right : JoinArguments.arguments s ps n = some ns)
    (forbidden : List String) (state : Sequence.State) (lex : OwnedSurface.Env) (body : OwnedSurface.Source) :
    (OwnedSurface.programAt lex (build t ps ys ns body)).bind (fun p => Surface.infer forbidden p s.values state) =
    (OwnedSurface.programAt lex (JoinArguments.separate t ps ys ns body)).bind (fun p =>
      Surface.infer forbidden p s.values state) := by
  cases ha : align ps ys ns with
  | none => simp [build,ha]
  | some cs =>
    have sig := checked_signature names left right ha
    obtain ⟨yes,no⟩ := align_edges ha
    simp only [build,ha,JoinArguments.separate,OwnedSurface.program_branch]
    rw [← yes,← no,← bind_lines,← bind_lines]
    simp only [program_bindings]
    cases en : nextEnv lex cs with
    | none => rfl
    | some i =>
      simp only [bind,Option.bind_some]
      cases bodyAt : OwnedSurface.programAt i body with
      | none => rfl
      | some tail =>
        have both := fun bit => infer_prefix cs sig test (fun _ _ h => h) bit tail forbidden state
        simp only [Option.pure_def,Option.bind_some,Surface.infer,test,ite_true,← both true,← both false]
        cases Surface.infer forbidden (surfacePrefix cs (.merged t) tail) s.values state <;> simp

/-- The single-prefix implementation resolves exactly when both original
    ownership prefixes resolve, for any lexical environment and body. -/
theorem resolves_build (lex : OwnedSurface.Env) (body : OwnedSurface.Source) :
    (OwnedSurface.programAt lex (build t ps ys ns body)).isSome =
    (OwnedSurface.programAt lex (JoinArguments.separate t ps ys ns body)).isSome := by
  cases ha : align ps ys ns with
  | none => simp [build,ha]
  | some cs =>
    obtain ⟨yes,no⟩ := align_edges ha
    simp only [build,ha,JoinArguments.separate,OwnedSurface.program_branch]
    rw [← yes,← no,← bind_lines,← bind_lines]
    simp only [program_bindings]
    cases en : nextEnv lex cs with
    | none => rfl
    | some i =>
      simp only [bind,Option.bind_some]
      cases OwnedSurface.programAt i body <;> rfl

private theorem column_word (cs : List Column) (a b : Choice) :
    (cs.map (Column.line a)).map Line.ownershipLine =
      (cs.map (Column.line b)).map Line.ownershipLine := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [Column.line,Line.ownershipLine,ih]

def SameWords (p q : OwnedSurface.Source) : Prop := ∀ w, HasWord p w ↔ HasWord q w

private theorem prefix_congr {p q : OwnedSurface.Source} (h : SameWords p q)
    {ys ns : List Line} (eq : ys.map Line.ownershipLine = ns.map Line.ownershipLine) :
    SameWords (ys.foldr .seq p) (ns.foldr .seq q) := by
  intro w
  simp only [bindings_word,eq,h _]

theorem build_words (h : SameWords p q) :
    SameWords (JoinArguments.separate t ps ys ns p) (build t ps ys ns q) := by
  intro w
  simp only [build,JoinArguments.separate,branch_word]
  cases aligned : align ps ys ns with
  | none =>
    simp only [branch_word,prefix_congr h (Eq.refl (ys.map Line.ownershipLine)) w,
      prefix_congr h (Eq.refl (ns.map Line.ownershipLine)) w]
  | some cs =>
    obtain ⟨left,right⟩ := align_edges aligned
    change _ ↔ HasWord (bindColumns cs (.merged t) q) w
    rw [bind_lines,← left,← right]
    simp only [prefix_congr h (column_word cs (.edge true) (.merged t)) w,
      prefix_congr h (column_word cs (.edge false) (.merged t)) w,or_self]

theorem original_words (p : Source) (s : Scope) :
    Option.Rel SameWords (JoinArguments.expand s p) (compact s p) :=
  JoinArguments.expandWith_rel (a:=JoinArguments.separate) (b:=build) (fun _ _ => Iff.rfl)
    (fun l {_ _} h w => by simp only [seq_word,h _])
    (fun t {_ _ _ _} hy hn w => by simp only [branch_word,hy w,hn w])
    (fun _ _ _ _ {_ _} h => build_words h) p s

/-- Even when a branch is removed from the elaborated source, every original
    syntactic path still has a lexical ownership derivation and the same
    ordered physical release operands. -/
theorem all_authored_paths (ok : elaborate ds p = some core) :
    ∃ raw, JoinArguments.expand ⟨[],ds⟩ p = some raw ∧
      ∀ path w, OwnedSurface.word raw path = some w →
        ∃ e rs plan, OwnedSurface.runWord (OwnedSurface.inputEnv ds) w = some (e,rs) ∧
          OwnershipPlan.compile e (OwnedSurface.schema ds) = some plan ∧ plan.releases = rs := by
  obtain ⟨small,hs,check⟩ := Option.bind_eq_some_iff.mp ok
  have rel := original_words p ⟨[],ds⟩
  rw [hs] at rel
  cases he : JoinArguments.expand ⟨[],ds⟩ p with
  | none => rw [he] at rel; cases rel
  | some raw =>
    rw [he] at rel
    cases rel with
    | some words =>
      refine ⟨raw,rfl,?_⟩
      intro path w hw
      obtain ⟨route,h⟩ := (words w).mp ⟨path,hw⟩
      exact OwnedSurface.accepted_word check h

end Koto.JoinSelection
