import Proof.RoleFormula

/-! Both outcomes compile to direct jumps. A shared continuation has
one address. The execution judgment records every dynamic count test. -/
namespace Koto.Link.Buffered.RoleBranches
open RoleGuard (Point)
open RoleFormula (Test eval)
variable {n : Nat}

abbrev Tests (n : Nat) := List (Fin n × Nat)

def direct (x : Point n) : Test n → Tests n
  | .const _ => []
  | .ge i k => [(i,k)]
  | .both l r => direct x l ++ if eval x l then direct x r else []
  | .either l r => direct x l ++ if eval x l then [] else direct x r

structure Row (n : Nat) where
  role : Fin n
  threshold : Nat
  yes : Nat
  no : Nat

structure Program (n : Nat) where
  entry : Nat
  rows : List (Row n)

/-- Addresses 0 and 1 reject and accept. Each row can target only
a continuation that was already available when the row was emitted. -/
def emit (dst : List (Row n)) (yes no : Nat) : Test n → Program n
  | .const b => ⟨if b then yes else no,dst⟩
  | .ge i k => ⟨dst.length + 2, dst ++ [⟨i,k,yes,no⟩]⟩
  | .both l r =>
    let p := emit dst yes no r
    emit p.rows p.entry no l
  | .either l r =>
    let p := emit dst yes no r
    emit p.rows yes p.entry l

def lower (t : Test n) := emit [] 1 0 t

def size : Test n → Nat
  | .const _ => 0
  | .ge .. => 1
  | .both l r | .either l r => size l + size r

theorem length (dst : List (Row n)) (yes no : Nat) (t : Test n) :
    (emit dst yes no t).rows.length = dst.length + size t := by
  induction t generalizing dst yes no with
  | const | ge => simp [emit,size]
  | both l r left right | either l r left right =>
    simp only [emit,left,right,size]
    omega

/-- One indexed lookup and one threshold comparison per branch. -/
inductive Runs (x : Point n) (table : List (Row n)) : Nat → Bool → Tests n → Prop
  | reject : Runs x table 0 false []
  | accept : Runs x table 1 true []
  | branch {j : Nat} {row : Row n} {answer log} :
      table[j]? = some row →
      Runs x table (if row.threshold ≤ x row.role then row.yes else row.no) answer log →
      Runs x table (j+2) answer ((row.role,row.threshold)::log)

theorem deterministic {x : Point n} {table pc a b left right}
    (run : Runs x table pc a left) (other : Runs x table pc b right) :
    a = b ∧ left = right := by
  induction run generalizing b right with
  | reject | accept => cases other; exact ⟨rfl,rfl⟩
  | branch read _ ih =>
    cases other with
    | branch read' next =>
      cases Option.some.inj (read.symm.trans read')
      obtain ⟨rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl⟩

private theorem extend {x : Point n} {dst pc a log} (run : Runs x dst pc a log)
    (yes no : Nat) (t : Test n) : Runs x (emit dst yes no t).rows pc a log := by
  induction t generalizing dst yes no with
  | const => exact run
  | ge =>
    simp only [emit]
    induction run with
    | reject => exact .reject
    | accept => exact .accept
    | branch read _ ih =>
      exact .branch ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose).trans read) ih
  | both l r left right | either l r left right =>
    simp only [emit]
    exact left (right run _ _) _ _

private theorem execute {x : Point n} {dst yes no a b u v}
    (onYes : Runs x dst yes a u) (onNo : Runs x dst no b v) (t : Test n) :
    let p := emit dst yes no t
    Runs x p.rows p.entry (if eval x t then a else b)
      (direct x t ++ if eval x t then u else v) := by
  induction t generalizing dst yes no a b u v with
  | const value =>
    cases value
    · exact onNo
    · exact onYes
  | ge i k =>
    have y := extend onYes yes no (.ge i k)
    have z := extend onNo yes no (.ge i k)
    simp only [emit,eval,direct,decide_eq_true_eq,List.singleton_append] at *
    apply Runs.branch (row := ⟨i,k,yes,no⟩) (by simp)
    by_cases h : k ≤ x i
    · simpa [h] using y
    · simpa [h] using z
  | both l r left right =>
    have proof := left (right onYes onNo) (extend onNo yes no r)
    cases a1 : eval x l <;> cases b1 : eval x r <;>
      simpa [emit,eval,direct,a1,b1,List.append_assoc] using proof
  | either l r left right =>
    have proof := left (extend onYes yes no r) (right onYes onNo)
    cases a1 : eval x l <;> cases b1 : eval x r <;>
      simpa [emit,eval,direct,a1,b1,List.append_assoc] using proof

theorem zero_overhead (x : Point n) (t : Test n) :
    (lower t).rows.length = size t ∧
    Runs x (lower t).rows (lower t).entry (eval x t) (direct x t) := by
  refine ⟨by simp [lower,length],?_⟩
  have run := execute (x := x) (dst := []) .accept .reject t
  cases result : eval x t <;> simpa [lower,result] using run

/-- A successful path needs evidence only for its yes edges. A missing
or late report may take a no edge even if the threshold already holds.
All positive observations must still hold at the installation cut. -/
inductive Pass (x : Point n) (table : List (Row n)) : Nat → Prop
  | accept : Pass x table 1
  | yes {j : Nat} {row : Row n} : table[j]? = some row →
      row.threshold ≤ x row.role → Pass x table row.yes → Pass x table (j+2)
  | no {j : Nat} {row : Row n} : table[j]? = some row →
      Pass x table row.no → Pass x table (j+2)

private theorem positive {x : Point n} {table pc b log}
    (run : Runs x table pc b log) (done : b = true) : Pass x table pc := by
  induction run with
  | reject => contradiction
  | accept => exact .accept
  | branch read _ ih =>
    have next := ih done
    split at next
    · exact .yes read (by assumption) next
    · exact .no read next

private theorem extendsRows (dst : List (Row n)) (yes no : Nat) (t : Test n) :
    dst.IsPrefix (emit dst yes no t).rows := by
  induction t generalizing dst yes no with
  | const => exact ⟨[],List.append_nil _⟩
  | ge => exact ⟨[_],rfl⟩
  | both a b l r | either a b l r =>
    simp only [emit]
    exact (r _ _ _).trans (l _ _ _)

/-- Interpret both continuations in the final table. Neither the rest of
the program nor the report history has to be duplicated at a choice. -/
private theorem exits {x : Point n} {table} (dst : List (Row n)) (yes no : Nat) (t : Test n)
    (part : (emit dst yes no t).rows.IsPrefix table)
    (run : Pass x table (emit dst yes no t).entry) :
    Pass x table no ∨ (eval x t = true ∧ Pass x table yes) := by
  induction t generalizing dst yes no with
  | const b =>
    cases b
    · exact .inl run
    · exact .inr ⟨rfl,run⟩
  | ge i k =>
    have read : table[dst.length]? = some ⟨i,k,yes,no⟩ := by
      obtain ⟨tail,rfl⟩ := part
      simp [emit]
    simp only [emit] at run
    cases run with
    | yes get hit next =>
      cases Option.some.inj (read.symm.trans get)
      exact .inr ⟨decide_eq_true hit,next⟩
    | no get next =>
      cases Option.some.inj (read.symm.trans get)
      exact .inl next
  | both a b l r =>
    simp only [emit] at part run
    rcases l _ _ _ part run with done | ⟨ha,next⟩
    · exact .inl done
    · rcases r dst yes no ((extendsRows _ _ _ a).trans part) next with done | ⟨hb,last⟩
      · exact .inl done
      · exact .inr ⟨by simp [eval,ha,hb],last⟩
  | either a b l r =>
    simp only [emit] at part run
    rcases l _ _ _ part run with next | ⟨ha,last⟩
    · rcases r dst yes no ((extendsRows _ _ _ a).trans part) next with done | ⟨hb,last⟩
      · exact .inl done
      · exact .inr ⟨by simp [eval,hb],last⟩
    · exact .inr ⟨by simp [eval,ha],last⟩

/-- Some path justified by positive reports passes exactly when a full
reading passes. Withholding a report can delay success, never force it. -/
theorem pass_iff (x : Point n) (t : Test n) :
    Pass x (lower t).rows (lower t).entry ↔ eval x t = true := by
  constructor
  · intro path
    rcases exits [] 1 0 t (⟨[],List.append_nil _⟩) path with impossible | ⟨yes,_⟩
    · cases impossible
    · exact yes
  · exact positive (zero_overhead x t).2

end Koto.Link.Buffered.RoleBranches
