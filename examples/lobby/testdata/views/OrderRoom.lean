import Repeated

/-! Each abstract history has a buffered execution. At every cut the
owner may finish, switch again or advance to the next boundary. -/
namespace Koto.Regions.SixTables.Repeat
open Link Link.Buffered Producers Participation Participation.Order
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem shared (m : Mode) : Shared (order m) := by
  cases m <;> first | exact .inl rfl | exact .inr rfl

inductive Next : Cut → Cut → Slot Nat → Prop where
  | five : Next .start .afterFive (5,.optional)
  | one : Next .afterFive .afterOne (required 1)

abbrev Lobby (x : Roster) := Room (3*(tables (Guests.of x)).length+1)
def room (m : Mode) (x : Roster) : Lobby x :=
  Ballot.game (config (order m) (Guests.of x)) (compact (Guests.of x) x)

def Aligned (m : Mode) (x : Roster) (k : Cut) (w : List Turn) (u : Lobby x) :=
  Buffered.Run one (room m x) w u ∧ (localWord 0 w).length = offset k (Guests.of x)

variable {V : Type} (net : Network V) (p : Policy net)

/-- This machine reads actual port commits. A switch can change the
observer state and the unread route, keeping all physical queues. -/
inductive Installed (x : Roster) :
    (i : V) → Cut → Q (net.mode i) → List Turn → Lobby x → Prop where
  | begin (i) : Installed x i .start (start (net.mode i)) [] (room (net.mode i) x)
  | read {i k l s q w u z v} : Installed x i k q w u → Next k l s →
      Buffered.Run one u z v → (localWord 0 (w ++ z)).length = offset l (Guests.of x) →
      Installed x i l ((machine (net.mode i)).run q ((localWord 0 z).filterMap (see (Guests.of x))))
        (w ++ z) v
  | change {i j k q w u} : Installed x i k q w u → net.edge i j = true →
      Installed x j k (p i j k q) w
        (switchRoom (order (net.mode j)) (Guests.of x) (localWord 0 w).length u)

variable {x : Roster} {i : V} {k l : Cut} {s : Slot Nat} {w : List Turn} {u : Lobby x}

theorem aligned {q} (h : Installed net p x i k q w u) : Aligned (net.mode i) x k w u := by
  induction h with
  | begin => exact ⟨.nil,rfl⟩
  | read _ _ run size ih => exact ⟨ih.1.append run,size⟩
  | change _ _ ih => exact ⟨install _ _ (shared _) (shared _) _ _ _ ih.1 ih.2,ih.2⟩

private theorem read_word {m z v} (h : Aligned m x k w u) (step : Next k l s)
    (run : Buffered.Run one u z v) (size : (localWord 0 (w ++ z)).length = offset l (Guests.of x)) :
    (localWord 0 z).filterMap (see (Guests.of x)) = events [s] (Guests.of x) x := by
  have first := (reachable _ (shared m) k _ x).2 h.1 h.2
  have last := (reachable _ (shared m) l _ x).2 (h.1.append run) size
  have split : past l = past k ++ [s] := by cases step <;> rfl
  have eq := congrArg (List.filterMap (see (Guests.of x))) last
  rw [first_reads,split] at eq
  have head := congrArg (List.filterMap (see (Guests.of x))) first
  rw [first_reads] at head
  simp only [localWord,List.filterMap_append] at eq head
  rw [head] at eq
  apply List.append_cancel_left (as := events (past k) (Guests.of x) x)
  simpa [events,localWord] using eq

theorem forget {q} (h : Installed net p x i k q w u) : At net p x i k q := by
  induction h with
  | begin => exact .begin _
  | change _ edge ih => exact .change ih edge
  | read before step run size ih =>
    rw [read_word (aligned net p before) step run size]
    cases step
    · exact .five ih
    · exact .one ih

/-- From any concrete prefix the next abstract step is possible.
If a slot is absent the required extra local word is empty. -/
theorem advance_room {q} (h : Installed net p x i k q w u) (step : Next k l s) :
    ∃ z v, Installed net p x i l (advance (net.mode i) q s x) (w ++ z) v := by
  let g := Guests.of x
  let o := order (net.mode i)
  let y := compact g x
  let target := Ballot.finalRoom (config o g) y
  have old := aligned net p h
  have done : Stopped one target := stopped_of_returns (fun _ => rfl)
  obtain ⟨_,ref,ports⟩ := runs o g y
  obtain ⟨tail,run,_,agree⟩ := complete_prefix old.1 ref done
  have left : offset l g ≤ (localWord 0 (w ++ tail)).length := by
    obtain ⟨pre,v,path,eq⟩ := (reachable _ (shared (net.mode i)) l g x).1
    have early := ((prefix_iff ref done pre).mp ⟨v,path⟩).2.2 ⟨0,by omega⟩
    rw [← eq,agree ⟨0,by omega⟩]
    exact early.length_le
  have inc : offset k g ≤ offset l g := by cases step <;> cases g <;> decide
  let n := offset l g - offset k g
  have enough : n ≤ (localWord 0 tail).length := by
    have pre := old.2
    change _ = offset k g at pre
    simp only [localWord,List.filterMap_append,List.length_append] at left pre
    unfold n localWord
    omega
  have suffix : Support.Realizes one u target (fun j => localWord j tail) :=
    ⟨tail,run,fun _ => rfl⟩
  have take := List.take_prefix n (localWord 0 tail)
  obtain ⟨z,v,run',read⟩ := (Support.observed_iff suffix done ⟨0,by omega⟩ some
    ((localWord 0 tail).take n)).mpr (by simpa)
  have count : (localWord 0 z).length = n := by
    have eq : localWord 0 z = (localWord 0 tail).take n := by simpa using read
    rw [eq,List.length_take,Nat.min_eq_left enough]
  have size : (localWord 0 (w ++ z)).length = offset l g := by
    rw [show localWord 0 (w ++ z) = localWord 0 w ++ localWord 0 z from List.filterMap_append,
      List.length_append,old.2,count]
    exact Nat.add_sub_of_le inc
  have after := Installed.read h step run' size
  rw [read_word old step run' size] at after
  exact ⟨z,v,after⟩

theorem histories {q} : At net p x i k q ↔ ∃ w u, Installed net p x i k q w u := by
  constructor
  · intro path
    induction path with
    | begin => exact ⟨_,_,.begin _⟩
    | change _ e ih =>
      obtain ⟨_,_,h⟩ := ih
      exact ⟨_,_,.change h e⟩
    | five _ ih =>
      obtain ⟨_,_,h⟩ := ih
      obtain ⟨_,_,after⟩ := advance_room net p h .five
      exact ⟨_,_,after⟩
    | one _ ih =>
      obtain ⟨_,_,h⟩ := ih
      obtain ⟨_,_,after⟩ := advance_room net p h .one
      exact ⟨_,_,after⟩
  · rintro ⟨_,_,h⟩
    exact forget net p h

theorem finish_installed (ok : Safe net p) {q z v}
    (h : Installed net p x i k q w u) (follow : Buffered.Run one u z v) :
    let g := Guests.of x
    let target := Ballot.finalRoom (config (order (net.mode i)) g) (compact g x)
    let verdict := (machine (net.mode i)).run q ((localWord 0 z).filterMap (see g))
    (∃ rest, Buffered.Run one v rest target) ∧
      (∀ b, verdict = .inr b → b = win x) ∧
      (Stopped one v → verdict = .inr (win x) ∧ v = target) :=
  finish_room _ (shared _) k x _ (common _ _) (aligned net p h).1
    (aligned net p h).2 follow _ q (ok (forget net p h))

#koto_audit aligned
#koto_audit advance_room
#koto_audit histories
#koto_audit finish_installed

/-- The lower bound also holds if transfers are checked only by
the final verdict in actual stopped rooms. -/
def Correct :=
  ∀ {x i k q w u z v}, Installed net p x i k q w u → Buffered.Run one u z v → Stopped one v →
    (machine (net.mode i)).run q ((localWord 0 z).filterMap (see (Guests.of x))) = .inr (win x)

theorem exact_room : Safe net p ↔ Correct net p := by
  constructor
  · intro ok _ _ _ _ _ _ _ _ h follow done
    exact ((finish_installed net p ok h follow).2.2 done).1
  · intro ok x i k q atCut
    obtain ⟨w,u,h⟩ := (histories net p).mp atCut
    obtain ⟨path,size⟩ := aligned net p h
    let g := Guests.of x
    let o := order (net.mode i)
    let y := compact g x
    obtain ⟨_,ref,ports⟩ := runs o g y
    have done : Stopped one (Ballot.finalRoom (config o g) y) :=
      stopped_of_returns (fun _ => rfl)
    obtain ⟨_,run,_,agree⟩ := complete_prefix path ref done
    have actual := ok h run done
    rw [remaining_word _ (shared (net.mode i)) k x _ (common _ _) path size
      ((agree ⟨0,by omega⟩).trans (ports 0))] at actual
    exact actual

theorem installed_placement (budget : SignalCut.Edges V) :
    (∃ p, Respects net budget p ∧ Preserves net p ∧ Correct net p) ↔
      SignalCut.Fits (graph net) budget := by
  simp only [← exact_room]
  exact placement net budget

#koto_audit exact_room
#koto_audit installed_placement

/-- Two actual installed histories may require the same transfer
cell. On a hidden cut those histories must use the same entry. -/
def Permitted (cells : Access net) :=
  ∀ i j, net.edge i j = true → ∀ q, cells i j q = false →
    ∀ {x y k l w u z v}, Installed net p x i k q w u → Installed net p y i l q z v →
      p i j k q = p i j l q

theorem permissions (cells : Access net) : Permitted net p cells ↔ Allows net cells p := by
  constructor
  · intro h i j e q off _ _ _ _ a b
    obtain ⟨_,_,first⟩ := (histories net p).mp a
    obtain ⟨_,_,second⟩ := (histories net p).mp b
    exact h i j e q off first second
  · intro h i j e q off _ _ _ _ _ _ _ _ a b
    exact h i j e q off (forget net p a) (forget net p b)

theorem installed_cells (cells : Access net) :
    (∃ p, Permitted net p cells ∧ Preserves net p ∧ Correct net p) ↔
      SignalCut.Fits (graph net) (project net cells) := by
  simp only [permissions,← exact_room]
  exact selective net cells

#koto_audit installed_cells

end Koto.Regions.SixTables.Repeat
