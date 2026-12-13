import Generated

/-! The four rooms in shared.json. The driver builds Generated from
    the same rollout bytes that the gallery host consumes. -/
namespace Koto.DiscoveryCertificate.Shared
open Koto.Discovery Broadcast
set_option maxHeartbeats 1000000

def rooms : List Discovery.Event := proposed.drop 5
def both : List Discovery.Event := proposed.take 2
def threeFlags : List Discovery.Event := (proposed.drop 2).take 3

theorem plan : Layout noticeRoutes rooms both threeFlags := by
  have h := replyLayout (own := rooms)
  rw [show universal noticeRoutes rooms = both by decide +kernel,
      show selective noticeRoutes rooms = threeFlags by decide +kernel] at h
  exact h

theorem rigid : Rigid noticeRoutes rooms threeFlags :=
  three plan (by decide +kernel) (by decide +kernel)

abbrev Index := {e // e ∈ threeFlags}
abbrev Letter := Label noticeRoutes rooms both threeFlags
abbrev Bits := Bool × Bool × Bool
abbrev Message := Nat × Bits

def lily : Index := ⟨⟨member2,1,.leave⟩,by decide +kernel⟩
def rose : Index := ⟨⟨member1,1,.leave⟩,by decide +kernel⟩
def aster : Index := ⟨⟨member0,1,.leave⟩,by decide +kernel⟩

def bits (x : Marks threeFlags) : Bits := (x lily, x rose, x aster)

def marks (v : Bits) : Marks threeFlags :=
  fun i => if i = lily then v.1 else if i = rose then v.2.1 else v.2.2

theorem readBits : ∀ a b c : Bool, bits (marks (a,b,c)) = (a,b,c) := by decide +kernel

theorem readMarks (x : Marks threeFlags) : marks (bits x) = x := by
  funext i
  have h : i = lily ∨ i = rose ∨ i = aster := by
    have table : threeFlags = [lily.val,rose.val,aster.val] := by decide +kernel
    have e := (congrArg (fun xs => i.val ∈ xs) table).mp i.property
    simpa only [List.mem_cons,List.not_mem_nil,or_false,Subtype.ext_iff] using e
  rcases h with h|h|h <;> subst i <;>
    simp [marks,bits,show rose ≠ lily by decide +kernel,
      show aster ≠ lily by decide +kernel,show aster ≠ rose by decide +kernel]

def number (r : Nat) (x : Bits) :=
  if r = 0 then x.1.toNat + 2*x.2.1.toNat + 4*x.2.2.toNat
  else 8 + (r-1)*4 + (if x.2.2 then 3 else if x.2.1 then 2 else x.1.toNat)

def unpack (i : Fin 16) : Message :=
  let n := i.val
  if n < 8 then (0,n.testBit 0,n.testBit 1,n.testBit 2)
  else (1 + (n-8)/4,decide (n%4 = 1),decide (n%4 = 2),decide (n%4 = 3))

theorem small : ∀ r : Fin 3, ∀ a b c : Bool,
    (r.val = 0 ∨ covers noticeRoutes rooms (marks (a,b,c)) = false) →
    number r.val (a,b,c) < 16 ∧
    ∀ i : Fin 16, i.val = number r.val (a,b,c) → unpack i = (r.val,a,b,c) := by
  decide +kernel

theorem valid : ∀ i : Fin 16, (unpack i).1 ≤ both.length ∧
    ((unpack i).1 = 0 ∨ covers noticeRoutes rooms (marks (unpack i).2) = false) ∧
    number (unpack i).1 (unpack i).2 = i.val := by
  decide +kernel

theorem fit (l : Letter) :
    number l.val.1 (bits l.val.2) < 16 ∧
      ∀ i : Fin 16, i.val = number l.val.1 (bits l.val.2) → unpack i = (l.val.1,bits l.val.2) := by
  have lt : l.val.1 < 3 := Nat.lt_succ_of_le (show l.val.1 ≤ 2 from
    Nat.le_trans l.property.1 (by decide +kernel))
  have h := small ⟨l.val.1,lt⟩ (l.val.2 lily) (l.val.2 rose) (l.val.2 aster)
  exact h (by change l.val.1 = 0 ∨ covers noticeRoutes rooms (marks (bits l.val.2)) = false
              rw [readMarks]
              exact l.property.2)

def pack (l : Letter) : Fin 16 := ⟨_,(fit l).1⟩

def read (i : Fin 16) : Letter :=
  ⟨((unpack i).1,marks (unpack i).2),(valid i).1,(valid i).2.1⟩

theorem read_pack (l : Letter) : read (pack l) = l := by
  apply Subtype.ext
  change ((unpack (pack l)).1,marks (unpack (pack l)).2) = l.val
  rw [(fit l).2 _ rfl]
  simp [readMarks]

theorem pack_read (i : Fin 16) : pack (read i) = i := by
  apply Fin.ext
  change number (unpack i).1 (bits (marks (unpack i).2)) = i.val
  rw [readBits]
  exact (valid i).2.2

abbrev Correct {α : Type} (send : List Discovery.Event → α) :=
  Central plans proposed (applied ++ commits) rooms send

def reply (a : List Discovery.Event) : Fin 16 :=
  pack (code both (by decide +kernel) rigid a)

theorem fourBits : Correct reply := by
  have lift {rs} (eq : rs = Notice.routes plans proposed (applied ++ commits))
      (h : Layout rs rooms both threeFlags) (r : Rigid rs rooms threeFlags) :
      Correct (code both (by decide +kernel) r) := by
    subst rs
    exact Broadcast.upper typedPlans h (by decide +kernel) r
  obtain ⟨test,works⟩ := lift routesExact plan rigid
  refine ⟨fun i => test (read i),?_⟩
  intro a v ha hv part run z hz
  simp only [reply,read_pack]
  exact works a v ha hv part run z hz

theorem optimal {α : Type} {send : List Discovery.Event → α} (works : Correct send) :
    ∃ labels : Fin 16 → α, Function.Injective labels := by
  have h : Function.Injective (fun l : Letter => send (sample both l.val.1 l.val.2)) := by
    have layout := plan
    have r := rigid
    unfold Letter
    rw [routesExact] at layout r ⊢
    exact Broadcast.lower localChanges typedPlans mixedPart layout r works
  exact ⟨_,h.comp (show Function.Injective read from Function.LeftInverse.injective pack_read)⟩

/-- The host indexes the three selective notices first, then the two
    common ones. The driver compares its complete table against this one. -/
def replies : List Nat :=
  (List.range 32).map fun i =>
    let heard := (threeFlags ++ both).zipIdx.filterMap fun (e,j) =>
      if i.testBit j then some e else none
    (reply heard).val

/-- Court observes Iris, Lily and Rose after the plan change.
    Bay can add Fern to the observation. Replay the host's five
    decisions and the exact requests in proposal order. -/
def rechecks : List (List Nat) :=
  let iris := proposed.take 1
  let court := iris ++ (proposed.drop 2).take 2
  let joined := proposed.take 4
  let m := Replies.send replyGroups replyLabels iris
  let check := fun row visible (cut : List Discovery.Event) =>
    let q := oldReply m row visible
    let code := match q.classify cut with
      | .impossible => 0
      | .ready => 1
      | .stale => 2
      | .ask => 3
    let request := ((proposed.take 5).zipIdx.map fun (e,i) =>
      if e ∈ q.missing ∧ e ∉ cut then 2^i else 0).sum
    [code,request]
  [check court iris [], check joined iris [], check court iris iris,
   check joined [] [], check court court []]

#print axioms fourBits
#print axioms optimal
end Koto.DiscoveryCertificate.Shared
