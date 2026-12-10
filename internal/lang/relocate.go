// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"slices"
	"strings"
)

type routeStep struct {
	action   Action
	received bool
}

func offered(i Instruction) Instruction {
	head := operation(i)
	if head.Kind == "receive" {
		head.Kind = "action"
	}
	return head
}

// Each class records the observable head and the class reached for either
// reply. Sharing the interner makes class numbers comparable across images.
func behaviorClasses(code []Instruction, classes map[Instruction]int) []int {
	ids := make([]int, len(code))
	var visit func(int) int
	visit = func(pc int) int {
		if ids[pc] != 0 {
			return ids[pc]
		}
		i := code[pc]
		key := offered(i)
		if i.Kind != "return" {
			key.Next = visit(i.Next)
			key.No = key.Next
			if i.Kind == "receive" {
				key.No = visit(i.No)
			}
		}
		id := classes[key]
		if id == 0 {
			id = len(classes) + 1
			classes[key] = id
		}
		ids[pc] = id
		return id
	}
	visit(0)
	return ids
}

func afterReply(tree *Tree, i Instruction, bit bool) (*Tree, int) {
	if i.Kind == "receive" && !bit {
		return tree.No, i.No
	}
	return tree.Next, i.Next
}

// A source selects the same addresses as a host-driven target. An image
// supplies its own addresses. Keep the original input kind for proof replay.
type relocationLayout struct {
	Endpoint
	code []Instruction
}

func relocationLayouts(before, after Endpoint) ([2]relocationLayout, error) {
	var pair [2]relocationLayout
	for i, input := range [2]Endpoint{before, after} {
		tree, out, err := input.Elaborate()
		if err != nil {
			return pair, err
		}
		input.tree, input.out = tree, out
		pair[i] = relocationLayout{input, input.PortableGraph(tree)}
	}
	old, next := pair[0], pair[1]
	if !slices.Equal(old.Resources, next.Resources) || old.HasSession != next.HasSession || !slices.Equal(old.Session, next.Session) {
		return pair, fmt.Errorf("replacement changes the declared resource bindings or initial session")
	}
	if !old.out.equal(next.out) {
		return pair, fmt.Errorf("replacement changes the result type or residual resource/session obligations")
	}
	return pair, nil
}

// Relocation finds a shared committed path to equal observable behavior.
// Both layouts retain their own addresses, including duplicated suffixes.
func (before Endpoint) Relocation(after Endpoint, from int) (int, string, error) {
	pair, err := relocationLayouts(before, after)
	if err != nil {
		return 0, "", err
	}
	e, next := pair[0], pair[1]
	if from < 0 || from >= len(e.code) {
		return 0, "", fmt.Errorf("old address %d is outside the image", from)
	}
	classes := make(map[Instruction]int)
	oldClasses := behaviorClasses(e.code, classes)
	newClasses := behaviorClasses(next.code, classes)
	visited := make(map[[2]int]bool)
	var rest, newRest *Tree
	var to int
	var path []routeStep
	var visit func(*Tree, *Tree, int, int, []routeStep) bool
	visit = func(old, revised *Tree, pc, dst int, prefix []routeStep) bool {
		pair := [2]int{pc, dst}
		if visited[pair] {
			return false
		}
		visited[pair] = true
		if pc == from {
			if oldClasses[pc] != newClasses[dst] {
				return false
			}
			rest, newRest, to, path = old, revised, dst, prefix
			return true
		}
		before, after := e.code[pc], next.code[dst]
		if before.Kind == "return" || offered(before) != offered(after) {
			return false
		}
		branch := before.Kind == "receive" || after.Kind == "receive"
		for _, bit := range []bool{true, false} {
			if bit && !branch {
				continue
			}
			left, i := afterReply(old, before, bit)
			right, j := afterReply(revised, after, bit)
			if visit(left, right, i, j, append(prefix, routeStep{old.Action, bit})) {
				return true
			}
		}
		return false
	}
	if !visit(e.tree, next.tree, 0, 0, nil) {
		return 0, "", fmt.Errorf("no common committed path to a matching continuation at old address %d", from)
	}
	var b strings.Builder
	writeReplacementHeader(&b, e, next)
	fmt.Fprintf(&b, "def continuation : Program := %s\ndef revisedContinuation : Program := %s\n", e.LeanTree(rest), next.LeanTree(newRest))
	fmt.Fprintf(&b, "def oldPC := %d\ndef newPC := %d\n", from, to)
	b.WriteString("def committed : List BranchExecution.Event := [")
	for i, step := range path {
		if i != 0 {
			b.WriteString(", ")
		}
		fmt.Fprintf(&b, ".poll %s ⟨⟨0, .ok⟩, %t⟩", e.LeanAction(step.action), step.received)
	}
	b.WriteString("]\n")
	writeInterfaceLaws(&b, e, next)
	b.WriteString(relocationLaws)
	writeReplacementWitnesses(&b, e, next)
	inputs := "the old and new .kir files"
	if e.Image == nil || next.Image == nil {
		inputs = "the old and new endpoint files"
	}
	fmt.Fprintf(&b, `
def main (args : List String) : IO UInt32 := do
  let [oldFile,newFile] := args | throw <| IO.userError "supply %s"
`, inputs)
	if e.Image == nil {
		fmt.Fprintf(&b, "  %s\n", e.fileCheck("Koto.", "Old"))
	} else {
		fmt.Fprintf(&b, "  let result ← %s\n  if result != 0 then return result\n", e.fileCheck("Koto.", "Old"))
	}
	fmt.Fprintf(&b, "  %s\n", next.fileCheck("Koto.", "New"))
	if next.Image == nil {
		b.WriteString("  return 0\n")
	}
	return to, b.String(), nil
}

func (l relocationLayout) fileCheck(namespace, side string) string {
	name := strings.ToLower(side)
	if l.Image == nil {
		return fmt.Sprintf("%sEndpointImage.checkSource %sWitness %sFile", namespace, name, name)
	}
	return fmt.Sprintf("%sEndpointImage.replay %sWitness %s%s.target [%sFile]", namespace, name, namespace, side, name)
}

func writeReplacementHeader(b *strings.Builder, old, next relocationLayout) {
	b.WriteString("import Proof.Audit\n" + branchOpens)
	writeBranchCertificate(b, "Koto.Old", old.Program, old.tree, old.out, old.code, "")
	writeBranchCertificate(b, "Koto.New", next.Program, next.tree, next.out, next.code, "")
	b.WriteString("open Koto Koto.EndpointReplacement\nset_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n")
}

func writeReplacementWitnesses(b *strings.Builder, old, next relocationLayout) {
	b.WriteString("def oldWitness : ByteArray := ")
	WriteSourceBytes(b, old.Source)
	b.WriteString("\ndef newWitness : ByteArray := ")
	WriteSourceBytes(b, next.Source)
}

// Follow both installed graphs from entry. A shared old address must always
// lead to the same new one. Different old addresses may share a destination.
func layoutMap(old, next []Instruction) []int {
	addresses := slices.Repeat([]int{-1}, len(old))
	work := [][2]int{{0, 0}}
	for len(work) > 0 {
		pair := work[len(work)-1]
		work = work[:len(work)-1]
		i, j := pair[0], pair[1]
		if dst := addresses[i]; dst >= 0 {
			if dst != j {
				return nil
			}
			continue
		}
		a, b := old[i], next[j]
		if operation(a) != operation(b) {
			return nil
		}
		addresses[i] = j
		if a.Kind != "return" {
			work = append(work, [2]int{a.Next, b.Next})
		}
		if a.Kind == "receive" {
			work = append(work, [2]int{a.No, b.No})
		}
	}
	return addresses
}

// RelocationTable certifies the domain and every destination in a pair of layouts.
// Its main checks both original inputs and renders the table computed by Lean.
func (before Endpoint) RelocationTable(after Endpoint) (string, error) {
	pair, err := relocationLayouts(before, after)
	if err != nil {
		return "", err
	}
	e, next := pair[0], pair[1]
	var b strings.Builder
	writeReplacementHeader(&b, e, next)
	writeInterfaceLaws(&b, e, next)
	b.WriteString(tableLaws)
	table := "searchedResume"
	var addresses []int
	if e.tree.NeedsIndexedProof() || next.tree.NeedsIndexedProof() {
		addresses = layoutMap(e.code, next.code)
	}
	if addresses != nil {
		b.WriteString("def destination (i : Nat) : Nat := ")
		writeLookup(&b, 0, len(addresses), func(i int) { fmt.Fprint(&b, addresses[i]) })
		b.WriteString(`
def mappedResume := (List.range Old.target.length).map (fun i => some (destination i))
theorem mapped_exact : mappedResume = resume := LayoutMap.table_eq
  (matchCode_sound Old.represented) (matchCode_sound New.represented) (by decide +kernel) old_covers
#koto_audit mapped_exact
`)
		table = "mappedResume"
	} else {
		b.WriteString(`def searchedResume := RelocationSearch.table
  (matchCode_sound Old.represented) (matchCode_sound New.represented)
theorem searched_exact : searchedResume = resume := RelocationSearch.table_eq _ _
#koto_audit searched_exact
`)
	}
	writeReplacementWitnesses(&b, e, next)
	inputs := "old.kir, new.kir"
	if e.Image == nil || next.Image == nil {
		inputs = "the old endpoint, the new endpoint"
	}
	fmt.Fprintf(&b, `
def main (args : List String) : IO UInt32 := do
  let [oldFile,newFile,output] := args | throw <| IO.userError "supply %s and an output table"
  let _ ← %s
  let _ ← %s
  IO.FS.writeFile output ((Lean.toJson %s).compress ++ "\n")
  return 0
`, inputs, e.fileCheck("", "Old"), next.fileCheck("", "New"), table)
	return b.String(), nil
}

const tableLaws = `def resume := BehavioralRelocation.table Old.target New.target Old.program New.program
theorem no_destination {pc} (bound : pc < Old.target.length) :
    resume[pc]? = some none ↔ ∀ dst, ¬ BehavioralRelocation.Eligible Old.target New.target Old.program New.program pc dst :=
  BehavioralRelocation.missing_iff bound
theorem represented_cut {pc dst} (row : resume[pc]? = some (some dst)) :
    ∃ u v, Represents Old.target pc u ∧ Represents New.target dst v ∧ EndpointBehavior.normal u = EndpointBehavior.normal v :=
  BehavioralRelocation.represented_cut (matchCode_sound Old.represented) (matchCode_sound New.represented) row
theorem common_arrival {pc dst} (row : resume[pc]? = some (some dst)) :
    ∃ past after, MachineRun Old.target ⟨0,Old.initial⟩ past ⟨pc,after⟩ ∧
      MachineRun New.target ⟨0,New.initial⟩ past ⟨dst,after⟩ := by
  rw [← same_interface.2.1]
  exact BehavioralRelocation.common_arrival (matchCode_sound Old.represented) (matchCode_sound New.represented)
    (check_iff.mp Old.accepted).2 row
theorem original_source {pc dst past s future last} (row : resume[pc]? = some (some dst))
    (pre : MachineRun Old.target ⟨0,Old.initial⟩ past ⟨pc,s⟩)
    (post : MachineRun New.target ⟨dst,s⟩ future last) :
    ∃ q env u v, Surface.Run ⟨Old.source,[],Old.initial⟩ (past ++ future) ⟨q,env,last.state⟩ ∧
      Surface.Specializes q env u ∧ Represents New.target last.position v ∧ EndpointBehavior.normal u = EndpointBehavior.normal v :=
  BehavioralRelocation.original_source Old.specialized (matchCode_sound Old.represented) (matchCode_sound New.represented) row pre post
#koto_audit Old.source_accepted
#koto_audit Old.specialized
#koto_audit Old.represented
#koto_audit New.source_accepted
#koto_audit New.specialized
#koto_audit New.represented
#koto_audit same_interface
#koto_audit old_covers
#koto_audit new_covers
#koto_audit represented_cut
#koto_audit common_arrival
#koto_audit no_destination
#koto_audit original_source
`

func writeInterfaceLaws(b *strings.Builder, old, next relocationLayout) {
	b.WriteString(`theorem same_interface :
    Old.reserved = New.reserved ∧ Old.initial = New.initial ∧ Old.expected = New.expected := by decide
`)
	for _, side := range []struct {
		name string
		tree *Tree
	}{{"Old", old.tree}, {"New", next.tree}} {
		proof := "by decide"
		if side.tree.NeedsIndexedProof() {
			proof = side.name + ".covered"
		}
		fmt.Fprintf(b, "theorem %s_covers : EndpointImage.covers %s.target %s.program = true := %s\n",
			strings.ToLower(side.name), side.name, side.name, proof)
	}
}

const relocationLaws = `theorem at_old : Represents Old.target oldPC continuation := matchCode_sound (by decide)
theorem at_new : Represents New.target newPC revisedContinuation := matchCode_sound (by decide)
theorem same_behavior : EndpointBehavior.normal continuation = EndpointBehavior.normal revisedContinuation := by decide

def replies := committed.flatMap BranchExecution.Event.replies
def start (p : Program) (s : State) : BranchExecution.State := ⟨⟨p,s⟩,{}⟩
def noLoans : Lifetime.Loans := fun _ => []
def arrival := (BranchExecution.execute noLoans (start Old.program Old.initial) committed).get (by decide)
theorem common_arrival :
    arrival.source.program = continuation ∧
    BranchExecution.Run noLoans (start Old.program Old.initial) committed arrival ∧
    BranchExecution.Run noLoans (start New.program New.initial) committed
      ⟨⟨revisedContinuation,arrival.source.state⟩,arrival.lifetime⟩ ∧
    MachineRun Old.target ⟨0,Old.initial⟩ replies ⟨oldPC,arrival.source.state⟩ ∧
    MachineRun New.target ⟨0,New.initial⟩ replies ⟨newPC,arrival.source.state⟩ :=
  ⟨by decide, BranchExecution.execute_iff.mp (by decide), BranchExecution.execute_iff.mp (by decide),
   machineExecute_iff.mp (by decide), machineExecute_iff.mp (by decide)⟩

theorem live_typed {past s} (run : MachineRun Old.target ⟨0,Old.initial⟩ past ⟨oldPC,s⟩) :
    s.WF ∧ Typed revisedContinuation s New.expected := by
  obtain ⟨wf, rest, located, typed⟩ := checked_machine_preserves Old.accepted Old.represented run
  have same : rest = continuation := unique_residual located at_old
  exact ⟨wf, EndpointBehavior.typed_of_equal same_behavior (same ▸ (same_interface.2.2 ▸ typed))⟩
theorem original_source {past s future last}
    (pre : MachineRun Old.target ⟨0,Old.initial⟩ past ⟨oldPC,s⟩)
    (post : MachineRun New.target ⟨newPC,s⟩ future last) :
    ∃ q env u v, Surface.Run ⟨Old.source,[],Old.initial⟩ (past ++ future) ⟨q,env,last.state⟩ ∧
      Surface.Specializes q env u ∧ Represents New.target last.position v ∧ EndpointBehavior.normal u = EndpointBehavior.normal v :=
  EndpointBehavior.original_source Old.specialized (matchCode_sound Old.represented) at_old at_new same_behavior pre post
theorem unchanged_offer :
    ((EndpointTarget.table Old.target)[oldPC]?).map EndpointTarget.Row.offer =
    ((EndpointTarget.table New.target)[newPC]?).map EndpointTarget.Row.offer :=
  EndpointBehavior.same_offer at_old at_new same_behavior
theorem future_returns {s rs v after} :
    Returns Old.target oldPC s rs v after ↔ Returns New.target newPC s rs v after :=
  EndpointBehavior.returns_iff at_old at_new same_behavior
theorem future_prefix {s rs last after} (h : MachineRun Old.target ⟨oldPC,s⟩ rs ⟨last,after⟩) :
    ∃ dst u v, MachineRun New.target ⟨newPC,s⟩ rs ⟨dst,after⟩ ∧
      Represents Old.target last u ∧ Represents New.target dst v ∧ EndpointBehavior.normal u = EndpointBehavior.normal v :=
  EndpointBehavior.machine_prefix at_old at_new same_behavior h
theorem future_custody {loans s ledger events last}
    (run : BranchExecution.Run loans ⟨⟨continuation,s⟩,ledger⟩ events last) :
    ∃ i j v, MachineRun Old.target ⟨oldPC,s⟩ (events.flatMap BranchExecution.Event.replies) ⟨i,last.source.state⟩ ∧
      MachineRun New.target ⟨newPC,s⟩ (events.flatMap BranchExecution.Event.replies) ⟨j,last.source.state⟩ ∧
      Represents Old.target i last.source.program ∧ Represents New.target j v ∧ EndpointBehavior.normal last.source.program = EndpointBehavior.normal v ∧
      Lifetime.Run loans ledger (events.flatMap BranchExecution.Event.lifetimes) last.lifetime :=
  EndpointBehavior.custody at_old at_new same_behavior run
#koto_audit Old.source_accepted
#koto_audit Old.specialized
#koto_audit Old.represented
#koto_audit New.source_accepted
#koto_audit New.specialized
#koto_audit New.represented
#koto_audit same_interface
#koto_audit old_covers
#koto_audit new_covers
#koto_audit common_arrival
#koto_audit same_behavior
#koto_audit live_typed
#koto_audit original_source
#koto_audit unchanged_offer
#koto_audit future_returns
#koto_audit future_prefix
#koto_audit future_custody
`
