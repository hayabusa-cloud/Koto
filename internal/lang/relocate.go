// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"slices"
	"strconv"
	"strings"
)

type routeStep struct {
	action   Action
	received bool
}

type pcPair struct {
	left, right int
}

func (i Instruction) successor(bit bool) int {
	if i.Kind == "receive" && !bit {
		return i.No
	}
	return i.Next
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

// Unequal classes with the same offer must differ on at least one
// successor. Follow that reply in the finite graphs, preferring true,
// without searching the product of their remaining continuations.
func distinguishingPath(old, next []Instruction, oldClasses, newClasses []int, at pcPair) []bool {
	var path []bool
	for {
		a, b := old[at.left], next[at.right]
		if offered(a) != offered(b) {
			return path
		}
		bit := oldClasses[a.Next] != newClasses[b.Next]
		path = append(path, bit)
		at = pcPair{a.successor(bit), b.successor(bit)}
	}
}

// The witness carries a bit per commit. Only a branching receive needs
// that bit to reproduce a decision, and either endpoint may read it.
func (p Program) describeDivergence(old, next []Instruction, at pcPair, path []bool) string {
	steps := make([]string, len(path))
	for i, bit := range path {
		a, b := old[at.left], next[at.right]
		if a.Kind == "receive" || b.Kind == "receive" {
			steps[i] = "recv " + strconv.FormatBool(bit)
		} else {
			steps[i] = p.DescribeOffer(a)
		}
		at = pcPair{a.successor(bit), b.successor(bit)}
	}
	when := "immediately"
	if len(steps) != 0 {
		when = "after [" + strings.Join(steps, ", ") + "]"
	}
	return fmt.Sprintf("%s\n  offers differ at addresses %d and %d (%s vs %s)", when, at.left, at.right,
		p.DescribeOffer(old[at.left]), p.DescribeOffer(next[at.right]))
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

func relocationLayouts(inputs ...Endpoint) ([]relocationLayout, error) {
	layouts := make([]relocationLayout, len(inputs))
	for i, input := range inputs {
		tree, out, err := input.Elaborate()
		if err != nil {
			return nil, err
		}
		if i > 0 {
			old := layouts[0]
			switch {
			case !slices.Equal(old.Resources, input.Resources):
				return nil, fmt.Errorf("%s: replacement changes the declared resource bindings", input.path)
			case old.HasSession != input.HasSession || !slices.Equal(old.Session, input.Session):
				return nil, fmt.Errorf("%s: replacement changes the initial session", input.path)
			case old.out.Type != out.Type:
				return nil, fmt.Errorf("%s: replacement changes the result type", input.path)
			case !old.out.equal(out):
				return nil, fmt.Errorf("%s: replacement changes the residual resource or session obligations", input.path)
			}
		}
		input.tree, input.out = tree, out
		layouts[i] = relocationLayout{input, input.Graph(tree)}
	}
	return layouts, nil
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
	visited := make(map[pcPair]bool)
	var rest, newRest *Tree
	var to int
	rejected := -1
	var path []routeStep
	var visit func(*Tree, *Tree, int, int, []routeStep) bool
	visit = func(old, revised *Tree, pc, dst int, prefix []routeStep) bool {
		pair := pcPair{pc, dst}
		if visited[pair] {
			return false
		}
		visited[pair] = true
		if pc == from {
			if oldClasses[pc] != newClasses[dst] {
				if rejected < 0 {
					rejected = dst
				}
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
		if rejected < 0 {
			return 0, "", fmt.Errorf("no common committed path to old address %d", from)
		}
		at := pcPair{from, rejected}
		witness := distinguishingPath(e.code, next.code, oldClasses, newClasses, at)
		return 0, "", fmt.Errorf("no matching continuation at old address %d\n  replacement address %d diverges %s",
			from, rejected, e.Program.describeDivergence(e.code, next.code, at, witness))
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
	writePairLaws(&b, "Old", "New", e, next)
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

func revisionName(i, last int) string {
	switch i {
	case 0:
		return "Old"
	case last:
		return "New"
	default:
		return fmt.Sprintf("Via%d", i)
	}
}

func writeReplacementHeader(b *strings.Builder, layouts ...relocationLayout) {
	b.WriteString("import Proof.Audit\n" + branchOpens)
	for i, l := range layouts {
		writeBranchCertificate(b, "Koto."+revisionName(i, len(layouts)-1), l.Program, l.tree, l.out, l.code, false)
	}
	b.WriteString("open Koto Koto.EndpointReplacement\nset_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n")
}

func writeReplacementWitnesses(b *strings.Builder, layouts ...relocationLayout) {
	for i, l := range layouts {
		if i != 0 {
			b.WriteByte('\n')
		}
		fmt.Fprintf(b, "def %sWitness : ByteArray := ", strings.ToLower(revisionName(i, len(layouts)-1)))
		WriteSourceBytes(b, l.Source)
	}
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

// RelocationPath follows the selected destination at each hop. Every hop
// has its own arrival witness. Only the final table reaches the worker.
func RelocationPath(inputs []Endpoint) (string, error) {
	if len(inputs) < 2 {
		return "", fmt.Errorf("relocation requires at least two endpoints")
	}
	layouts, err := relocationLayouts(inputs...)
	if err != nil {
		return "", err
	}
	var b strings.Builder
	writeReplacementHeader(&b, layouts...)
	last := len(layouts) - 1
	for i := 1; i <= last; i++ {
		from, to := revisionName(i-1, last), revisionName(i, last)
		if last > 1 {
			fmt.Fprintf(&b, "namespace Hop%d\n", i)
		}
		writePairLaws(&b, from, to, layouts[i-1], layouts[i])
		writeTable(&b, from, to, layouts[i-1], layouts[i])
		if last > 1 {
			fmt.Fprintf(&b, "end Hop%d\n", i)
		}
	}
	if last > 1 {
		writeComposedTable(&b, last)
	}
	b.WriteString(`theorem preserves_source : LiveRevision.Correct Old.source Old.initial Old.expected Old.target :=
  LiveRevision.source Old.source_accepted Old.specialized Old.represented
#koto_audit valid
#koto_audit preserves_source
`)
	if DistinctRows(layouts[last].code) {
		b.WriteString(`theorem unique_position {es slots i j} (a b : LiveRevision.Plan Old.target es)
    (left : a.play slots 0 = some ⟨New.target,i⟩)
    (right : b.play slots 0 = some ⟨New.target,j⟩) : i = j :=
  LiveRevision.unique_position (matchCode_sound Old.represented) a b left right
    (GraphMinimum.distinct_sound (by decide +kernel))
#koto_audit unique_position
`)
	}
	writeReplacementTable(&b, layouts, `((Lean.toJson rows).compress ++ "\n")`)
	return b.String(), nil
}

func writeReplacementTable(b *strings.Builder, layouts []relocationLayout, render string) {
	writeReplacementWitnesses(b, layouts...)
	last := len(layouts) - 1
	b.WriteString("\ndef main (args : List String) : IO UInt32 := do\n  let [")
	for i := range layouts {
		fmt.Fprintf(b, "%sFile,", strings.ToLower(revisionName(i, last)))
	}
	fmt.Fprintf(b, "output] := args | throw <| IO.userError \"supply %d endpoints in order and an output table\"\n", len(layouts))
	for i, l := range layouts {
		fmt.Fprintf(b, "  let _ ← %s\n", l.fileCheck("", revisionName(i, last)))
	}
	fmt.Fprintf(b, "  Koto.Artifact.writeText output %s\n  return 0\n", render)
}

// Valid alone would also hold for a table that refuses every move. Check
// every lookup against the ordered semantic tables, including missing rows.
func writeComposedTable(b *strings.Builder, hops int) {
	var rows, valid, resume, exact []string
	for i := 1; i <= hops; i++ {
		hop := fmt.Sprintf("Hop%d.", i)
		rows = append(rows, hop+"rows")
		valid = append(valid, hop+"valid")
		resume = append(resume, hop+"resume")
		exact = append(exact, hop+"rows_exact")
	}
	fmt.Fprintf(b, `def rows := [%s].foldl LiveRevision.fuse %s
theorem valid : LiveRevision.Valid Old.target New.target rows :=
  %s
theorem path_exact (pc : Nat) :
    LiveRevision.lookup rows pc =
      [%s].foldl (fun dst hop => dst.bind (LiveRevision.lookup hop)) (some pc) := by
  simp only [rows, LiveRevision.lookup_fuse, List.foldl_cons, List.foldl_nil, Option.bind_some,
    %s]
#koto_audit path_exact
`, strings.Join(rows[1:], ", "), rows[0], strings.Join(valid, " |>.fuse "),
		strings.Join(resume, ", "), strings.Join(exact, ", "))
}

func writeTable(b *strings.Builder, from, to string, e, next relocationLayout) {
	fmt.Fprintf(b, tableLaws, from, to)
	var addresses []int
	if e.tree.NeedsIndexedProof() || next.tree.NeedsIndexedProof() {
		addresses = layoutMap(e.code, next.code)
	}
	if addresses != nil {
		b.WriteString("def destination (i : Nat) : Nat := ")
		writeLookup(b, 0, len(addresses), func(i int) { fmt.Fprint(b, addresses[i]) })
		fmt.Fprintf(b, `
def rows := (List.range %[1]s.target.length).map (fun i => some (destination i))
theorem rows_exact : rows = resume := LayoutMap.table_eq
  (matchCode_sound %[1]s.represented) (matchCode_sound %[2]s.represented) (by decide +kernel) old_covers
#koto_audit rows_exact
`, from, to)
	} else {
		fmt.Fprintf(b, `def rows := RelocationSearch.table
  (matchCode_sound %[1]s.represented) (matchCode_sound %[2]s.represented)
theorem rows_exact : rows = resume := RelocationSearch.table_eq _ _
#koto_audit rows_exact
`, from, to)
	}
	fmt.Fprintf(b, `theorem valid : LiveRevision.Valid %[1]s.target %[2]s.target rows := by
  rw [rows_exact]
  exact LiveRevision.direct (matchCode_sound %[1]s.represented) (matchCode_sound %[2]s.represented)
`, from, to)
}

const tableLaws = `def resume := BehavioralRelocation.table %[1]s.target %[2]s.target %[1]s.program %[2]s.program
theorem no_destination {pc} (bound : pc < %[1]s.target.length) :
    resume[pc]? = some none ↔ ∀ dst, ¬ BehavioralRelocation.Eligible %[1]s.target %[2]s.target %[1]s.program %[2]s.program pc dst :=
  BehavioralRelocation.missing_iff bound
theorem represented_cut {pc dst} (row : resume[pc]? = some (some dst)) :
    ∃ u v, Represents %[1]s.target pc u ∧ Represents %[2]s.target dst v ∧ EndpointBehavior.normal u = EndpointBehavior.normal v :=
  BehavioralRelocation.represented_cut (matchCode_sound %[1]s.represented) (matchCode_sound %[2]s.represented) row
theorem common_arrival {pc dst} (row : resume[pc]? = some (some dst)) :
    ∃ past after, MachineRun %[1]s.target ⟨0,%[1]s.initial⟩ past ⟨pc,after⟩ ∧
      MachineRun %[2]s.target ⟨0,%[2]s.initial⟩ past ⟨dst,after⟩ := by
  rw [← same_interface.2.1]
  exact BehavioralRelocation.common_arrival (matchCode_sound %[1]s.represented) (matchCode_sound %[2]s.represented)
    (check_iff.mp %[1]s.accepted).2 row
theorem original_source {pc dst past s future last} (row : resume[pc]? = some (some dst))
    (pre : MachineRun %[1]s.target ⟨0,%[1]s.initial⟩ past ⟨pc,s⟩)
    (post : MachineRun %[2]s.target ⟨dst,s⟩ future last) :
    ∃ q env u v, Surface.Run ⟨%[1]s.source,[],%[1]s.initial⟩ (past ++ future) ⟨q,env,last.state⟩ ∧
      Surface.Specializes q env u ∧ Represents %[2]s.target last.position v ∧ EndpointBehavior.normal u = EndpointBehavior.normal v :=
  BehavioralRelocation.original_source %[1]s.specialized (matchCode_sound %[1]s.represented) (matchCode_sound %[2]s.represented) row pre post
#koto_audit %[1]s.source_accepted
#koto_audit %[1]s.specialized
#koto_audit %[1]s.represented
#koto_audit %[2]s.source_accepted
#koto_audit %[2]s.specialized
#koto_audit %[2]s.represented
#koto_audit same_interface
#koto_audit old_covers
#koto_audit new_covers
#koto_audit represented_cut
#koto_audit common_arrival
#koto_audit no_destination
#koto_audit original_source
`

func writePairLaws(b *strings.Builder, from, to string, old, next relocationLayout) {
	fmt.Fprintf(b, `theorem same_interface :
    %[1]s.reserved = %[2]s.reserved ∧ %[1]s.initial = %[2]s.initial ∧ %[1]s.expected = %[2]s.expected := by decide
`, from, to)
	for _, side := range []struct {
		label, name string
		tree        *Tree
	}{{"old", from, old.tree}, {"new", to, next.tree}} {
		proof := "by decide"
		if side.tree.NeedsIndexedProof() {
			proof = side.name + ".covered"
		}
		fmt.Fprintf(b, "theorem %s_covers : EndpointImage.covers %s.target %s.program = true := %s\n",
			side.label, side.name, side.name, proof)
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
