// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"slices"
	"strconv"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

type changeFile struct {
	Format  string         `json:"format"`
	Role    string         `json:"role"`
	Source  string         `json:"source"`
	Cut     string         `json:"cut"`
	Reports map[string]int `json:"reports"`
}

// PrepareRoleChange locates the installation cut. Lean decides equivalence
// from the disclosed prefixes and replays the committed word on both images.
func PrepareRoleChange(path, request string) (string, error) {
	net, err := load(path)
	if err != nil {
		return "", err
	}
	var input changeFile
	raw, err := readJSON(request, &input)
	if err != nil {
		return "", err
	}
	if input.Format != "koto/role-change/1" || input.Role == "" || input.Source == "" || input.Cut == "" {
		return "", fmt.Errorf("%s: expected koto/role-change/1 with role, source and cut", request)
	}
	ids := make(map[string]int, len(net.roles))
	for i, role := range net.roles {
		ids[role.Name] = i
	}
	focus, exists := ids[input.Role]
	if !exists {
		return "", fmt.Errorf("unknown role %q", input.Role)
	}
	old := net.endpoints[focus]
	next, err := readRole(request, Role{Name: input.Role, Source: input.Source})
	if err != nil {
		return "", err
	}
	if !slices.Equal(old.Program.Resources, next.Program.Resources) || old.Program.HasSession != next.Program.HasSession ||
		!slices.Equal(old.Program.Session, next.Program.Session) || old.resultType != next.resultType {
		return "", fmt.Errorf("replacement changes the resource bindings, initial session or result type of %q", input.Role)
	}
	next.peers = old.peers
	c, err := readCut(relativeTo(request, input.Cut), net)
	if err != nil {
		return "", err
	}
	reference := net.fifo(c.width)
	cut, err := net.cutAt(c, reference.turns)
	if err != nil {
		return "", err
	}
	counts := make([]int, len(net.roles))
	for name, count := range input.Reports {
		id, found := ids[name]
		if !found || id == focus || count < 0 {
			return "", fmt.Errorf("invalid report from %q with %d entries", name, count)
		}
		if size := len(cut.queues[route{id, focus}]); count > size {
			return "", fmt.Errorf("report from %q requests %d entries, but only %d are queued", name, count, size)
		}
		counts[id] = count
	}
	// A linked local turn does not distinguish close from release. Compare
	// actual actions before each commitment, including the resource identity.
	a, b := old.tree, next.tree
	used := 0
	for _, turn := range reference.turns {
		if turn.actor != focus || used == c.positions[focus] {
			continue
		}
		if b.Kind == "return" || a.Action.Kind != b.Action.Kind || a.Action.Payload != b.Action.Payload ||
			a.Action.Resource != b.Action.Resource || a.Action.Value != b.Action.Value {
			return "", fmt.Errorf("replacement differs at committed action %d of %q", used+1, input.Role)
		}
		advance := func(node *lang.Tree) *lang.Tree {
			if node.Kind == "receive" && !turn.value.Bool {
				return node.No
			}
			return node.Next
		}
		a, b = advance(a), advance(b)
		used++
	}
	return roleChangeCertificate(net, focus, next, input, raw, c, counts, reference.turns), nil
}

func natList(xs []int) string {
	values := make([]string, len(xs))
	for i, n := range xs {
		values[i] = strconv.Itoa(n)
	}
	return "[" + strings.Join(values, ",") + "]"
}

func changeImage(b *strings.Builder, prefix string, ep endpoint) {
	code := ep.Graph(ep.tree)
	fmt.Fprintf(b, "def %sCode : Branch.Code := %s\n", prefix, ep.Program.LeanCode(code))
}

func writeChangeInputs(b *strings.Builder, net network, focus int, next endpoint, input changeFile, request, cut []byte) {
	b.WriteString(`private def sibling (base : System.FilePath) (name : String) : System.FilePath :=
  (base.parent.getD ".") / name
private def checkFile (path : System.FilePath) (expected : ByteArray) (image : Option (ByteArray × Branch.Code)) : IO Unit := do
  let actual ← IO.FS.readBinFile path
  unless actual == expected do throw <| IO.userError s!"input bytes differ at {path}"
  if let some (witness,graph) := image then
    let some text := String.fromUTF8? actual | throw <| IO.userError s!"invalid UTF-8 at {path}"
    let json ← IO.ofExcept (Lean.Json.parse text)
    unless EndpointImage.matchesImage witness graph json do throw <| IO.userError s!"endpoint image differs at {path}"
`)
	for i, ep := range net.endpoints {
		if ep.Image != nil && i != focus {
			fmt.Fprintf(b, "def peer%dCode : Branch.Code := %s\n", i, ep.Program.LeanCode(ep.Image))
			fmt.Fprintf(b, "theorem peer%dLayout : Branch.Represents peer%dCode 0 start%d.program := Branch.matchCode_sound (by decide)\n#koto_audit peer%dLayout\n", i, i, i, i)
		}
	}
	b.WriteString("def checkFiles (network request : System.FilePath) : IO Unit := do\n")
	check := func(base, path string, raw []byte, ep *endpoint, graph string) {
		b.WriteString("  checkFile ")
		if path == "" {
			b.WriteString(base)
		} else {
			fmt.Fprintf(b, "(sibling %s (", base)
			lang.WriteLeanString(b, path)
			b.WriteString("))")
		}
		b.WriteByte(' ')
		lang.WriteSourceBytes(b, string(raw))
		if ep == nil || ep.Image == nil {
			b.WriteString(" none\n")
			return
		}
		b.WriteString(" (some (")
		lang.WriteSourceBytes(b, ep.Source)
		fmt.Fprintf(b, ",%s))\n", graph)
	}
	check("network", "", net.manifest, nil, "")
	check("request", "", request, nil, "")
	check("request", input.Cut, cut, nil, "")
	seen := make(map[string]string)
	for i, ep := range net.endpoints {
		path := net.roles[i].Source
		if ep.Image == nil && seen[path] == ep.hash {
			continue
		}
		seen[path] = ep.hash
		graph := fmt.Sprintf("peer%dCode", i)
		if i == focus {
			graph = "oldCode"
		}
		check("network", path, ep.raw, &ep, graph)
	}
	check("request", input.Source, next.raw, &next, "newCode")
}

func roleChangeCertificate(net network, focus int, next endpoint, input changeFile, request []byte, c cutSpec, counts []int, turns []fifoTurn) string {
	var b strings.Builder
	b.WriteString("import Proof.Audit\nopen Koto Koto.Link Koto.Link.Buffered Koto.Link.QueuedReplacement\nnamespace Koto.RoleChange\nset_option maxRecDepth 32768\nset_option maxHeartbeats 12000000\n")
	for i, ep := range net.endpoints {
		writeRole(&b, i, ep, nil)
	}
	if net.wiring != nil {
		writeWiringProof(&b, net.roles, *net.wiring)
	}
	writeNetworks(&b, len(net.roles), false)
	writeRole(&b, len(net.roles), next, nil)
	fmt.Fprintf(&b, "def focus : Fin initial.size := %d\nabbrev original := start%d\nabbrev candidate := start%d\n", focus, focus, len(net.roles))
	b.WriteString("def names : List String := [")
	for i, role := range net.roles {
		if i > 0 {
			b.WriteByte(',')
		}
		lang.WriteLeanString(&b, role.Name)
	}
	b.WriteString("]\ndef inputs : List String := [")
	for i, ep := range net.endpoints {
		if i > 0 {
			b.WriteByte(',')
		}
		fmt.Fprintf(&b, "%q", ep.hash)
	}
	fmt.Fprintf(&b, "]\ndef candidateHash := %q\n", next.hash)
	writeCapacity(&b, "capacity", len(net.roles), c.capacities)
	writeTurns(&b, "reference", turns)
	writeDisclosureRuns(&b, net, c, focus, counts, turns)
	fmt.Fprintf(&b, "def positions : List Nat := %s\ndef counts : List Nat := %s\n", natList(c.positions), natList(counts))
	changeImage(&b, "old", net.endpoints[focus])
	changeImage(&b, "new", next)
	fmt.Fprintf(&b, "abbrev originalSource := src%d\nabbrev candidateSource := src%d\n", focus, len(net.roles))
	fmt.Fprintf(&b, "abbrev originalSpecializes := specialized%d\nabbrev candidateSpecializes := specialized%d\n", focus, len(net.roles))
	for i := 0; i <= len(net.roles); i++ {
		fmt.Fprintf(&b, "#koto_audit admitted%d\n#koto_audit specialized%d\n", i, i)
	}
	writeChangeInputs(&b, net, focus, next, input, request, c.raw)
	b.WriteString(roleChangeLaws)
	b.WriteString(disclosureLaws)
	b.WriteString(roleChangeOutput)
	return b.String()
}

const roleChangeLaws = `def start : Room initial.size := ⟨startNetwork,empty⟩
def committed := slice (fun i => (positions[i]?).getD 0) reference
def cut := after capacity start committed
def past := localWord focus committed
def before := cut.roles focus
def revised := (replayPorts candidate past).get (by decide)
def replies := past.map Port.reply
def oldMachine := (Branch.machineExecute oldCode ⟨0,original.state⟩ replies).get (by decide)
def newMachine := (Branch.machineExecute newCode ⟨0,candidate.state⟩ replies).get (by decide)

theorem reached : Buffered.Run capacity start committed cut := checked_run (by decide)
theorem positionChecked : ∀ i : Fin initial.size, (localWord i committed).length = (positions[i.val]?).getD 0 := by decide
private theorem referenceRun : Buffered.Run capacity start reference (after capacity start reference) := checked_run (by decide)
private theorem referenceEnd : Buffered.Stopped capacity (after capacity start reference) := stopped_of_no_turn (by decide)
private theorem localAt {w u} (run : Buffered.Run capacity start w u) (i : Fin initial.size) :
    (localWord i reference).take (localWord i w).length = localWord i w := by
  obtain ⟨_,eq⟩ := ((Buffered.prefix_iff referenceRun referenceEnd w).mp ⟨u,run⟩).2.2 i
  rw [← eq]
  simp
theorem locates {w u} (run : Buffered.Run capacity start w u)
    (atCut : ∀ i : Fin initial.size, (localWord i w).length = (positions[i.val]?).getD 0) :
    (∀ i : Fin initial.size, localWord i w = localWord i committed ∧ u.roles i = cut.roles i) ∧
    ∀ a b : Fin initial.size, u.queues (a,b) = cut.queues (a,b) := by
  constructor
  · intro i
    have word : localWord i w = localWord i committed := by
      rw [committed,slice_local,← atCut i,localAt run i]
    have one := ((run_iff ..).mp run).2.2 i
    rw [word] at one
    exact ⟨word,Option.some.inj (one.symm.trans (((run_iff ..).mp reached).2.2 i))⟩
  · intro a b
    rw [queue_at_positions run referenceRun referenceEnd a b, queue_at_positions reached referenceRun referenceEnd a b]
    simp only [atCut,positionChecked]
theorem prefixActions : ∀ i : Fin past.length,
    (replayPorts original (past.take i)).map view = (replayPorts candidate (past.take i)).map view := by decide
theorem arrived : replayPorts original past = some before ∧ replayPorts candidate past = some revised ∧
    before.state = revised.state := by decide
theorem originalPast : ∃ term env, Surface.Run ⟨originalSource,[],original.state⟩ replies ⟨term,env,before.state⟩ ∧
    Surface.Specializes term env before.program :=
  Surface.Specializes.source_run (Buffered.source_run arrived.1) (Surface.specialize_sound originalSpecializes)
theorem candidatePast : ∃ term env, Surface.Run ⟨candidateSource,[],candidate.state⟩ replies ⟨term,env,revised.state⟩ ∧
    Surface.Specializes term env revised.program :=
  Surface.Specializes.source_run (Buffered.source_run arrived.2.1) (Surface.specialize_sound candidateSpecializes)
theorem layouts : Branch.Represents oldCode 0 original.program ∧ Branch.Represents newCode 0 candidate.program ∧
    EndpointImage.covers oldCode original.program = true ∧ EndpointImage.covers newCode candidate.program = true :=
  ⟨Branch.matchCode_sound (by decide), Branch.matchCode_sound (by decide), by decide⟩
theorem addresses : Branch.MachineRun oldCode ⟨0,original.state⟩ replies oldMachine ∧
    Branch.MachineRun newCode ⟨0,candidate.state⟩ replies newMachine ∧
    Branch.Represents oldCode oldMachine.position before.program ∧ Branch.Represents newCode newMachine.position revised.program ∧
    oldMachine.state = before.state ∧ newMachine.state = before.state :=
  ⟨Branch.machineExecute_iff.mp (by decide), Branch.machineExecute_iff.mp (by decide),
   Branch.matchCode_sound (by decide), Branch.matchCode_sound (by decide), by decide⟩

def known : Inbox := report (fun j => cut.queues (j,focus)) (fun j => (counts[j]?).getD 0)
theorem quantities : ∀ j : Fin initial.size, (known j).length = (counts[j.val]?).getD 0 := by decide
def verdict := distinguish known before revised
theorem exact : verdict = none ↔ Equivalent known before revised := indistinguishable_iff
theorem different {w} (found : verdict = some w) : observe known before w ≠ observe known revised w :=
  distinguishes found

def installed : Room initial.size := ⟨replaceRole cut.roles focus revised,cut.queues⟩
private def published (i : Fin initial.size) : Inbox := if i = focus then known else fun _ => []
private theorem authentic (i : Fin initial.size) (j : Nat) : (published i j).IsPrefix (cut.queues (j,i)) := by
  by_cases eq : i = focus
  · subst i
    simpa [published,known,report] using List.take_prefix ((counts[j]?).getD 0) (cut.queues (j,focus))
  · simp [published,eq]
private theorem agreements (ok : verdict = none) (i : Fin initial.size) :
    Equivalent (published i) (cut.roles i) (installed.roles i) := by
  by_cases eq : i = focus
  · subst i
    simpa [before,published,installed,replaceRole] using exact.mp ok
  · simp [Equivalent,installed,replaceRole,eq]
theorem preserves (ok : verdict = none) {w f} (run : Buffered.Run capacity cut w f) :
    ∃ g, Buffered.Run capacity installed w g ∧ f.queues = g.queues ∧
      ∀ i, view (f.roles i) = view (g.roles i) :=
  transfer (s := cut) (d := installed) rfl published authentic (agreements ok) run
theorem sameFutures (ok : verdict = none) {w f g}
    (old : Buffered.Run capacity cut w f) (new : Buffered.Run capacity installed w g) (z : List Turn) :
    (∃ t, Buffered.Run capacity f z t) ↔ ∃ u, Buffered.Run capacity g z u :=
  futures (s := cut) (d := installed) rfl published authentic (agreements ok) old new z

private def incomingAt (j : Nat) (t : Nat) : List Sequence.Value :=
  (outgoing focus ((localWord j reference).take t)).drop (incoming j past).length
private def threshold (j : Nat) : Nat :=
  let limit := (localWord j reference).length + 1
  ((List.range limit).find? (fun t => decide ((known j).IsPrefix (incomingAt j t)))).getD limit
private theorem thresholdChecked : ∀ j : Fin initial.size, ∀ t : Fin ((localWord j reference).length + 1),
    threshold j ≤ t.val ↔ (known j).IsPrefix (incomingAt j t) := by decide
private theorem samePast {w u} (run : Buffered.Run capacity start w u) (here : (localWord focus w).length = past.length) :
    localWord focus w = past := by
  have tested := localAt run focus
  rw [here] at tested
  exact tested.symm.trans (localAt reached focus)
theorem disclosuresReady {w u} (run : Buffered.Run capacity start w u)
    (here : (localWord focus w).length = past.length) :
    (∀ j : Fin initial.size, threshold j ≤ (localWord j w).length) ↔
      ∀ j : Nat, (known j).IsPrefix (u.queues (j,focus)) := by
  have each (j : Fin initial.size) : threshold j ≤ (localWord j w).length ↔
      (known j).IsPrefix (u.queues (j,focus)) := by
    have bound := (((Buffered.prefix_iff referenceRun referenceEnd w).mp ⟨u,run⟩).2.2 j).length_le
    have queue : u.queues (j,focus) = incomingAt j (localWord j w).length := by
      rw [queue_at_positions run referenceRun referenceEnd j focus,here]
      simp only [past,incomingAt,localAt reached focus,start,empty,List.nil_append]
    rw [queue]
    exact thresholdChecked j ⟨_,by omega⟩
  constructor
  · intro met j
    by_cases small : j < initial.size
    · exact (each ⟨j,small⟩).mp (met ⟨j,small⟩)
    · have outside : counts.length ≤ j := by rw [show counts.length = initial.size by decide]; omega
      simp [known,report,List.getElem?_eq_none outside]
  · exact fun words j => (each j).mpr (words j)

theorem installAt {w u} (run : Buffered.Run capacity start w u) (here : (localWord focus w).length = past.length)
    (met : ∀ j : Fin initial.size, threshold j ≤ (localWord j w).length) (ok : verdict = none) :
    let next : Room initial.size := ⟨replaceRole u.roles focus revised,u.queues⟩
    ∀ z, (∀ {f}, Buffered.Run capacity u z f → ∃ g, Buffered.Run capacity next z g ∧
      f.queues = g.queues ∧ ∀ i, view (f.roles i) = view (g.roles i)) ∧
      (∀ {g}, Buffered.Run capacity next z g → ∃ f, Buffered.Run capacity u z f ∧
      f.queues = g.queues ∧ ∀ i, view (f.roles i) = view (g.roles i)) := by
  intro next
  have live := ((run_iff ..).mp run).2.2 focus
  rw [samePast run here] at live
  have current : u.roles focus = before := Option.some.inj (live.symm.trans arrived.1)
  have words := (disclosuresReady run here).mp met
  have available (i : Fin initial.size) (j : Nat) : (published i j).IsPrefix (u.queues (j,i)) := by
    by_cases eq : i = focus
    · subst i; simpa [published] using words j
    · simp [published,eq]
  have agree (i : Fin initial.size) : Equivalent (published i) (u.roles i) (next.roles i) := by
    by_cases eq : i = focus
    · subst i; simpa [next,published,replaceRole,current] using exact.mp ok
    · simp [next,Equivalent,replaceRole,eq]
  intro z
  constructor
  · exact fun h => transfer (s := u) (d := next) rfl published available agree h
  · intro g h
    obtain ⟨f,back,q,roles⟩ := transfer (s := next) (d := u) rfl published available
      (fun i p => (agree i p).symm) h
    exact ⟨f,back,q.symm,fun i => (roles i).symm⟩

#koto_audit reached
#koto_audit positionChecked
#koto_audit locates
#koto_audit prefixActions
#koto_audit arrived
#koto_audit originalPast
#koto_audit candidatePast
#koto_audit layouts
#koto_audit addresses
#koto_audit quantities
#koto_audit exact
#koto_audit different
#koto_audit preserves
#koto_audit sameFutures
#koto_audit disclosuresReady
#koto_audit installAt
`

const roleChangeOutput = `private def valueJSON : Sequence.Value → Lean.Json
  | .unit => .null
  | .bool b => .bool b
private def name (i : Nat) := (names[i]?).getD ""
private def portJSON (p : Port) : Lean.Json :=
  let wire (op : String) (i : Nat) (v : Sequence.Value) :=
    Lean.Json.mkObj [("operation",.str op),("peer",.str (name i)),("value",valueJSON v)]
  match p with
  | .localAction => Lean.Json.mkObj [("operation",.str "local")]
  | .send i v => wire "send" i v
  | .recv i v => wire "receive" i v
def result : Lean.Json :=
  let roles := List.range initial.size
  let participants := roles.map fun i => Lean.Json.mkObj [("name",.str (name i)),
    ("source_sha256",Lean.toJson inputs[i]!),("position",Lean.toJson positions[i]!)]
  let disclosed := (roles.filter fun i => counts[i]! > 0).map fun i =>
    Lean.Json.mkObj [("sender",.str (name i)),("required_position",Lean.toJson (threshold i)),
      ("values",Lean.toJson ((known i).map valueJSON))]
  let requirements := missingSenders.map fun j => (possibleReports j).map fun (i : Fin initial.size) =>
    Lean.Json.mkObj [("role",.str (name i.val)),("position",Lean.toJson (missingPosition j i + 1))]
  let w := verdict
  Lean.Json.mkObj [("format",.str "koto/role-change-result/1"),("role",.str (name focus)),
    ("participants",Lean.toJson participants),("candidate_sha256",.str candidateHash),
    ("old_pc",Lean.toJson oldMachine.position),("accepted",.bool w.isNone),
    ("resume_pc",if w.isNone then Lean.toJson newMachine.position else .null),
    ("reports",Lean.toJson disclosed),("requirements",Lean.toJson requirements),
    ("counterexample",Lean.toJson (w.map (List.map portJSON)))]

def run (args : List String) : IO UInt32 := do
  let [network,request,out] := args | throw <| IO.userError "supply network, change request and result paths"
  checkFiles network request
  IO.FS.writeFile out (result.compress ++ "\n")
  return 0
end Koto.RoleChange
def main := Koto.RoleChange.run
`
