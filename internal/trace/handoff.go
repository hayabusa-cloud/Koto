// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package trace

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
	"code.hybscloud.com/koto/internal/trace/receipts"
)

// Omitting a view hides the port. An empty list reveals the current label.
type handoffPort struct {
	Source string `json:"source"`
	Events string `json:"events"`
	Stored []Key  `json:"stored"`
	Known  []Key  `json:"known"`
	Target []Key  `json:"target"`
}

type pendingMessage struct {
	Turn   [][]uint32 `json:"turn"`
	Symbol *uint32    `json:"symbol"`
}

type handoffTraffic struct {
	Messages   []pendingMessage `json:"messages"`
	Events     []receipts.Event `json:"events"`
	Reports    [][]uint32       `json:"reports"`
	Additional [][]uint32       `json:"additional_reports"`
}

// Handoff checks one history per port. Only the manifest supplies correlations
// between ports. Lean derives the labels, the optimum and both lookup tables.
func Handoff(ctx context.Context, path string, data []byte) (string, []string, error) {
	var spec struct {
		Format  string           `json:"format"`
		Ports   []handoffPort    `json:"ports"`
		Turns   [][][]uint32     `json:"turns"`
		Pending []pendingMessage `json:"pending"`
		Traffic *handoffTraffic  `json:"traffic"`
	}
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&spec); err != nil {
		return "", nil, fmt.Errorf("handoff manifest: %w", err)
	}
	if dec.Decode(new(any)) != io.EOF || spec.Format != "koto/handoff/1" || len(spec.Ports) == 0 || len(spec.Turns) == 0 {
		return "", nil, fmt.Errorf("expected one koto/handoff/1 manifest with ports and turns")
	}
	seen := make(map[string]bool)
	for i, row := range spec.Turns {
		if len(row) != len(spec.Ports) {
			return "", nil, fmt.Errorf("turn %d needs one input list per port", i)
		}
		key := fmt.Sprint(row)
		if seen[key] {
			return "", nil, fmt.Errorf("turn %d repeats a joint input", i)
		}
		seen[key] = true
	}
	// Validate every declared turn, even if its last send has retired.
	catalog, kind := spec.Pending, "pending"
	if t := spec.Traffic; t != nil {
		if spec.Pending != nil {
			return "", nil, fmt.Errorf("handoff accepts either pending or traffic")
		}
		if t.Messages == nil || t.Events == nil {
			return "", nil, fmt.Errorf("traffic needs messages and events arrays")
		}
		catalog, kind = t.Messages, "traffic"
	}
	for i, m := range catalog {
		if len(m.Turn) != len(spec.Ports) || m.Symbol == nil {
			return "", nil, fmt.Errorf("%s message %d needs one input list per port and a wire symbol", kind, i)
		}
	}
	var layout receipts.Layout
	var extension receipts.Extension
	var pairing []receipts.Match
	var selected []int
	if t := spec.Traffic; t != nil {
		var err error
		selected, pairing, err = receipts.Derive(len(catalog), t.Events)
		if err != nil {
			return "", nil, fmt.Errorf("traffic: %w", err)
		}
		if t.Reports != nil {
			layout, err = receipts.Schedule(ctx, len(catalog), t.Reports, t.Events)
			if err != nil {
				return "", nil, fmt.Errorf("traffic: %w", err)
			}
		}
		if t.Additional != nil {
			if t.Reports == nil {
				return "", nil, fmt.Errorf("traffic: additional_reports requires reports")
			}
			extension, err = receipts.Extend(ctx, layout, t.Reports, t.Additional)
			if err != nil {
				return "", nil, fmt.Errorf("traffic: additional_reports: %w", err)
			}
		}
	} else {
		for i := range catalog {
			selected = append(selected, i)
		}
	}
	n := len(spec.Turns) + len(selected)
	var b strings.Builder
	b.WriteString(lang.PortHeader)
	b.WriteString("open Koto.Port.Cut.Handoff\n")
	inputs := []string{path}
	sites := make([]string, len(spec.Ports))
	recorded := make([][]uint32, len(spec.Ports))
	for i, port := range spec.Ports {
		if !filepath.IsLocal(port.Source) || !filepath.IsLocal(port.Events) ||
			(filepath.Ext(port.Source) != ".koto" && filepath.Ext(port.Source) != ".kir") {
			return "", nil, fmt.Errorf("port %d needs a local .koto or .kir source and a local events path", i)
		}
		source := filepath.Join(filepath.Dir(path), port.Source)
		history := filepath.Join(filepath.Dir(path), port.Events)
		inputs = append(inputs, source, history)
		name := fmt.Sprintf("Port%d", i)
		sites[i] = name + ".site"
		column := make([][]uint32, 0, len(spec.Turns)+len(catalog))
		for _, row := range spec.Turns {
			column = append(column, row[i])
		}
		for _, m := range catalog {
			column = append(column, m.Turn[i])
		}
		actual, err := port.writeSite(&b, name, source, history, column, len(spec.Turns), selected)
		if err != nil {
			return "", nil, fmt.Errorf("port %d: %w", i, err)
		}
		recorded[i] = actual
	}
	if !seen[fmt.Sprint(recorded)] {
		return "", nil, fmt.Errorf("turns omit the recorded joint input")
	}
	fmt.Fprintf(&b, "def sites : List (Site %d) := [%s]\n", n, strings.Join(sites, ","))
	proof, writer, extra := handoffProof, "Transfer.write sites", ""
	if catalog != nil {
		symbols := list(selected, func(i int) string { return fmt.Sprint(*catalog[i].Symbol) })
		fmt.Fprintf(&b, "def batch : Batch %d := ⟨%d,%s,by decide⟩\n", n, len(spec.Turns), symbols)
		proof, writer = pendingProof, "Transfer.writePending sites batch"
		b.WriteString("theorem population : Transfer.accepts sites batch.fresh = true := by decide\n")
	} else {
		b.WriteString("theorem population : Transfer.accepts sites = true := by decide\n")
	}
	b.WriteString(populationProof)
	b.WriteString(proof)
	if t := spec.Traffic; t != nil {
		t.writeCertificate(&b, pairing)
		writer, extra = "Transfer.writeTraffic sites batch traffic pairing", " exactTraffic"
		if t.Reports != nil {
			t.writeMonitor(&b, layout)
			writer, extra = "Transfer.writeMonitor sites batch traffic pairing monitor", " exactTraffic exactLayout"
			if t.Additional != nil {
				t.writeExtension(&b, extension)
				writer, extra = "Transfer.writeExtension sites batch traffic pairing monitor change", extra+" exactExtension"
			}
		}
	}
	b.WriteString("def manifestBytes : ByteArray := ")
	lang.WriteSourceBytes(&b, string(data))
	fmt.Fprintf(&b, "\ndef main := %s manifestBytes population%s\n", writer, extra)
	return b.String(), inputs, nil
}

func grant(keys []Key) string {
	if keys == nil {
		return "none"
	}
	return "(some " + list(keys, leanKey) + ")"
}

func (s handoffPort) writeSite(b *strings.Builder, name, source, history string, column [][]uint32, fresh int, selected []int) ([]uint32, error) {
	input, err := os.ReadFile(source)
	if err != nil {
		return nil, err
	}
	p, err := lang.ReadProtocol(source, input)
	if err != nil {
		return nil, err
	}
	if p == nil {
		return nil, fmt.Errorf("%s: expected a protocol endpoint", source)
	}
	events, err := os.ReadFile(history)
	if err != nil {
		return nil, err
	}
	r, err := localHistory(p, input, events)
	if err != nil {
		return nil, err
	}
	for _, keys := range [][]Key{s.Stored, s.Known, s.Target} {
		for i, q := range keys {
			if !slices.Contains(r.Live, q) || slices.Contains(keys[:i], q) {
				return nil, fmt.Errorf("expected distinct live requests in each grant, got %v", q)
			}
		}
	}
	sizes := receivedSizes(p, r.Position)
	for i, row := range column {
		if row == nil || len(row) != len(sizes) {
			return nil, fmt.Errorf("turn %d needs a list of %d received ranks", i, len(sizes))
		}
		for j, rank := range row {
			if rank >= sizes[j] {
				return nil, fmt.Errorf("turn %d: rank %d outside receive %d", i, rank, j)
			}
		}
	}
	if fresh+len(selected) < len(column) {
		// Selected indices are strictly increasing, so compact in place.
		for j, i := range selected {
			column[fresh+j] = column[fresh+i]
		}
		column = column[:fresh+len(selected)]
	}
	fmt.Fprintf(b, "namespace %s\n", name)
	b.WriteString(strings.TrimPrefix(r.Certificate, lang.PortHeader))
	b.WriteString(p.StorageCertificate())
	fmt.Fprintf(b, "\ndef site : Site %d := ⟨\n  String.fromUTF8! ", len(column))
	lang.WriteSourceBytes(b, s.Source)
	b.WriteString(",\n  String.fromUTF8! ")
	lang.WriteSourceBytes(b, s.Events)
	rows := list(column, leanRanks)
	fmt.Fprintf(b, ",\n  endpoint,loans,events,finalState,(fun x => %s[x]),\n  %s,%s,%s,storage,allocation,inputBytes,historyBytes,%s,%s⟩\nend %s\n",
		rows, grant(s.Stored), grant(s.Known), grant(s.Target), p.LeanSlotNames(), r.credit(), name)
	return r.Data, nil
}

func leanRanks(xs []uint32) string {
	return list(xs, func(x uint32) string { return fmt.Sprint(x) })
}

func (t handoffTraffic) writeCertificate(b *strings.Builder, pairing []receipts.Match) {
	messages := list(t.Messages, func(m pendingMessage) string { return fmt.Sprintf("(%s,%d)", list(m.Turn, leanRanks), *m.Symbol) })
	events := list(t.Events, func(e receipts.Event) string {
		if e.Send != nil {
			return fmt.Sprintf(".send %d", *e.Send)
		}
		return ".retire " + leanRanks(e.Retire)
	})
	pairs := list(pairing, func(p receipts.Match) string { return fmt.Sprintf("(%d,%d)", p.Report, p.Send) })
	fmt.Fprintf(b, "def traffic : Traffic := ⟨%s,%s⟩\ndef pairing : Receipts.Witness := %s\n", messages, events, pairs)
	b.WriteString(`theorem exactTraffic : Transfer.certified sites batch traffic pairing = true := by decide
#print axioms exactTraffic
theorem possible (r : OldReply) : r ∈ Transfer.oldRows sites batch ↔
    ∃ x i, (∃ stock, Receipts.Run traffic.events stock ∧ stock x) ∧ Receipts.message traffic.events x = some i ∧
      traffic.messages[i]? = some r :=
  Transfer.survives_iff sites exactTraffic r
#print axioms possible
`)
}

func (t handoffTraffic) layout(l receipts.Layout, reports [][]uint32) string {
	rules := make([]string, len(reports))
	for r, mask := range reports {
		inputs := list(l.Inputs[r], func(pieces []int) string { return list(pieces, func(i int) string { return fmt.Sprint(i) }) })
		rules[r] = fmt.Sprintf("⟨%s,%s⟩", leanRanks(mask), inputs)
	}
	return fmt.Sprintf("⟨%d,%s,[%s]⟩", len(t.Messages), list(l.Regions, leanRanks), strings.Join(rules, ", "))
}

func (t handoffTraffic) writeMonitor(b *strings.Builder, l receipts.Layout) {
	fmt.Fprintf(b, "def monitor : Receipts.Layout := %s\n", t.layout(l, t.Reports))
	b.WriteString(`theorem exactLayout : monitor.acceptsTraffic traffic = true := by decide
#print axioms exactLayout
theorem checkpoint :
    (monitor.run traffic.events).ok = true ∧
      monitor.pendingIndices (monitor.run traffic.events) = traffic.indices pairing := by
  have h := Receipts.Layout.admissible exactLayout
  exact Receipts.Layout.recorded h.1.1 h.1.2 h.2
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp exactTraffic).1).2
#print axioms checkpoint
theorem continuation {future : Receipts.History} (known : future.all monitor.admits = true) :
    let t := future.foldl monitor.step (monitor.run traffic.events)
    (t.ok = true ↔ ∃ s, Receipts.Run (traffic.events ++ future) s) ∧
      (t.ok = true → ∀ i, (t.read 0).bits i = true ↔
        ∃ x, Receipts.Possible (traffic.events ++ future) x ∧
          Receipts.message (traffic.events ++ future) x = some i) := by
  have h := Receipts.Layout.admissible exactLayout
  exact Receipts.Layout.continues h.1.1 h.2 known
#print axioms continuation
theorem reuse {future : Receipts.History} (known : future.all monitor.admits = true)
    (covered : (future.foldl monitor.step (monitor.run traffic.events)).covered
      traffic.messages (traffic.replies pairing) = true)
    {k f} (found : solution = some (k,f)) {s pos i turn c}
    (run : Receipts.Run (traffic.events ++ future) s) (live : s pos)
    (sent : Receipts.message (traffic.events ++ future) pos = some i)
    (row : traffic.messages[i]? = some (turn,c)) :
    ∃ x, sites.map (fun site => site.inputs x) = turn ∧ batch.pending x = some c ∧
      (views.receiver (List.finRange _) f).lookup (views.known x,c) = some (views.target x) :=
  Transfer.reuse sites exactTraffic exactLayout known covered (optimalMessage found).1 run live sent row
#print axioms reuse
`)
}

const populationProof = `#print axioms population
theorem recorded : ∃ x, ∀ s ∈ sites, s.inputs x = s.cut.data :=
  Transfer.recorded sites population
#print axioms recorded
theorem reachable (s) (hs : s ∈ sites) (x) :
    run s.loans (start s.endpoint) (s.varied x) = some (localAt s.problem x) :=
  (Transfer.reaches sites population s hs x).2
#print axioms reachable
def views := Transfer.views sites
`

const handoffProof = `theorem observation {R : Type} (f : _ → R) :
    views.Works f ↔
    (∀ x y, views.stored x = views.stored y → f x = f y) ∧
    ∀ s ∈ sites, ∀ d, s.target = some d →
      Robust s.problem (fun x => (views.known x,f x)) s.loans s.cut d :=
  Transfer.exact_iff sites f
#print axioms observation
theorem rejected : Transfer.solution sites = none ↔ ∃ x y, views.Clash x y :=
  views.refusal List.mem_finRange
#print axioms rejected
theorem optimalMessage {k f} (found : Transfer.solution sites = some (k,f)) :
    views.Fits k f ∧ (∀ m g, views.Fits m g → k ≤ m) ∧
    (views.least (List.finRange _) f ↔ ∃ (Y : Type) (g : _ → Y), views.Works g ∧ views.Coarsest g) :=
  let best := views.minimum List.mem_finRange found
  ⟨best.1,best.2,views.exists_least List.mem_finRange found⟩
#print axioms optimalMessage
theorem delivered {k f} (found : Transfer.solution sites = some (k,f)) (x) :
    Transfer.deliver sites f (fun s => (s.machine x).bank) = some (views.target x) :=
  Transfer.delivery sites population found x
#print axioms delivered
`

const pendingProof = `def transfer := Transfer.mixed sites batch
def solution := transfer.solve (List.finRange _)
theorem observation (k : Nat) (f : _ → Nat) :
    transfer.Fits k f ↔ (∀ x, f x < k) ∧ Column.Keeps batch.pending f ∧
    (∀ x y, x.val < batch.fresh → y.val < batch.fresh →
      views.stored x = views.stored y → f x = f y) ∧
    ∀ s ∈ sites, ∀ d, s.target = some d →
      Robust s.problem (fun x => (views.known x,f x)) s.loans s.cut d :=
  Transfer.mixed_iff sites batch k f
#print axioms observation
theorem rejected : solution = none ↔ ∃ x y, transfer.Clash x y :=
  transfer.refusal List.mem_finRange
#print axioms rejected
theorem optimalMessage {k f} (found : solution = some (k,f)) :
    transfer.Fits k f ∧ (∀ m g, transfer.Fits m g → k ≤ m) ∧
    (transfer.least (List.finRange _) f ↔ ∀ m h, transfer.Fits m h →
       ∀ x y : transfer.Fresh, h x = h y → f x = f y) :=
  let best := transfer.minimum List.mem_finRange found
  ⟨best.1,best.2,transfer.least_on_wire List.mem_finRange best.1⟩
#print axioms optimalMessage
theorem delivered {k f} (found : solution = some (k,f)) (x) :
    Transfer.deliverMixed sites batch f x (fun s => (s.machine x).bank) = some (views.target x) :=
  Transfer.deliveryMixed sites batch population found x
#print axioms delivered
theorem delayed {k f} (found : solution = some (k,f)) (x c) (hit : batch.pending x = some c) :
    (views.receiver (List.finRange _) f).lookup (views.known x,c) = some (views.target x) :=
  transfer.pending_lookup List.mem_finRange (optimalMessage found).1 x c hit
#print axioms delayed
`

func (t handoffTraffic) writeExtension(b *strings.Builder, u receipts.Extension) {
	parts := list(u.Parts, func(xs [][]uint32) string { return list(xs, leanRanks) })
	fmt.Fprintf(b, "def change : Receipts.Extension := ⟨%s,%s⟩\n", t.layout(u.Layout, u.Reports), parts)
	b.WriteString(`theorem exactExtension : change.checked monitor = true := by decide
#print axioms exactExtension
theorem totalExtension {answer} (result : change.total? monitor = some answer) :
    change.Total monitor traffic.events ↔ answer = true := by
  have h := Receipts.Layout.admissible exactLayout
  exact Receipts.Extension.total_answer exactExtension h.1.1 h.2 checkpoint.1 result
#print axioms totalExtension
theorem switched {past : Receipts.History} (before : past.all monitor.admits = true)
    {v} (found : change.restore monitor (monitor.run (traffic.events ++ past)) = some v)
    (later : Receipts.History) :
    later.foldl change.layout.step v = change.layout.run (traffic.events ++ past ++ later) := by
  have h := Receipts.Layout.admissible exactLayout
  exact Receipts.Extension.continues exactExtension h.1.1 (by simp [h.2,before]) found later
#print axioms switched
theorem reuseAfterSwitch {past later : Receipts.History}
    (before : past.all monitor.admits = true) (after : later.all change.layout.admits = true)
    {v} (found : change.restore monitor (monitor.run (traffic.events ++ past)) = some v)
    (covered : (later.foldl change.layout.step v).covered traffic.messages (traffic.replies pairing) = true)
    {k f} (plan : solution = some (k,f)) {s pos i turn c}
    (run : Receipts.Run (traffic.events ++ past ++ later) s) (live : s pos)
    (sent : Receipts.message (traffic.events ++ past ++ later) pos = some i)
    (row : traffic.messages[i]? = some (turn,c)) :
    ∃ x, sites.map (fun site => site.inputs x) = turn ∧ batch.pending x = some c ∧
      (views.receiver (List.finRange _) f).lookup (views.known x,c) = some (views.target x) :=
  Transfer.reuseExtension sites exactTraffic exactLayout exactExtension before after found covered
    (optimalMessage plan).1 run live sent row
#print axioms reuseAfterSwitch
`)
}
