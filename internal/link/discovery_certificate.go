// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"strconv"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

// The ordinary pair certificate supplies the source semantics, reference
// history and terminal states. Check either a closed set or a full alternate
// assignment independently of the Go search.
func discoveryCertificate(pair string, net network, raw []byte, p discoveryPolicy, result DiscoveryReport, book []Offer) string {
	var b strings.Builder
	b.WriteString(pair)
	b.WriteString(`
namespace Koto.DiscoveryCertificate
open Koto.Discovery Koto.LinkCertificate
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
`)
	names := make(map[string]string)
	define := func(key, value string) {
		names[value] = key
		fmt.Fprintf(&b, "def %s : String := ", key)
		lang.WriteLeanString(&b, value)
		b.WriteByte('\n')
	}
	define("client", result.Request)
	define("host", result.Host)
	fmt.Fprintf(&b, "def policyDigest := %q\n", result.PolicySHA256)
	for i, r := range result.Participants {
		fmt.Fprintf(&b, "def sourceDigest%d := %q\n", i, r.SourceSHA256)
	}
	kinds := make(map[string]string)
	var menu []string
	for i, k := range p.Kinds {
		define("name"+strconv.Itoa(i), k.Name)
		kinds[k.Name] = "kind" + strconv.Itoa(i)
		menu = append(menu, kinds[k.Name])
	}
	list := func(xs []string) string {
		keys := make([]string, len(xs))
		for i, x := range xs {
			keys[i] = names[x]
		}
		return "[" + strings.Join(keys, ", ") + "]"
	}
	for _, k := range p.Kinds {
		fmt.Fprintf(&b, "def %s : Discovery.Kind := ⟨%s, %s, %t⟩\n",
			kinds[k.Name], names[k.Name], list(k.Accepts), k.Leave == "spare")
	}
	fmt.Fprintf(&b, "def policy : Discovery.Policy := ⟨host, %s, [%s]⟩\n", list(p.Accepts), strings.Join(menu, ", "))
	slot := func(s Offer) string { return fmt.Sprintf("⟨%s, %t⟩", kinds[s.Kind], s.Vacant) }
	alternative := func(a *Assignment, room, key string) {
		fmt.Fprintf(&b, "def %s : Discovery.Assignment := ⟨%s, %s, %s⟩\n", key, names[a.First], list(a.Others), list(a.Unused))
		fmt.Fprintf(&b, "theorem %sLegal : Legal policy %s %s := by decide +kernel\n", key, room, key)
		fmt.Fprintf(&b, "theorem %sChanges : ¬ Forced policy %s := ambiguous %sLegal (by decide +kernel)\n#print axioms %sChanges\n", key, room, key, key)
	}
	minimum := func(key, room string, cut []string) {
		fmt.Fprintf(&b, "theorem %s {other} (guard : Boundary policy %s other) : ∀ x ∈ (%s : List String), x ∈ other := least (by decide +kernel) guard\n#print axioms %s\n", key, room, list(cut), key)
	}
	if result.Policy.Forced {
		minimum("policyMinimum", "(sample policy)", result.Policy.Protected)
		fmt.Fprintf(&b, "theorem allRosters : Stable policy := stable (cut := %s) (by decide +kernel)\n#print axioms allRosters\n", list(result.Policy.Protected))
	} else {
		var roster []string
		for _, s := range result.Policy.Roster {
			roster = append(roster, slot(s))
		}
		fmt.Fprintf(&b, "def witness : List Discovery.Slot := [%s]\n", strings.Join(roster, ", "))
		alternative(result.Policy.Alternative, "witness", "other")
		b.WriteString("theorem counterexample : ¬ Stable policy := unstable (by decide +kernel) otherChanges\n#print axioms counterexample\n")
	}
	if live := result.Current; live != nil {
		ids := make(map[string]string)
		ticket := func(t Offer) string {
			id := ids[t.ID]
			if id == "" {
				id = "member" + strconv.Itoa(len(ids))
				ids[t.ID] = id
				// The participant namespace is independent of kind and role names.
				fmt.Fprintf(&b, "def %s : String := ", id)
				lang.WriteLeanString(&b, t.ID)
				b.WriteByte('\n')
			}
			state := "none"
			if t.Kind != "" {
				state = "some " + slot(t)
			}
			return fmt.Sprintf("⟨%s, %d, %s⟩", id, t.Generation, state)
		}
		event := func(e discoveryEvent) string {
			change := "." + e.Op
			if e.Op == "join" {
				change += " " + kinds[e.Kind]
			}
			return fmt.Sprintf("⟨%s, %d, %s⟩", ids[e.ID], e.Generation, change)
		}
		tickets := discoveryList(book, ticket)
		fmt.Fprintf(&b, "def changes : List Discovery.Event := %s\n", discoveryList(p.Events, event))
		fmt.Fprintf(&b, "def book : List Ticket := %s\n", tickets)
		b.WriteString(`theorem observed : replay policy changes = some book := by decide +kernel
theorem admitted : Valid policy book := replay_valid observed
#print axioms admitted
`)
		if live.Forced {
			minimum("currentMinimum", "(slots book)", live.Protected)
			fmt.Fprintf(&b, "theorem current : Forced policy (slots book) := forced (cut := %s) (by decide +kernel) (by decide +kernel)\n#print axioms current\n", list(live.Protected))
		} else {
			alternative(live.Alternative, "(slots book)", "actual")
		}
		if h := result.Handoff; h != nil {
			updates := discoveryList(h.updates, ticket)
			pack := func(cs []challenge) string {
				return discoveryList(cs, func(c challenge) string {
					a := c.other
					return fmt.Sprintf("⟨%s, ⟨%s, %s, %s⟩⟩", discoveryList(c.support, func(id string) string { return ids[id] }),
						names[a.First], list(a.Others), list(a.Unused))
				})
			}
			fmt.Fprintf(&b, "def batch : Discovery.Batch := ⟨book, %s⟩\n", updates)
			fmt.Fprintf(&b, "def proposed : List Discovery.Event := %s\n", discoveryList(p.Handoff, event))
			fmt.Fprintf(&b, "def required : List Discovery.Event := %s\n", discoveryList(h.WaitFor, event))
			fmt.Fprintf(&b, "def held : List Discovery.Event := %s\n", discoveryList(h.Hold, event))
			fmt.Fprintf(&b, "def plan : Discovery.Batch.Plan := ⟨required.map Discovery.Event.id, held.map Discovery.Event.id, %s, %s, %s, %s⟩\n",
				list(h.left.cut), list(h.right.cut), pack(h.left.pack), pack(h.right.pack))
			b.WriteString(handoffTheorems)
			if a := result.Applied; a != nil {
				fmt.Fprintf(&b, "def applied : List Discovery.Event := %s\n", discoveryList(a.events, event))
				fmt.Fprintf(&b, "def enabled : List Discovery.Event := %s\n", discoveryList(a.Enabled, event))
				fmt.Fprintf(&b, "def afterBook : List Ticket := %s\n", discoveryList(a.book, ticket))
				fmt.Fprintf(&b, "theorem remaining : proposed.length - applied.length = %d := by decide +kernel\n", a.Remaining)
				b.WriteString(appliedTheorems)
				fmt.Fprintf(&b, "def peakBook : List Ticket := %s\n", discoveryList(a.peak, ticket))
				b.WriteString(`theorem peakReplay : replay policy
    (changes ++ (applied ++ batch.publicationsFirst proposed applied (fun _ => true))) =
      some peakBook := by decide +kernel
theorem allOrdersIff : FreeWindow policy changes proposed applied (fun _ => true) ↔
    Forced policy (slots peakBook) :=
  window_iff observed bounds.1 localChanges recorded peakReplay
`)
				if d := a.PublicationsFirst; d.Forced {
					fmt.Fprintf(&b, "theorem allOrders : FreeWindow policy changes proposed applied (fun _ => true) :=\n  allOrdersIff.mpr (forced (cut := %s) (by decide +kernel) (by decide +kernel))\n#print axioms allOrders\n", list(d.Protected))
				} else {
					alternative(d.Alternative, "(slots peakBook)", "premature")
					b.WriteString("theorem orderMatters : ¬ FreeWindow policy changes proposed applied (fun _ => true) :=\n  fun safe => prematureChanges (allOrdersIff.mp safe)\n#print axioms orderMatters\n")
				}
				writeHandoffInput(&b, raw, a)
				if r := a.Rollout; r != nil {
					writeRollout(&b, r, event, ticket, list, alternative)
				}
			}
		}
	}
	if result.Policy.Forced || (result.Current != nil && result.Current.Forced) {
		if result.Policy.Forced {
			b.WriteString("theorem rounds {room : List Discovery.Slot} (ok : Admitted policy room)\n")
		} else {
			b.WriteString("abbrev room := slots book\ntheorem rounds\n")
		}
		b.WriteString(`    {a : Discovery.Assignment} (choice : Legal policy room a)
    {last : Instances (a.others.length + 1)} {w}
    (run : Concurrent.Path dispatch (fun _ => startNetwork) w last)
    (done_ : ∀ i, Stopped (last i)) :
    a.first = host ∧ ∀ i, last i = endNetwork ∧ ∀ r : Fin 2,
      ports r (localTrace i w) = ports r history :=
  Discovery.finished `)
		if result.Policy.Forced {
			b.WriteString("(allRosters room ok)")
		} else {
			b.WriteString("current")
		}
		b.WriteString(" choice composed stopped run done_\n#print axioms rounds\n")
	}
	writeFileReader(&b)
	b.WriteString("def checkFiles (network request : System.FilePath) : IO Unit := do\n")
	writeFileCheck(&b, "network", "", net.manifest, nil, "")
	if result.Applied != nil {
		b.WriteString("  checkFile request policyBytes none\n")
	} else {
		writeFileCheck(&b, "request", "", raw, nil, "")
	}
	for i, ep := range net.endpoints {
		writeFileCheck(&b, "network", net.roles[i].Source, ep.raw, &ep, fmt.Sprintf("image%d", i))
	}
	if result.Applied != nil {
		b.WriteString(`def checkLog (file : System.FilePath) : IO Unit := do
  checkFile file logBytes none
  let _ ← IO.ofExcept (fileInput.check policyBytes logBytes)
`)
		if r := result.Applied.Rollout; r != nil && r.Receipts != nil {
			sources := "[]"
			if len(r.Receipts.SnapshotSources) != 0 {
				sources = "snapshotSources"
			}
			fmt.Fprintf(&b, "  IO.ofExcept (fileInput.checkSources logBytes %s)\n", sources)
		}
		b.WriteString(`end Koto.DiscoveryCertificate

def main : List String → IO Unit
  | [network, request, file] => do
    Koto.DiscoveryCertificate.checkFiles network request
    Koto.DiscoveryCertificate.checkLog file
`)
		if r := result.Applied.Rollout; r != nil && r.Receipts != nil {
			b.WriteString(`  | [network, request, file, output] => do
    Koto.DiscoveryCertificate.checkFiles network request
    Koto.DiscoveryCertificate.checkLog file
    Koto.Artifact.writeText output Koto.DiscoveryCertificate.replyTable.compress
`)
		}
		b.WriteString(`  | _ => throw (IO.userError "expected a pair manifest, a discovery policy and an applied log")
`)
	} else {
		b.WriteString(`end Koto.DiscoveryCertificate

def main : List String → IO Unit
  | [network, request] => Koto.DiscoveryCertificate.checkFiles network request
  | _ => throw (IO.userError "expected a pair manifest and a discovery policy")
`)
	}
	return b.String()
}

// The reader interprets the very bytes it compares with the files. Only
// replay includes this witness, so the original plan keeps its identity.
func writeHandoffInput(b *strings.Builder, policy []byte, a *Applied) {
	name := "fileInput"
	if a.Rollout != nil {
		name = "baseInput"
	}
	fmt.Fprintf(b, "def %s : HandoffInput := ⟨client, policy, changes, proposed, %q, applied⟩\n", name, a.PlanSHA256)
	b.WriteString("def policyBytes : ByteArray := ")
	lang.WriteSourceBytes(b, string(policy))
	b.WriteString("\ndef logBytes : ByteArray := ")
	lang.WriteSourceBytes(b, string(a.raw))
	if a.Rollout != nil {
		return
	}
	b.WriteString(`
theorem fileAccepted {actual} (ok : fileInput.check policyBytes logBytes = .ok actual) :
    HandoffInput.read host policyBytes logBytes = .ok actual ∧ actual = fileInput ∧
    replay actual.policy (actual.changes ++ actual.applied) = some afterBook ∧
    ∀ pre, pre <+: actual.applied → ∃ state,
      replay actual.policy (actual.changes ++ pre) = some state ∧
      Valid actual.policy state ∧ Forced actual.policy (slots state) := by
  obtain ⟨parsed, same⟩ := HandoffInput.check_iff.mp ok
  subst actual
  exact ⟨parsed, rfl, afterReplay, fun _ cut => everyPrefix cut⟩
#print axioms fileAccepted
`)
}

func discoveryList[T any](xs []T, render func(T) string) string {
	items := make([]string, len(xs))
	for i, x := range xs {
		items[i] = render(x)
	}
	return "[" + strings.Join(items, ", ") + "]"
}

const handoffTheorems = `
open Discovery.Batch
set_option synthInstance.maxSize 2048
theorem selected : ∀ e ∈ required ++ held, e ∈ proposed := by decide +kernel
theorem localChanges : batch.Checked policy proposed := by decide +kernel
theorem bounds : batch.Certifies policy plan := by decide +kernel
theorem optimal {wait drop hold} (d : Discovery.Batch.Subset drop batch.withdrawals)
    (u : Discovery.Batch.Subset hold batch.publications) (sub : batch.Within wait drop hold)
    (safe : batch.Preserves policy proposed wait) :
    required.length ≤ drop.length ∧ held.length ≤ hold.length := by
  simpa only [plan, List.length_map] using minimum localChanges bounds d u sub safe
theorem handoff {log} (part : PrefixOfBatch proposed log)
    (order : batch.Respects (barrier plan.drop plan.hold) log) :
    ∃ state, replay policy (changes ++ log) = some state ∧ Valid policy state ∧
      Forced policy (slots state) :=
  Discovery.Batch.commit observed localChanges bounds part order
theorem handoffRounds {log state} (part : PrefixOfBatch proposed log)
    (order : batch.Respects (barrier plan.drop plan.hold) log)
    (seen : replay policy (changes ++ log) = some state)
    {a : Discovery.Assignment} (choice : Legal policy (slots state) a)
    {last : Instances (a.others.length + 1)} {w}
    (run : Concurrent.Path dispatch (fun _ => startNetwork) w last)
    (done_ : ∀ i, Stopped (last i)) :
    a.first = host ∧ ∀ i, last i = endNetwork ∧ ∀ r : Fin 2,
      ports r (localTrace i w) = ports r history := by
  obtain ⟨actual, eq, _, fixed⟩ := handoff part order
  cases Option.some.inj (eq.symm.trans seen)
  exact Discovery.finished fixed choice composed stopped run done_
#print axioms selected
#print axioms optimal
#print axioms handoffRounds
`

const appliedTheorems = `
theorem recorded : PrefixOfBatch proposed applied := by decide +kernel
theorem ordered : plan.InOrder applied := by decide +kernel
theorem everyPrefix {pre} (cut : pre <+: applied) :
    ∃ state, replay policy (changes ++ pre) = some state ∧ Valid policy state ∧
      Forced policy (slots state) := by
  obtain ⟨part, order⟩ := atEachPrefix localChanges bounds recorded ordered cut
  exact handoff part order
theorem afterReplay : replay policy (changes ++ applied) = some afterBook := by decide +kernel
theorem enabledResult : enabled = plan.enabled proposed applied := by decide +kernel
theorem nextChange {e : Discovery.Event} : e ∈ enabled ↔
    PrefixOfBatch proposed (applied ++ [e]) ∧ plan.InOrder (applied ++ [e]) := by
  rw [enabledResult]
  exact enabled_iff localChanges bounds recorded ordered
theorem anyOrder {more} (pick : PrefixOfBatch enabled more)
    {pre} (cut : pre <+: applied ++ more) :
    ∃ state, replay policy (changes ++ pre) = some state ∧ Valid policy state ∧
      Forced policy (slots state) := by
  rw [enabledResult] at pick
  obtain ⟨part, order⟩ := enabled_order localChanges bounds recorded ordered pick
  obtain ⟨sub, ok⟩ := atEachPrefix localChanges bounds part order cut
  exact handoff sub ok
#print axioms remaining
#print axioms everyPrefix
#print axioms afterReplay
#print axioms nextChange
#print axioms anyOrder
`
