// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"strconv"
	"strings"
)

func writeRollout(b *strings.Builder, r *Rollout, event func(discoveryEvent) string,
	ticket func(Offer) string, names func([]string) string, alternative func(*Assignment, string, string)) {
	events := func(es []discoveryEvent) string { return discoveryList(es, event) }
	plans := discoveryList(r.plans, func(g Handoff) string {
		return "⟨" + events(g.WaitFor) + ", " + events(g.Hold) + "⟩"
	})
	fmt.Fprintf(b, "\ndef plans : List Rollout.Gate := %s\ndef commits : List Discovery.Event := %s\n", plans, events(r.commits))
	b.WriteString(`def fileInput : RolloutInput := ⟨baseInput, plans, commits⟩
theorem typedPlans : Rollout.WellFormed batch proposed plans := by decide +kernel
#print axioms typedPlans
`)
	fmt.Fprintf(b, "def mixedBook : List Ticket := %s\n", discoveryList(r.book, ticket))
	if !r.Compatible {
		fmt.Fprintf(b, "def conflicting : List Discovery.Event := %s\n", events(r.Conflict.Events))
		alternative(r.Conflict.Alternative, "(slots mixedBook)", "switched")
		b.WriteString(rolloutConflict)
		return
	}
	fmt.Fprintf(b, "def nextEvents : List Discovery.Event := %s\n", events(r.Enabled))
	fmt.Fprintf(b, "def commonHold : List Discovery.Event := %s\n", events(r.Guard.Hold))
	fmt.Fprintf(b, "def waitForAny : List (List Discovery.Event) := %s\n", discoveryList(r.Guard.WaitForAny, events))
	fmt.Fprintf(b, "def noticeRoutes : List Notice.Route := %s\n", discoveryList(r.Routes, func(row NoticeRoute) string {
		return "(" + event(row.Withdrawal) + ", " + events(row.Publications) + ")"
	}))
	fmt.Fprintf(b, `theorem compatible : Rollout.Safe policy changes proposed applied plans :=
  Rollout.certify (cut := %s) (cuts := %s)
    observed bounds.1 localChanges recorded typedPlans (by decide +kernel) (by decide +kernel)
`, names(r.cuts[0]), discoveryList(r.cuts[1:], names))
	b.WriteString(rolloutTheorems)
	if r.Receipts != nil {
		writeReceipts(b, r.Receipts, events)
	}
}

func writeReceipts(b *strings.Builder, t *ReceiptTable, events func([]discoveryEvent) string) {
	groups := discoveryList(t.Groups, func(g ReceiptGroup) string {
		return fmt.Sprintf("⟨%s, %s, %d⟩", events(g.Withdrawals), events(g.Publications), g.Stride)
	})
	fmt.Fprintf(b, `def replyGroups : List Replies.Group := %s
def replyOwners := (noticeRoutes.flatMap Prod.snd).eraseDups
def replyAlphabet : Nat := %d
def replyLabels : List Nat := %s
`, groups, t.Alphabet, discoveryList(t.Labels, strconv.Itoa))
	if t.Followup == nil {
		fmt.Fprintf(b, "def replyProbes : List Nat := %s\n", discoveryList(t.probes, strconv.Itoa))
	}
	b.WriteString(receiptLayout)
	if len(t.SnapshotSources) == 0 && t.Followup == nil {
		b.WriteString(receiptTheorems)
	} else {
		fmt.Fprintf(b, "def snapshotSources : List Discovery.Event := %s\n", events(t.SnapshotSources))
		if t.Followup != nil {
			slots := discoveryList(t.Followup, func(p [2]int) string {
				return fmt.Sprintf("(%d, %d)", p[0], p[1])
			})
			fmt.Fprintf(b, "def replySlots : Pairing.Slots := %s\n", slots)
			b.WriteString(followupTheorems)
		} else {
			b.WriteString(snapshotTheorems)
		}
	}
	b.WriteString(receiptRender)
	if len(t.SnapshotSources) != 0 {
		b.WriteString("    (\"snapshot_sources\", Lean.toJson (snapshotSources.map replyEvent)),\n")
	}
	if t.Followup != nil {
		b.WriteString("    (\"followup\", Lean.toJson replySlots),\n")
	}
	b.WriteString("    (\"alphabet\", Lean.toJson replyAlphabet)]\n")
}

const receiptLayout = `theorem replyGroupsExact : Replies.Layout noticeRoutes replyOwners replyGroups := by
  constructor <;> decide +kernel
theorem groupedLayout :
    Replies.Layout (Notice.routes plans proposed (applied ++ commits)) replyOwners replyGroups := by
  rw [← routesExact]
  exact replyGroupsExact
`

const receiptTheorems = `theorem replyValid : Replies.valid replyGroups replyOwners replyLabels replyAlphabet = true :=
  by decide +kernel
theorem replyExhausted :
    ReplyBound.check (Replies.compatible replyGroups replyOwners) replyAlphabet replyProbes = true :=
  by decide +kernel
theorem replyExact {a v z} (owner : z ∈ replyOwners)
    (prior : Broadcast.Seen (Notice.watch noticeRoutes [z]) a v) :
    Replies.accepts replyGroups replyLabels z v (Replies.send replyGroups replyLabels a) = true ↔
      Notice.Same plans proposed (applied ++ commits) [z] a v :=
  (Replies.compare replyGroupsExact replyValid owner prior).trans futureAnswers.symm
theorem replyUpper :
    Broadcast.Central plans proposed (applied ++ commits) replyOwners
      (fun a => (⟨Replies.send replyGroups replyLabels a, Replies.bounded replyValid a⟩ : Fin replyAlphabet)) :=
  Replies.upper typedPlans groupedLayout replyValid
theorem replyMinimum {α : Type} {other : List Discovery.Event → α}
    (works : Broadcast.Central plans proposed (applied ++ commits) replyOwners other) :
    ∃ xs : List (List Discovery.Event), replyAlphabet ≤ xs.length ∧
      (∀ a ∈ xs, Rollout.Includes (Receipt.table plans proposed (applied ++ commits) replyOwners) a) ∧
      (xs.map other).Nodup :=
  Replies.lower localChanges typedPlans mixedPart groupedLayout replyExhausted works
`

const snapshotLayout = `theorem replySources : snapshotSources.Nodup ∧
    Rollout.Includes (Notice.watch noticeRoutes replyOwners) snapshotSources := by
  decide +kernel
theorem replySplit : Snapshot.Split replyGroups snapshotSources := by
  unfold Snapshot.Split
  decide +kernel
`

const snapshotValidity = `theorem replyValid :
    Snapshot.valid replyGroups replyOwners snapshotSources replyLabels replyAlphabet = true :=
  by decide +kernel
theorem replyExhausted :
    ReplyBound.check (Snapshot.compatible replyGroups replyOwners snapshotSources)
      replyAlphabet replyProbes = true := by decide +kernel
`

const snapshotRecovery = `theorem replyRepair {a v z} (owner : z ∈ replyOwners)
    (prior : Broadcast.Seen (Notice.watch noticeRoutes [z]) a v) :
    Snapshot.Exact (Notice.watch noticeRoutes [z]) snapshotSources a v
      (Snapshot.resolve replyGroups snapshotSources replyLabels z v (Replies.send replyGroups replyLabels a)) :=
  Snapshot.repair replyGroupsExact replySplit replyValid owner prior
theorem replyExact {a cut tail z} (owner : z ∈ replyOwners)
    (prior : Broadcast.Seen (Notice.watch noticeRoutes [z]) a (cut ++ tail))
    (eligible : Broadcast.Seen (Notice.watch noticeRoutes [z]) cut snapshotSources)
    (part : PrefixOfBatch proposed ((applied ++ commits) ++ (cut ++ tail)))
    (fresh : z.id ∉ cut.map Discovery.Event.id) :
    Snapshot.Covered (Snapshot.resolve replyGroups snapshotSources replyLabels z
      (cut ++ tail) (Replies.send replyGroups replyLabels a)) cut ↔
      Notice.Same plans proposed ((applied ++ commits) ++ cut) [z] a tail := by
  rw [Snapshot.credit localChanges typedPlans part fresh, Receipt.table, ← routesExact]
  exact Snapshot.covered_iff (replyRepair owner prior) prior eligible
    (fun _ _ => List.mem_append_left _)
theorem replyUpper :
    Snapshot.Correct plans proposed (applied ++ commits) replyOwners snapshotSources
      (fun a => (⟨Replies.send replyGroups replyLabels a, Snapshot.bounded replyValid a⟩ : Fin replyAlphabet)) :=
  Snapshot.upper localChanges typedPlans groupedLayout replySplit replyValid
`

const snapshotMinimum = `theorem replyMinimum {α : Type} {other : List Discovery.Event → α}
    (works : Snapshot.Correct plans proposed (applied ++ commits) replyOwners snapshotSources other) :
    ∃ xs : List (List Discovery.Event), replyAlphabet ≤ xs.length ∧
      (∀ a ∈ xs, Rollout.Includes (Receipt.table plans proposed (applied ++ commits) replyOwners) a) ∧
      (xs.map other).Nodup :=
  Snapshot.lower localChanges typedPlans mixedPart groupedLayout replySplit replyExhausted works
`

const snapshotAudit = `#print axioms replySources
#print axioms replyRepair
`

const snapshotTheorems = snapshotLayout + snapshotValidity + snapshotRecovery + snapshotMinimum + snapshotAudit

const followupValidity = `theorem replyBinary : Pairing.Binary replyGroups := by
  unfold Pairing.Binary
  decide +kernel
theorem replyPairs :
    Pairing.check replyGroups snapshotSources replyLabels replySlots replyAlphabet = true :=
  by decide +kernel
theorem replyValid :
    Snapshot.valid replyGroups replyOwners snapshotSources replyLabels replyAlphabet = true :=
  (Pairing.valid replyBinary replyGroupsExact replyPairs).1
theorem replyInverse : Pairing.inverse replyGroups replyLabels replySlots = true :=
  (Pairing.valid replyBinary replyGroupsExact replyPairs).2
theorem replyCount : Replies.width replyGroups +
    (Pairing.singletons replyGroups snapshotSources).length = 2 * replyAlphabet := by
  decide +kernel
def replyCode : Placement.Table := ⟨replyLabels, replySlots⟩
theorem replyPlacement : replyCode.check = true := by decide +kernel
theorem replyKeys : replyCode.keys = 2 ^ replyGroups.length :=
  Placement.Table.binary_keys replyBinary replyPairs
theorem replyIsolated {α : Type} {other : List Discovery.Event → α}
    (works : Snapshot.Correct plans proposed (applied ++ commits) replyOwners snapshotSources other)
    {i j} (hi : i ∈ replyCode.isolated) (hj : j < replyCode.keys)
    (eq : other (Replies.sample replyGroups [] i) = other (Replies.sample replyGroups [] j)) :
    i = j := by
  apply Placement.Table.forced replyBinary groupedLayout replyPairs hi hj
  exact Snapshot.compatible_iff.mpr fun _ hz =>
    ⟨Snapshot.force localChanges typedPlans mixedPart groupedLayout replySplit works eq hz,
      Snapshot.force localChanges typedPlans mixedPart groupedLayout replySplit works eq.symm hz⟩
#print axioms replyPlacement
#print axioms replyIsolated
`

const followupMinimum = `def replyBit (a : List Discovery.Event) :=
  Pairing.answer replyLabels replySlots (Replies.address replyGroups a)
theorem replyDecoded {a} (scope : Rollout.Includes (Notice.watch noticeRoutes replyOwners) a)
    (e : Discovery.Event) :
    e ∈ Replies.sample replyGroups []
      (Pairing.decode replySlots (Replies.send replyGroups replyLabels a) (replyBit a)) ↔ e ∈ a :=
  Pairing.decoded replyBinary replyGroupsExact replyInverse scope e
theorem replyFuture :
    Pairing.Resolves (Receipt.table plans proposed (applied ++ commits) replyOwners)
      (fun a => (⟨Replies.send replyGroups replyLabels a, Snapshot.bounded replyValid a⟩ : Fin replyAlphabet))
      replyBit :=
  Pairing.resolves replyBinary groupedLayout replyInverse (Snapshot.bounded replyValid)
theorem replyMinimum {k : Nat} {other : List Discovery.Event → Fin k} {bit : List Discovery.Event → Bool}
    (works : Snapshot.Correct plans proposed (applied ++ commits) replyOwners snapshotSources other)
    (future : Pairing.Resolves (Receipt.table plans proposed (applied ++ commits) replyOwners) other bit) :
    replyAlphabet ≤ k := by
  have bound := Pairing.minimum localChanges typedPlans mixedPart replyBinary groupedLayout replySplit works future
  rw [replyCount] at bound
  omega
#print axioms replyDecoded
#print axioms replyFuture
`

const followupTheorems = snapshotLayout + followupValidity + snapshotRecovery + followupMinimum + snapshotAudit

const receiptRender = `def oldReply (m : Nat) (row visible : List Discovery.Event) : Recheck.Query :=
  ⟨Notice.watch noticeRoutes replyOwners, replyGroups, replyLabels, m, row, visible⟩

theorem replyChecked (m row visible) :
    (oldReply m row visible).Checked noticeRoutes replyOwners :=
  ⟨rfl,replyGroupsExact⟩

theorem replyLeast {m row visible cut} (prior : Broadcast.Seen row cut visible) :
    Rollout.Includes cut (oldReply m row visible).missing ↔
      ∀ a, (oldReply m row visible).Report a → Notice.Agree row (cut ++ a) visible :=
  Recheck.Query.least (replyChecked m row visible) prior

theorem replyRecheck {b : Discovery.Batch} {es gs log target visible cut} (m : Nat)
    (wf : Rollout.WellFormed b es gs)
    (prior : Broadcast.Seen (Receipt.table gs es log target) cut visible) :
    let q := oldReply m (Receipt.table gs es log target) visible
    Recheck.Meaning q.Report (fun a => Notice.Same gs es log target (cut ++ a) visible)
      (q.classify cut) :=
  Recheck.Query.future (replyChecked m _ _) wf rfl prior

#print axioms replyLeast
#print axioms replyRecheck
#print axioms replyExact
#print axioms replyUpper
#print axioms replyMinimum

def replyEvent (e : Discovery.Event) : Lean.Json :=
  let fields := [("id", Lean.toJson e.id), ("generation", Lean.toJson e.generation)]
  Lean.Json.mkObj (fields ++ match e.change with
    | .leave => [("op", .str "leave")]
    | .retire => [("op", .str "retire")]
    | .join k => [("op", .str "join"), ("kind", .str k.name)])

def replyTable : Lean.Json :=
  let groups := replyGroups.map fun g => Lean.Json.mkObj [
    ("withdrawals", Lean.toJson (g.sources.map replyEvent)),
    ("publications", Lean.toJson (g.owners.map replyEvent)),
    ("stride", Lean.toJson g.stride)]
  Lean.Json.mkObj [("groups", Lean.toJson groups), ("labels", Lean.toJson replyLabels),
`

const rolloutConflict = `theorem incompatible : ¬ Rollout.Safe policy changes proposed applied plans :=
  Rollout.conflict (more := conflicting)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) switchedChanges
theorem fileAccepted {actual} (ok : fileInput.check policyBytes logBytes = .ok actual) :
    RolloutInput.read host policyBytes logBytes = .ok actual ∧ actual = fileInput ∧
    actual.commits = [] ∧ ¬ Rollout.Safe actual.base.policy actual.base.changes
      actual.base.proposed actual.base.applied actual.plans := by
  obtain ⟨parsed, same⟩ := RolloutInput.check_iff.mp ok
  subst actual
  exact ⟨parsed, rfl, rfl, incompatible⟩
#print axioms fileAccepted
`

const rolloutTheorems = `theorem mixedPart : PrefixOfBatch proposed (applied ++ commits) := by decide +kernel
theorem mixedRun : Rollout.Run plans applied commits := Rollout.ordered_iff.mp (by decide +kernel)
theorem mixedReplay : replay policy (changes ++ (applied ++ commits)) = some mixedBook :=
  by decide +kernel
theorem mixedEnabled : nextEvents = Rollout.enabled plans proposed (applied ++ commits) :=
  by decide +kernel
theorem mixedNext {e : Discovery.Event} : e ∈ nextEvents ↔
    PrefixOfBatch proposed (applied ++ (commits ++ [e])) ∧ Rollout.Run plans applied (commits ++ [e]) := by
  rw [mixedEnabled]
  exact Rollout.enabled_iff mixedPart mixedRun
theorem mixedAny {more} (pick : PrefixOfBatch nextEvents more)
    {pre} (cut : pre <+: commits ++ more) :
    ∃ state, replay policy (changes ++ (applied ++ pre)) = some state ∧ Valid policy state ∧
      Forced policy (slots state) := by
  rw [mixedEnabled] at pick
  obtain ⟨part, run⟩ := Rollout.enabled_order mixedPart mixedRun pick
  exact Rollout.atPrefix compatible part run cut
theorem minimal : Rollout.Basis plans (applied ++ commits) waitForAny := by decide +kernel
theorem guardExact {seen e} (reports : Rollout.Includes proposed seen)
    (member : e ∈ proposed) (fresh : e.id ∉ (applied ++ commits).map Discovery.Event.id) :
    (e ∉ commonHold ∨ Rollout.Hits waitForAny seen) ↔
    ∃ g ∈ plans, e.id ∈ g.hold.map Discovery.Event.id →
      Discovery.Batch.Subset (g.waitFor.map Discovery.Event.id)
        ((applied ++ commits ++ seen).map Discovery.Event.id) := by
  rw [show commonHold = Rollout.held plans proposed (applied ++ commits) by decide +kernel]
  exact Rollout.guard_iff localChanges typedPlans minimal reports member fresh
theorem routesExact : noticeRoutes = Notice.routes plans proposed (applied ++ commits) :=
  by decide +kernel
theorem futureAnswers {own a c} :
    Notice.Same plans proposed (applied ++ commits) own a c ↔
      Notice.Agree (Notice.watch noticeRoutes own) a c := by
  rw [routesExact]
  exact Notice.same_iff typedPlans
theorem transfer {own start cut} :
    Notice.Transfer plans proposed (applied ++ commits) own start cut
      (Notice.snapshot (Notice.watch noticeRoutes own) start) ↔
    Notice.Overlap (Notice.watch noticeRoutes own) start cut := by
  rw [routesExact]
  exact Notice.transfer_iff typedPlans
theorem receiptExact {own s}
    (path : Receipt.Path (Notice.watch noticeRoutes own) {} s)
    (sent : s.replies ≠ []) :
    Receipt.Ready (Notice.watch noticeRoutes own) s ↔
      Notice.Same plans proposed (applied ++ commits) own s.replica s.visible := by
  rw [routesExact] at path ⊢
  exact Receipt.ready_iff typedPlans path sent
theorem broadcastExact {α : Type} {own} {send : List Discovery.Event → α} :
    Broadcast.Central plans proposed (applied ++ commits) own send ↔
      Broadcast.Proper noticeRoutes own send := by
  rw [routesExact]
  exact Broadcast.central_iff localChanges typedPlans mixedPart
theorem localReplies {α : Type} {own} {send : List Discovery.Event → α} :
    Broadcast.Local noticeRoutes own send ↔
      Broadcast.Central plans proposed (applied ++ commits) own send := by
  rw [routesExact]
  exact Broadcast.local_iff localChanges typedPlans mixedPart
theorem replyLayout {own} :
    Broadcast.Layout noticeRoutes own (Broadcast.universal noticeRoutes own)
      (Broadcast.selective noticeRoutes own) := by
  rw [routesExact]
  exact Broadcast.layout (Notice.distinct localChanges)
theorem foldedReply {own z a v} (member : z ∈ own)
    (prior : Broadcast.Seen (Notice.watch noticeRoutes [z]) a v) :
    Broadcast.Accept (Notice.watch noticeRoutes [z]) (Broadcast.universal noticeRoutes own)
      (Broadcast.encode noticeRoutes own (Broadcast.universal noticeRoutes own)
        (Broadcast.selective noticeRoutes own) a) v ↔
      Notice.Same plans proposed (applied ++ commits) [z] a v :=
  (Broadcast.accept_iff replyLayout member prior).trans futureAnswers.symm
theorem replyLower {α : Type} {own} {send : List Discovery.Event → α}
    (rigid : Broadcast.Rigid noticeRoutes own (Broadcast.selective noticeRoutes own))
    (works : Broadcast.Central plans proposed (applied ++ commits) own send) :
    Function.Injective fun m : Broadcast.Label noticeRoutes own
        (Broadcast.universal noticeRoutes own) (Broadcast.selective noticeRoutes own) =>
      send (Broadcast.sample (Broadcast.universal noticeRoutes own) m.val.1 m.val.2) := by
  have layout := replyLayout (own := own)
  rw [routesExact] at layout rigid ⊢
  exact Broadcast.lower localChanges typedPlans mixedPart layout rigid works
theorem byPublisher {more pre}
    (part : PrefixOfBatch proposed ((applied ++ commits) ++ more))
    (admit : Notice.Local noticeRoutes plans (applied ++ commits) more)
    (cut : pre <+: commits ++ more) :
    ∃ state, replay policy (changes ++ (applied ++ pre)) = some state ∧
      Valid policy state ∧ Forced policy (slots state) := by
  rw [routesExact] at admit
  exact Notice.preserve localChanges typedPlans compatible mixedRun part admit cut
theorem byOwner {more pre}
    (part : PrefixOfBatch proposed ((applied ++ commits) ++ more))
    (admit : Receipt.Authorized noticeRoutes plans (applied ++ commits) more)
    (cut : pre <+: commits ++ more) :
    ∃ state, replay policy (changes ++ (applied ++ pre)) = some state ∧
      Valid policy state ∧ Forced policy (slots state) :=
  byPublisher part (Receipt.localize admit) cut
theorem fileAccepted {actual} (ok : fileInput.check policyBytes logBytes = .ok actual) :
    RolloutInput.read host policyBytes logBytes = .ok actual ∧ actual = fileInput ∧
    Rollout.Safe actual.base.policy actual.base.changes actual.base.proposed
      actual.base.applied actual.plans ∧
    noticeRoutes = Notice.routes actual.plans actual.base.proposed
      (actual.base.applied ++ actual.commits) ∧
    replay actual.base.policy (actual.base.changes ++ (actual.base.applied ++ actual.commits)) =
      some mixedBook ∧
    ∀ pre, pre <+: actual.commits → ∃ state,
      replay actual.base.policy (actual.base.changes ++ (actual.base.applied ++ pre)) = some state ∧
      Valid actual.base.policy state ∧ Forced actual.base.policy (slots state) := by
  obtain ⟨parsed, same⟩ := RolloutInput.check_iff.mp ok
  subst actual
  exact ⟨parsed, rfl, compatible, routesExact, mixedReplay, fun _ cut =>
    Rollout.atPrefix compatible mixedPart mixedRun cut⟩
#print axioms mixedNext
#print axioms mixedAny
#print axioms guardExact
#print axioms futureAnswers
#print axioms transfer
#print axioms receiptExact
#print axioms broadcastExact
#print axioms localReplies
#print axioms foldedReply
#print axioms replyLower
#print axioms byPublisher
#print axioms byOwner
#print axioms fileAccepted
`
