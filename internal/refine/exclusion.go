// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package refine

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"maps"
	"slices"
	"strconv"
	"strings"

	"code.hybscloud.com/koto/internal/jsoninput"
	"code.hybscloud.com/koto/internal/lang"
)

// ExclusionCertificate embeds the checked issuer bodies and the host's
// declared ranges. Lean derives both the classification and the minimum.
func ExclusionCertificate(layoutData []byte, inputs []Source) (string, error) {
	var layout struct {
		Resource string              `json:"resource,case:strict"`
		Entries  map[string][]uint64 `json:"entries,case:strict"`
	}
	if err := jsoninput.ReadNonNull(bytes.NewReader(layoutData), &layout); err != nil {
		return "", fmt.Errorf("exclusion layout: %w", err)
	}
	if layout.Resource == "" || layout.Entries == nil {
		return "", fmt.Errorf("layout requires resource and entries")
	}
	if len(inputs) == 0 {
		return "", fmt.Errorf("expected at least one issuer")
	}
	var b strings.Builder
	b.WriteString("import Proof.Audit\nimport Lean.Data.Json\nnamespace Koto.ExclusionCertificate\n")
	versions := map[string][]string{}
	sites := map[string]int{}
	var digests []string
	n := 0
	for _, src := range inputs {
		issuer, err := ReadIssuer(src)
		if err != nil {
			return "", fmt.Errorf("%s: %w", src.Path, err)
		}
		if issuer.Resource != layout.Resource {
			return "", fmt.Errorf("layout names %s but issuer protects %s", layout.Resource, issuer.Resource)
		}
		digests = append(digests, fmt.Sprintf("\"%x\"", issuer.Digest))
		for _, site := range issuer.Sites {
			if _, ok := sites[site]; !ok {
				sites[site] = len(sites)
			}
		}
		for _, entry := range issuer.Entries {
			if _, ok := layout.Entries[entry.Name]; !ok {
				return "", fmt.Errorf("missing ranges for %s", entry.Name)
			}
			entry.WriteCode(&b, n, sites)
			versions[entry.Name] = append(versions[entry.Name], fmt.Sprintf("issuer%d", n))
			n++
		}
	}
	var pairs []string
	for _, name := range slices.Sorted(maps.Keys(layout.Entries)) {
		if len(versions[name]) == 0 {
			return "", fmt.Errorf("layout entry %s is absent from every issuer", name)
		}
		ids := layout.Entries[name]
		slices.Sort(ids)
		ids = slices.Compact(ids)
		pins := make([]string, len(ids))
		for i, id := range ids {
			pins[i] = strconv.FormatUint(id, 10)
		}
		pairs = append(pairs, fmt.Sprintf("(%s, Exclusion.fromCode [%s] [%s])", lang.LeanName(name), strings.Join(versions[name], ","), strings.Join(pins, ",")))
	}
	fmt.Fprintf(&b, "def named : List (String × Exclusion.Entry) := [%s]\n", strings.Join(pairs, ","))
	fmt.Fprintf(&b, "def resource := %s\ndef sourceDigests : List String := [%s]\ndef layoutDigest := \"%x\"\n", lang.LeanName(layout.Resource), strings.Join(digests, ","), sha256.Sum256(layoutData))
	b.WriteString(exclusionTheorems)
	return b.String(), nil
}

const exclusionTheorems = `def entries := named.map Prod.snd
def summary := Exclusion.describe entries
theorem represents : Exclusion.Represents summary entries := Exclusion.describe_correct entries
theorem checked (ps : List Nat) (selected : Exclusion.minimum entries = some ps) :
    Exclusion.Correct entries (Lifetime.tableTest (Exclusion.tests entries ps)) ∧
    (∀ xs, ((Lifetime.tableTest (Exclusion.tests entries ps)).reads (Exclusion.profile xs)).length ≤ ps.length) ∧
    ∀ test, Exclusion.Correct entries test →
      ps.length ≤ (test.reads (Exclusion.profile (Exclusion.independent entries))).length := by
  simpa only [selected] using Exclusion.certified entries
theorem impossible (missing : Exclusion.minimum entries = none) :
    ¬∃ test, Exclusion.Correct entries test := Exclusion.impossible missing
theorem diagnostic : Exclusion.minimum entries = none ↔ entries.any (Exclusion.fullyMasked entries) = true :=
  Exclusion.masked_iff entries
open Exclusion.Acquisition
theorem serial (ps : List Nat) (chosen : minimumSerial entries = some ps) :
    Exact entries ps ∧ ∀ last test, Exclusion.Correct (expanded entries last) test →
      ps.length ≤ (test.reads (Exclusion.profile (Exclusion.independent (expanded entries last)))).length :=
  optimal chosen
theorem serial_impossible (missing : minimumSerial entries = none) :
    ¬∃ last test, Exclusion.Correct (expanded entries last) test := Exclusion.Acquisition.impossible missing
def acquisition : Lean.Json :=
  match minimumSerial entries with
  | none => Lean.Json.null
  | some ps => Lean.Json.mkObj [("minimum",Lean.toJson ps),
      ("order",Lean.Json.mkObj (named.map fun (name,e) => (name,Lean.toJson (order ps e))))]
def report : Lean.Json := Lean.Json.mkObj [
  ("resource",Lean.toJson resource), ("issuer_sha256",Lean.toJson sourceDigests),
  ("layout_sha256",Lean.toJson layoutDigest), ("minimum",Lean.toJson (Exclusion.minimum entries)),
  ("interface", if (Exclusion.minimum entries).isNone then Lean.Json.null else Lean.Json.mkObj [
    ("masked",Lean.toJson summary.masked), ("requirements",Lean.toJson summary.requirements)]),
  ("acquisition",acquisition),
  ("masked_entries",Lean.toJson (named.filterMap fun (name,e) =>
    if Exclusion.fullyMasked entries e then some name else none))]
#koto_audit represents
#koto_audit checked
#koto_audit impossible
#koto_audit diagnostic
#koto_audit serial
#koto_audit serial_impossible
end Koto.ExclusionCertificate
def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "expected the report path")
  Koto.Artifact.writeText out (Koto.ExclusionCertificate.report.compress ++ "\n")
`
