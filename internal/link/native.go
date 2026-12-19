// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"strings"

	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/lang"
)

type Backend struct {
	role, provider, pkg string
	client              bool
	Code                []byte
	Proof               string
	Inputs              []string
}

// PrepareBackend shares the exact source snapshot and schedule of the link.
func PrepareBackend(path, role, provider string) (Backend, error) {
	return PrepareService(path, role, provider, "")
}

// PrepareService emits an importable package or, with no package, a command.
func PrepareService(path, role, provider, pkg string) (Backend, error) {
	return prepareRole(path, Backend{role: role, provider: provider, pkg: pkg})
}

// PrepareClient leaves the choice of transport to the host.
func PrepareClient(path, role string) (Backend, error) {
	return prepareRole(path, Backend{role: role, client: true})
}

func prepareRole(path string, b Backend) (Backend, error) {
	b.Inputs = []string{path}
	_, cert, err := preparePortCut(path, "", 0, &b)
	b.Proof = cert
	return b, err
}

func (b *Backend) emit(proof *strings.Builder, rs []portRole, path string) error {
	names := make([]string, len(rs))
	id := -1
	for i, r := range rs {
		names[i] = r.Role.Name
		b.Inputs = append(b.Inputs, relativeTo(path, r.Role.Source))
		if names[i] == b.role {
			id = i
		}
	}
	if id < 0 {
		if b.client {
			return fmt.Errorf("unknown protocol role %q", b.role)
		}
		return fmt.Errorf("unknown native role %q", b.role)
	}
	r := rs[id]
	if b.client {
		fmt.Fprintf(proof, "namespace Role%d\n", id)
		proof.WriteString("theorem accepted : endpoint.valid = true := by decide\n#print axioms accepted\n")
		proof.WriteString(r.Protocol.StorageCertificate())
		fmt.Fprintf(proof, `def route := Target.routing %[1]d plan
theorem located {l es d a rest} (h : run l (start endpoint) es = some d)
    (next : d.rest = a :: rest) :
    ∃ j, (Native.rows %[1]d plan)[endpoint.code.length - d.rest.length]? = some (a,j) ∧
      route[endpoint.code.length - d.rest.length]? = some (Target.peerCode j) :=
  Target.routeAt (by decide) h next
#print axioms located
end Role%[1]d
def main (args : List String) : IO Unit := do
  let [manifest,out] := args | throw <| IO.userError "expected manifest and target"
  Manifest.replay manifestBytes files declared [manifest]
  Target.write Role%[1]d.endpoint Role%[1]d.storage out (some Role%[1]d.route)
`, id)
		return nil
	}
	code, part, err := gogen.Native(r.Protocol, r.partners, names, b.provider, b.pkg)
	if err != nil {
		return err
	}
	b.Code = code
	fmt.Fprintf(proof, "namespace Role%d\n", id)
	proof.WriteString(part)
	fmt.Fprintf(proof, `theorem specialized : Native.code (Native.rows %[1]d plan) frames = nativeCalls.map some := by decide +kernel
#print axioms specialized
theorem frameAllocation : Native.Frames.valid (Native.rows %[1]d plan) frames := by decide +kernel
#print axioms frameAllocation
theorem provisioned : Native.Capacity.config (Native.rows %[1]d plan) ports.length = provision := by decide +kernel
#print axioms provisioned
theorem shared (n : Nat) :
    (∀ again, Native.Capacity.Safe (Native.Capacity.reserve (Native.rows %[1]d plan) none
      again 0 (Native.rows %[1]d plan)) n) ↔ provision.2.2.2 ≤ n := by
  rw [Native.Capacity.allLosses, ← provisioned]
  rfl
#print axioms shared
theorem admission (framed : Bool) :
    Native.Policy.Covers framed provision.1.length (Native.rows %[1]d plan)
      (Native.Policy.budget framed provision.1.length provision.2.2.2) := by
  rw [Native.Policy.exact, ← provisioned]
  simp [Native.Capacity.config, Native.Policy.Budget.Fits]
#print axioms admission
theorem dispatch {l es d a rest}
    (h : run l (start endpoint) es = some d) (next : d.rest = a :: rest) :
    ∃ c, nativeCalls[endpoint.code.length - d.rest.length]? = some c ∧
      (Native.rows %[1]d plan)[endpoint.code.length - d.rest.length]? = some (a,c.peer) ∧
      Native.select (Native.rows %[1]d plan) frames (endpoint.code.length - d.rest.length) (a,c.peer) = some c :=
  Native.dispatch (by decide) specialized h next
#print axioms dispatch
theorem driven {l d} (packets : List Native.Drive.Packet)
    (h : run l (start endpoint) (Native.Drive.decode ⟨0,.empty⟩ packets).2 = some d) :
    let trace := Native.Drive.decode ⟨0,.empty⟩ packets
    execute (erase (start endpoint)) (attempts trace.2) = some (erase d) ∧
      Native.Drive.number trace.1.saved = (attempts trace.2).length := by
  simpa only [Native.Drive.number,Nat.zero_add] using
    Native.Drive.projection ⟨0,.empty⟩ packets h
#print axioms driven
theorem directCost {l d} (packets : List Native.Drive.Packet)
    (h : run l (start endpoint) (Native.Drive.decode ⟨0,.empty⟩ packets).2 = some d) :
    let out := Native.Drive.decode ⟨0,.empty⟩ packets
    let rs := attempts out.2
    ∃ trace m, Native.Drive.walk (Native.Drive.resolve (Native.rows %[1]d plan) frames) 0 rs = some trace ∧
      Native.Drive.walk (fun j => nativeCalls[j]?) 0 rs = some trace ∧
      trace.length = Native.Drive.number out.1.saved ∧
      storage.play (storage.initial endpoint) rs = some m ∧ storage.Represents (erase d) m ∧
      ∀ w, Target.Layout.room w 0 endpoint.code → m.bank.length ≤ w :=
  Native.Drive.lowered (by decide) specialized allocation packets h
#print axioms directCost
end Role%[1]d
def backend : ByteArray := `, id)
	// Only the surrounding code is quoted. Replay computes the policy
	// initializer from the role's checked peer and output counts.
	const call = "p, err := urex.NewPolicy("
	before, args, found := strings.Cut(string(code), call)
	_, after, end := strings.Cut(args, ")\n")
	if !found || !end {
		return fmt.Errorf("missing native policy initializer")
	}
	lang.WriteSourceBytes(proof, before+call)
	fmt.Fprintf(proof, " ++ (Native.Policy.render %t Role%d.provision.1.length Role%d.provision.2.2.2).toUTF8 ++ ", b.provider == "framed", id, id)
	lang.WriteSourceBytes(proof, ")\n"+after)
	proof.WriteString(`
def main (args : List String) : IO Unit := do
  let [target,manifest] := args | throw <| IO.userError "expected Go command and manifest"
  Manifest.replay manifestBytes files declared [manifest]
  unless (← IO.FS.readBinFile target) == backend do
    throw <| IO.userError "native Go command differs"
`)
	return nil
}
