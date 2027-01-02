// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package link

import (
	"fmt"
	"strings"

	"code.hybscloud.com/koto/internal/gogen"
	"code.hybscloud.com/koto/internal/lang"
)

// PrepareExchange checks both participants before emitting either one.
// Restrict the queue bound to the turn shape from which it follows.
func PrepareExchange(path, name, provider, pkg string, width int) (Backend, error) {
	net, roles, err := recurringRoutes(path, false)
	if err != nil {
		return Backend{}, err
	}
	if len(roles) != 2 {
		return Backend{}, fmt.Errorf("a native exchange requires exactly two participants")
	}
	b := Backend{Inputs: []string{path}}
	id := -1
	for i, role := range roles {
		decl := net.roles[i]
		if decl.Name == name {
			id = i
		}
		b.Inputs = append(b.Inputs, relativeTo(path, decl.Source))
		word := role.Word()
		if len(word) != 2 || !word[0].Send || word[1].Send || word[0].Type != lang.Bool || word[1].Type != lang.Bool {
			return Backend{}, fmt.Errorf("native exchange requires !Bool.?Bool.repeat at %q", decl.Name)
		}
		for _, j := range net.endpoints[i].peers {
			if j != 1-i {
				return Backend{}, fmt.Errorf("native exchange requires one remote peer at %q", decl.Name)
			}
		}
		p := role.Program
		if len(p.Resources) > 1 || len(p.Resources) == 1 && p.Resources[0].Kind != "buffer" {
			return Backend{}, fmt.Errorf("native exchange supports one optional send buffer at %q", decl.Name)
		}
		if p.GoHost != nil || role.Image {
			return Backend{}, fmt.Errorf("native exchange requires role source without a host at %q", decl.Name)
		}
	}
	if id < 0 {
		return Backend{}, fmt.Errorf("unknown recurring role %q", name)
	}
	code, binding, decls, err := gogen.Exchange(roles[id], net.roles[1-id].Name, provider, pkg, width)
	if err != nil {
		return Backend{}, err
	}
	b.Code = code
	var cert strings.Builder
	cert.WriteString(`import Proof.PhysicalOwner
import Proof.RoleMinimum
import Proof.EndpointImage
open Koto.Role
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
`)
	for i, role := range roles {
		role.WriteRoleFacts(&cert, i)
		fmt.Fprintf(&cert, "#guard Member%d.spec.word == [true,false]\n", i)
	}
	cert.WriteString("open Koto\ndef binding : ByteArray := ")
	lang.WriteSourceBytes(&cert, string(binding))
	cert.WriteString("\ndef declarations : ByteArray := ")
	lang.WriteSourceBytes(&cert, decls)
	cert.WriteString("\n")
	writeFileReader(&cert)
	cert.WriteString(`#print axioms PhysicalOwner.reconstruct
#print axioms EndpointExecution.method
def main (args : List String) : IO Unit := do
  let [target,manifest] := args | throw <| IO.userError "expected service and manifest"
`)
	writeFileCheck(&cert, "manifest", "", net.manifest, nil, "")
	for i, decl := range net.roles {
		cert.WriteString("  checkFile (ReplayJSON.inputPath manifest (")
		lang.WriteLeanString(&cert, decl.Source)
		fmt.Fprintf(&cert, ")) Member%d.witness none\n", i)
	}
	fmt.Fprintf(&cert, `  let file ← IO.FS.readBinFile target
  unless EndpointGo.accepts binding Member%[1]d.reserved declarations false false Member%[1]d.code file do
    throw <| IO.userError "generated exchange differs"
`, id)
	b.Proof = cert.String()
	return b, nil
}
