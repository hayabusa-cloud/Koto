// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package gogen

import (
	"fmt"
	"go/format"
	"strings"

	"code.hybscloud.com/koto/internal/lang"
)

func branchExit(result lang.Type, code []lang.Instruction, next int) string {
	node := code[next]
	return fmt.Sprintf("s.position = %d\n%s\n", next, stepReturn(result, "progress", node.Value, node.Kind == "return"))
}

func GenerateGraph(p lang.Program, binding Binding, result lang.Type, code []lang.Instruction) ([]byte, error) {
	var b strings.Builder
	writeStep(&b, binding, result)
	for pc, instruction := range code {
		fmt.Fprintf(&b, "case %d:\n", pc)
		if instruction.Kind == "return" {
			b.WriteString(stepReturn(result, "0", instruction.Value, true) + "\n")
			continue
		}
		action := instruction.Action
		writeCall(&b, binding.Methods[p.BindingKey(action)], action, instruction.Kind == "receive", result)
		if instruction.Kind == "receive" {
			b.WriteString("if value {\n" + branchExit(result, code, instruction.Next) + "} else {\n" + branchExit(result, code, instruction.No) + "}\n")
		} else {
			b.WriteString(branchExit(result, code, instruction.Next))
		}
	}
	b.WriteString("}\n" + stepReturn(result, "0", lang.Value{}, true) + "\n}\n")
	return format.Source([]byte(b.String()))
}
