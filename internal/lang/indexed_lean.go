// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package lang

import (
	"fmt"
	"strings"
)

// HasDelimitedControl reports whether the original endpoint used a prompt.
func (p Program) HasDelimitedControl() bool {
	return p.authored != nil && p.authored.hasControl()
}

// WriteAdmittedSource names the lexical source shared by graph and link
// proofs. Only indexed proofs need to split admission across paths.
func (p Program) WriteAdmittedSource(b *strings.Builder, indexed bool) {
	control := p.HasDelimitedControl()
	if p.authored == nil || !indexed && !control {
		fmt.Fprintf(b, "def source : Koto.Surface.Program := %s\n", p.LeanSurface())
		return
	}
	fmt.Fprintf(b, "def inputs : Koto.OwnedSurface.Inputs := %s\n", p.leanInputs())
	if control {
		fmt.Fprintf(b, "def control : Koto.Delimited.Term := %s\n", p.authored.leanLexicalTerm())
		b.WriteString(`theorem control_ok : (Koto.Delimited.expand inputs control).isSome = true := by decide
def authored : Koto.JoinArguments.Source := (Koto.Delimited.admitted inputs control control_ok).val
`)
	} else {
		fmt.Fprintf(b, "def authored : Koto.JoinArguments.Source := %s\n", p.authored.leanLexicalTerm())
	}
	if indexed {
		writeLexicalPaths(b)
	} else {
		b.WriteString("theorem lexical : (Koto.JoinSelection.elaborate inputs authored).isSome = true := by decide\n")
	}
	b.WriteString(`def source : Koto.Surface.Program := Koto.GraphAdmission.source inputs authored lexical
theorem original : Koto.JoinSelection.elaborate inputs authored = some source :=
  Koto.GraphAdmission.source_exact lexical
#print axioms original
`)
	if control {
		b.WriteString(`theorem frame_source : Koto.Delimited.fromFrames inputs control = some source :=
  Koto.Delimited.source_exact control_ok original
#print axioms frame_source
`)
	}
}

func writeLexicalPaths(b *strings.Builder) {
	// Four successive branch choices divide a cold kernel check into at most
	// sixteen exhaustive obligations. Every leaf checks both arms thereafter.
	var paths func(int, []string)
	paths = func(id int, choices []string) {
		bits := "[" + strings.Join(choices, ", ") + "]"
		if len(choices) < 4 {
			paths(2*id, append(choices, "true"))
			paths(2*id+1, append(choices, "false"))
		}
		fmt.Fprintf(b, "private theorem path%d : Koto.GraphAdmission.paths inputs authored %s = true := ", id, bits)
		if len(choices) == 4 {
			b.WriteString("by decide +kernel\n")
		} else {
			fmt.Fprintf(b, "Koto.GraphAdmission.merge_paths (bits := %s) path%d path%d\n", bits, 2*id, 2*id+1)
		}
	}
	paths(1, nil)
	b.WriteString(`theorem lexical : (Koto.JoinSelection.elaborate inputs authored).isSome = true :=
  Koto.GraphAdmission.lexical_from_paths (by decide) (by decide +kernel) path1
`)
}

// Each leaf of the bounded lookup is the value at one address. This gives
// the proof kernel logarithmic lookup while the wire image retains its
// ordinary instruction order.
func writeLookup(b *strings.Builder, start, end int, leaf func(int)) {
	if end-start == 1 {
		leaf(start)
		return
	}
	mid := start + (end-start)/2
	fmt.Fprintf(b, "(if i < %d then ", mid)
	writeLookup(b, start, mid, leaf)
	b.WriteString(" else ")
	writeLookup(b, mid, end, leaf)
	b.WriteByte(')')
}

func writeIndexedTable(b *strings.Builder, p Program, code []Instruction) {
	if len(code) == 0 {
		b.WriteString(`def count : Nat := 0
def target : Code := []
def fetch (_ : Nat) : Option Koto.Branch.Instruction := none
theorem fetch_eq (i : Nat) : fetch i = target[i]? := by simp [fetch,target]
def parent (_ : Nat) : Nat := 0
def rank (_ : Nat) : Nat := 0
`)
		return
	}
	fmt.Fprintf(b, "def count : Nat := %d\ndef read (i : Nat) : Koto.Branch.Instruction := ", len(code))
	writeLookup(b, 0, len(code), func(i int) { p.writeLeanInstruction(b, code[i]) })
	b.WriteString(`
def target : Code := (List.range count).map read
def fetch (i : Nat) := if i < count then some (read i) else none
theorem fetch_eq (i : Nat) : fetch i = target[i]? := by
  by_cases h : i < count <;> simp [fetch,target,h]
`)
	parents := make([]int, len(code))
	ranks := make([]int, len(code))
	todo := []int{0}
	visit := func(from, to int) {
		if to > 0 && to < len(code) && ranks[to] == 0 {
			parents[to], ranks[to] = from, ranks[from]+1
			todo = append(todo, to)
		}
	}
	for at := 0; at < len(todo); at++ {
		i := todo[at]
		if code[i].Kind != "return" {
			visit(i, code[i].Next)
		}
		if code[i].Kind == "receive" {
			visit(i, code[i].No)
		}
	}
	b.WriteString("def parent (i : Nat) : Nat := ")
	writeLookup(b, 0, len(code), func(i int) { fmt.Fprint(b, parents[i]) })
	b.WriteString("\ndef rank (i : Nat) : Nat := ")
	writeLookup(b, 0, len(code), func(i int) { fmt.Fprint(b, ranks[i]) })
	b.WriteByte('\n')
}

const indexedAdmission = `theorem source_accepted : Koto.Surface.check source reserved initial = some expected := by decide +kernel
theorem specialized : Koto.Surface.specialize source [] = some program :=
  Koto.%s
theorem accepted : check program initial = some expected :=
  Koto.Surface.checked_specializes source_accepted specialized
theorem represented : matchCode target 0 program = true := by
  rw [← Koto.GraphAdmission.checkAt_eq target program fetch_eq]
  decide +kernel
theorem covered : Koto.EndpointImage.covers target program = true :=
  Koto.GraphAdmission.coverage (matchCode_sound represented) fetch_eq (parent := parent) (rank := rank) (by
    simp only [target,List.length_map,List.length_range]
    decide +kernel)
`
