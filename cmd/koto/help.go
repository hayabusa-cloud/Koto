// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"bufio"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"
)

// Each line is one invocation, shared by the overview and the command's help.
const (
	guideUsage  = "koto guide"
	doctorUsage = "koto doctor [-json] [-timeout duration]"
	formatUsage = `koto fmt [-w | -check] source.koto
koto fmt [-check] -`
	inferUsage = "koto infer [flags] 'expression'"
	checkUsage = `koto check [-json] [flags] source.koto | endpoint.kir | -
koto check -target file [flags] source.koto | program.kir | -`
	compileUsage = `koto compile [-target go|cpp|cs|ts|wasm] [-o file] [flags] source.koto | program.kir | -
koto compile -binding host.json -host directory [-o file] [flags] source.koto | endpoint.kir | -
koto compile [-block stem|period] [-fuel n] -o file utility.kir
koto compile -block round|resume [-from old.kir] -o file utility.kir
koto compile -block resume -routes policy.json -o file utility.kir
koto compile [-block stem|period|round] -bind module.wasm -o bindings.json utility.kir
koto compile -block resume -bind module.wasm [-phase n | -routes policy.json] -o bindings.json utility.kir`
	linkUsage = `koto link [flags] network.json
koto link -protocol -role NAME -o target [-check] network.json
koto link -protocol -role NAME [-transport framed|stream] [-package NAME] -o role.go [-check] network.json
koto link -repeat -role NAME -transport framed|stream -package NAME [-record-bytes N] -o role.go [-check] network.json`
	endpointInput   = "source.koto | endpoint.kir | -"
	irUsage         = "koto ir [-compact] [-check] -o endpoint.kir [flags] " + endpointInput
	specializeUsage = `koto specialize [-check] [-prefix|-cycle|-profile|-budget] [-fuel n] -o result.json program.kir | -
koto specialize [-check] -growth [-from old.kir|-routes policy.json [-from-routes old.json]] -o result.json program.kir | -`
	refineUsage = `koto refine -o proof.lean iox|http2|websocket|quic|quic-varint-decode|quic-byte-field source.go
koto refine -o proof.lean websocket-text receiver.go [declarations.go ...]
koto refine -o proof.lean quic-vote|quic-vote-end vote_end.go vote.go
koto refine -o proof.lean urex stream_backend.go cqe_extended_unix.go cqe_flags_unix.go io_uring_linux.go [backend.go]
koto refine -layout ranges.json -o proof.lean issuer original.go [revised.go ...]`
	traceUsage    = "koto trace -events trace.json [flags] " + endpointInput
	relocateUsage = `koto relocate [-check [-host-report target.go.json]] [-via ENDPOINT ... | -history | -against SERVICE.koto] -o resume.json OLD NEW
koto relocate [-check] [-against SERVICE.koto] -pc address -o change.lean OLD NEW`
	handoffUsage = "koto handoff [-proof path.lean] [-monitor path.go] [-timeout duration] handoff.json"
	helpUsage    = "koto help [command]"
)

// The caller reports parse errors on stderr and writes requested help to stdout.
func commandFlags(name string) *flag.FlagSet {
	flags := flag.NewFlagSet(name, flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	return flags
}

// PrintDefaults does not return an error. Flush reports failures from both
// the usage text and the flag descriptions, including earlier writes.
func printHelp(flags *flag.FlagSet, usage, description string) error {
	out := bufio.NewWriter(os.Stdout)
	fmt.Fprintln(out, "Usage:", strings.ReplaceAll(usage, "\n", "\n       "))
	fmt.Fprintf(out, "\n%s\n\nFlags:\n", description)
	flags.SetOutput(out)
	flags.PrintDefaults()
	return out.Flush()
}

func printEndpointHelp(flags *flag.FlagSet) error {
	var usage, description string
	switch flags.Name() {
	case "check":
		usage = checkUsage
		description = `Check types, transfers, reductions and laws with Lean. Use -json for a
structured report. Use -against to keep a reference service's laws across an edit.
A source check only parses a trailing Go block.

To recheck saved code, pass its filename to -target and repeat the host or
utility flags used at compilation. Koto compares the code and proof with
a fresh build in memory and leaves the files unchanged.`
	case "compile":
		usage = compileUsage
		description = `Check the program and generate code with a Lean proof. Use -target to choose
a language or -o to infer it from a filename such as player.ts. Go is the
default. Standard input requires -o.

For Go, a trailing Go block selects host.json beside the source. Use -binding
and -host to select a host explicitly or -portable to omit the host.
Use -against to include a reference service's laws in the proof.`
	case "ir":
		usage = irUsage
		description = `Export a checked endpoint graph and its Lean proof. Use -check to verify the pair.
For a recurring role, -compact shares addresses with identical future observations.
Use the same .kir path for input and output to write only the proof of an unchanged image.`
	case "trace":
		usage = traceUsage
		description = `Check a reported execution and its resource loans with Lean.
For a recurring role, supply a finite prefix across any number of turns.

For a finite endpoint, use -edit body.koto to check the remaining statements
from the recorded position through the return. Omit resource and session
declarations. With cutover and max_noncommitting in the history, use
-retry-policy policy.json to check the next worker's retry budget.

Read edit.accepted for the code and retry_policy.fits for the policy.
Either can be false even when the command succeeds.`
	}
	if flags.Name() == "compile" || flags.Name() == "check" {
		description += `

For a recurring role, -max-silent n limits consecutive internal reductions,
including startup. If the limit is too low, Koto shows a first-turn example.`
	}
	return printHelp(flags, usage, description+"\n\nUse '-' to read the program from standard input.")
}

func printRootHelp() error {
	out := bufio.NewWriter(os.Stdout)
	fmt.Fprintln(out, `Koto checks multiplayer protocols and compiles endpoints for servers and clients.

Start with referee.koto from 'koto guide'.

  koto check referee.koto
  koto compile -target go referee.koto
  koto check -target referee_koto.go referee.koto

With 'compile -target', choose a language. Go is the default.
With 'check -target', name the generated file to verify it and its proof.
Use 'koto help <command>' for flags.

Get started:
  guide       Print a worked example and Go runtime setup.
  doctor      Check the installed Go, Lean and Lake tools without building proofs.

Work with one endpoint:
  fmt         Format source and preserve comments. Works without Lean.
  infer       Infer a principal type scheme for a closed constructor expression.
  check       Check an endpoint, its laws or a saved artifact.
  compile     Generate Go, C++17, C#, TypeScript or WebAssembly with a proof.

Compose and deploy:
  link        Connect participants and generate code for a chosen role.
  ir          Export or recheck a portable instruction graph and its Lean proof.
  specialize  Simplify a utility, check its budget or derive a role schedule.
  refine      Check a supported Go operation against its protocol or host contract.

Inspect a running system:
  trace       Check a reported execution prefix and its resource loans.
  relocate    Check one resume address or derive a table of safe replacements.
  handoff     Derive a minimum message from the protocol views retained by workers.

Usage:`)
	for _, forms := range []string{
		guideUsage, doctorUsage, formatUsage, inferUsage, checkUsage, compileUsage,
		linkUsage, irUsage, specializeUsage, refineUsage,
		traceUsage, relocateUsage, handoffUsage, helpUsage,
	} {
		fmt.Fprintln(out, "  "+strings.ReplaceAll(forms, "\n", "\n  "))
	}
	fmt.Fprintln(out, `
Put flags before file paths. Use '-' for one endpoint on standard input.
OLD and NEW can each be a .koto source or a .kir image.

Link one round by default. Use -protocol for named protocol roles or -repeat
for recurring roles. Use 'koto help link' for queues, discovery and live changes.`)
	return out.Flush()
}
