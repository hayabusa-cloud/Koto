// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

package main

import (
	"bufio"
	"flag"
	"fmt"
	"os"
)

const (
	endpointInput      = "source.koto | endpoint.kir | -"
	checkUsage         = "koto check [-target file] [-max-silent n] [flags] source.koto | program.kir | -"
	irUsage            = "koto ir [-compact] [-check] -o endpoint.kir [flags] " + endpointInput
	compileUsage       = "koto compile [-target go|cpp|cs|ts|wasm] [-o file] [-binding host.json -host directory] [-max-silent n] [flags] source.koto | program.kir | -"
	traceUsage         = "koto trace -events trace.json [flags] " + endpointInput
	specializeUsage    = "koto specialize [-check] [-prefix|-cycle|-profile|-budget] [-fuel n] -o result.json program.kir | -"
	growthUsage        = "koto specialize [-check] -growth [-from old.kir|-routes policy.json [-from-routes old.json]] -o result.json program.kir | -"
	relocateTableUsage = "koto relocate [-check [-host-report target.go.json]] [-via ENDPOINT ... | -history | -against SERVICE.koto] -o resume.json OLD NEW"
	relocatePCUsage    = "koto relocate [-check] [-against SERVICE.koto] -pc address -o change.lean OLD NEW"
)

// PrintDefaults does not return an error. Flush reports failures from both
// the usage text and the flag descriptions, including earlier writes.
func printHelp(flags *flag.FlagSet, lines ...string) error {
	out := bufio.NewWriter(os.Stdout)
	for _, line := range lines {
		fmt.Fprintln(out, line)
	}
	flags.SetOutput(out)
	flags.PrintDefaults()
	return out.Flush()
}

func endpointHelp(command string) string {
	var usage, description string
	switch command {
	case "check":
		usage = checkUsage
		description = "Check types, transfers, reductions and laws with Lean. Use -against to retain\na service contract when changing its implementation. Use -target to replay\nsaved code and evidence with the same host or utility flags as compile.\nSource checks only parse a trailing Go block."
	case "ir":
		usage = irUsage
		description = "Export a checked endpoint graph and its Lean proof. Use -check to verify the pair.\nFor a recurring role, -compact shares addresses with identical future observations.\nUse the same .kir path for input and output to write only the proof of an unchanged image."
	case "compile":
		usage = compileUsage
		description = "Check before generating code. Use -against to include a reference service's\nlaws in the proof. For Go, a trailing Go block selects host.json beside\nthe source. Use -binding and -host to select a host explicitly or -portable\nto omit the host. Use -o for standard input."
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
	if command == "compile" || command == "check" {
		description += "\nFor a recurring role, -max-silent n limits consecutive internal reductions,\nincluding startup. If the limit is too low, Koto shows a first-turn example."
	}
	return fmt.Sprintf("Usage: %s\n\n%s\nUse '-' to read the endpoint from standard input.\n\nFlags:", usage, description)
}

const rootHelp = `Koto checks multiplayer protocols and compiles endpoints for servers and clients.

  koto check dungeon.koto
  koto compile dungeon.koto

Check evaluates reductions and proves local laws. Compile repeats the checks
and writes Go by default. Use 'koto help <command>' for flags.

Work with one endpoint:
  check       Check an endpoint, its laws or a saved artifact.
  compile     Generate Go, C++17, C#, TypeScript or WebAssembly with a proof.

Build a multiplayer protocol:
  guide       Print a worked example and Go runtime setup.
  doctor      Check the installed Go, Lean and Lake tools without building proofs.
  fmt         Format source and preserve comments. Works without Lean.
  link        Connect participants and inspect their messages and results.
  infer       Infer a principal type scheme for a closed constructor expression.

Work with graphs and host bindings:
  ir          Export or recheck a portable instruction graph and its Lean proof.
  specialize  Simplify a utility, check its budget or derive a role schedule.
  refine      Check a supported Go operation against its protocol or host contract.

Inspect a running system:
  trace       Check a reported execution prefix and its resource loans.
  relocate    Check one resume address or derive a table of safe replacements.
  handoff     Derive a minimum message from the protocol views retained by workers.

Usage:
  koto guide
  koto doctor [-json] [-timeout duration]
  koto fmt [-w | -check] source.koto
  koto fmt [-check] -
  ` + checkUsage + `
  koto link [flags] network.json
  koto link -protocol -role NAME -o target [-check] network.json
  koto link -protocol -role NAME [-transport framed|stream] [-package NAME] -o role.go [-check] network.json
  koto infer [flags] 'expression'
  ` + irUsage + `
  ` + compileUsage + `
  koto compile [-block stem|period|round|resume] [-from old.kir|-routes policy.json] -o file utility.kir
  koto compile [-block name] -bind module.wasm [-phase n|-routes policy.json] -o bindings.json utility.kir
  ` + specializeUsage + `
  ` + growthUsage + `
  koto refine -o proof.lean iox|http2|websocket|quic|quic-varint-decode|quic-byte-field source.go
  koto refine -o proof.lean websocket-text receiver.go [declarations.go ...]
  koto refine -o proof.lean quic-vote|quic-vote-end vote_end.go vote.go
  koto refine -o proof.lean urex stream_backend.go cqe_extended_unix.go cqe_flags_unix.go io_uring_linux.go [backend.go]
  koto refine -layout ranges.json -o proof.lean issuer original.go [revised.go ...]
  ` + traceUsage + `
  ` + relocateTableUsage + `
  ` + relocatePCUsage + `
  koto handoff [-proof path.lean] [-monitor path.go] [-timeout duration] handoff.json
  koto help [command]

Put flags before file paths. Use '-' for one endpoint on standard input.
OLD and NEW can each be a .koto source or a .kir image.

Link one round by default. Use -protocol for named protocol roles or -repeat
for recurring roles. Use 'koto help link' for queues, discovery and live changes.
`
