#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
cd "$(dirname "$0")/../../.."
export GOWORK=off
gate=examples/framed/gate
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
timeout=${KOTO_PROOF_TIMEOUT:-30m}

# Check the exact graph and Go binding before importing the certificate.
koto check -timeout "$timeout" -target "$gate/gate_koto.go" "$gate/gate.koto"
koto compile -timeout "$timeout" -against "$gate/gate.koto" -o "$work/revised.ts" "$gate/revised.koto"
# The original gate has offered a denial and still owes the player a key.
koto relocate -timeout "$timeout" -pc 3 -o "$work/pending.lean" "$gate/gate.koto" "$gate/revised.koto"
lake build Proof.EndpointGo Proof.RoleMinimum Proof.EndpointReceipt
cp "$gate/gate_koto.go.proof.lean" "$work/GateProgram.lean"
cp "$gate/turn.lean" "$work/GateClient.lean"
cp "$work/revised.ts.proof.lean" "$work/GateRevision.lean"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
for name in GateProgram GateClient GateRevision; do
  lake env lean -DwarningAsError=true --root="$work" -o "$work/$name.olean" "$work/$name.lean"
done
lake env lean -DwarningAsError=true "$gate/revision.lean"
