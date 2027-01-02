#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
proof=''
if [ "$#" -ne 0 ]; then
    if [ "$#" -ne 2 ] || [ "$1" != --proof ] || [ -z "$2" ]; then
        echo 'usage: sh prize.sh [--proof new-directory]' >&2
        exit 2
    fi
    mkdir -- "$2"
    proof=$(CDPATH= cd -- "$2" && pwd -P)
fi
cd "$(dirname "$0")"
root=$PWD
export GOWORK=off
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp go.mod go.sum host.go send_koto.go export_test.go send_test.go owner_test.go routes_test.go \
    ../prize/*.koto testdata/prize/*.go "$work/"
if [ -d vendor ]; then cp -R vendor "$work/"; fi
cd "$work"

relocate() {
    koto relocate -timeout 15m -against north.koto -o to-"$2".json "$1".koto "$2".koto
}
relocate north south
relocate south north
for rule in North South; do
    cat > "$rule.json" <<JSON
{
  "package": "framed", "host": "Room", "machine": "$rule",
  "methods": {"recv.bool": "ReceiveBool", "send.bool": "SendBool"}
}
JSON
done
compile() {
    koto compile -timeout 15m -against north.koto -binding "$1.json" -host . -o "$2.go" "$2.koto"
}
compile North north
compile South south
# Include the other generated machine in both host reports.
compile North north
check() {
    koto check -timeout 15m -against north.koto -binding "$1.json" -host . -target "$2.go" "$2.koto"
    koto relocate -timeout 15m -against north.koto -check -host-report "$2.go.json" \
        -o to-"$3".json "$2.koto" "$3.koto"
}
check North north south
check South south north
mkdir observed
cp "$root/testdata/physical/trace/recorder.go" observed/
if [ ! -d vendor ]; then go mod vendor; fi
go run "$root/testdata/physical/instrument.go" > overlay.json
go test -race -count=1 -overlay=overlay.json -timeout 90s -run '^TestPrize$' -v .

# Replay the interleaved service and owner calls against the generated
# graphs that produced the installed forward table.
pin=$(cat "$root/../../lean-toolchain")
(cd "$root/../.." && elan run "$pin" lake build Proof.ServiceChange Proof.RoleText Proof.RoleMinimum Proof.KernelEntry)
lib=$(cd "$root/../.." && elan run "$pin" lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$lib"
cp "$root/flow.lean" Flow.lean
cp "$root/loans.lean" Loans.lean
elan run "$pin" lean -DwarningAsError=true -o Flow.olean Flow.lean
elan run "$pin" lean -DwarningAsError=true -o Loans.olean Loans.lean
{
    echo 'import Loans'
    cat to-south.json.proof.lean "$root/testdata/prize/check.lean" prize.events "$root/testdata/prize/replay.lean"
} > Prize.lean
elan run "$pin" lean -DwarningAsError=true -o Prize.olean Prize.lean
if [ -n "$proof" ]; then
    elan run "$pin" leanexport Prize -- Prize.recorded Prize.handoff Prize.rejected \
        Prize.reordered Prize.prefix_agreement Prize.joint Prize.simultaneous \
        Koto.Role.ServiceChange.domain \
        Koto.Role.ServiceChange.progress Koto.Role.ServiceChange.soundness > Prize.export
    cp Prize.export Prize.lean Flow.lean Loans.lean prize.events north.koto south.koto \
        to-north.json to-south.json to-north.json.proof.lean to-south.json.proof.lean "$proof/"
    printf 'Independent prize proof: %s/Prize.export\n' "$proof"
fi
