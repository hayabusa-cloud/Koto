#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu

export GOWORK=off
proof_timeout=${KOTO_PROOF_TIMEOUT:-15m}
lobby=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$lobby/../.." && pwd)
work=$(mktemp -d)
echo "Ballot certificates and compiled roles are in $work"
cd "$root"
if [ -n "${KOTO_BIN:-}" ]; then
    koto=$(realpath "$KOTO_BIN")
else
    koto=$work/koto
    go build -o "$koto" ./cmd/koto
fi
ring=$lobby/testdata/ballots
"$koto" link -timeout "$proof_timeout" -fifo "$ring/ring.json" > "$work/ring.json"
"$koto" link -timeout "$proof_timeout" -fifo -emit-lean "$ring/ring.json" > "$work/Ballots.lean"
"$koto" link -timeout "$proof_timeout" -placements "$ring/ring.json" > "$work/placements.json"
"$koto" link -timeout "$proof_timeout" -placements -emit-lean "$ring/ring.json" > "$work/Placements.lean"
for cut in blocked published resize; do
    "$koto" link -timeout "$proof_timeout" -resize "$ring/$cut.json" "$ring/ring.json" > "$work/$cut.json"
done
"$koto" link -timeout "$proof_timeout" -resize "$ring/resize.json" -emit-lean "$ring/ring.json" > "$work/Ballot.lean"

pin=$(cat lean-toolchain)
elan run "$pin" lake build Proof
libraries=$(elan run "$pin" lake env printenv LEAN_PATH)
cd "$work"
export LEAN_PATH="$work:$libraries"
elan run "$pin" lean -DwarningAsError=true -o Ballots.olean Ballots.lean
cp "$ring/placement.lean" Placement.lean
elan run "$pin" lean -DwarningAsError=true Placement.lean
elan run "$pin" lean -DwarningAsError=true -o Placements.olean Placements.lean
elan run "$pin" lean -DwarningAsError=true "$ring/cost.lean"
elan run "$pin" lean -DwarningAsError=true "$ring/transfer.lean"
elan run "$pin" lean -DwarningAsError=true -o Ballot.olean Ballot.lean
for module in Alphabet Lanes Layouts BallotSizes; do
    cp "$ring/reports/$module.lean" .
    elan run "$pin" lean -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cp -R "$lobby" "$work/native"
cd "$work/native/testdata/ballots"
for role in home away; do
    "$koto" compile -timeout "$proof_timeout" -binding "$role/host.json" -host "$role" \
        -o "$role/role_koto.go" "$role/role.koto"
done
go build -buildvcs=false -mod=vendor -race -o "$work/ballots" .
"$work/ballots" -expect "$work/ring.json" -placements "$work/placements.json" \
    -blocked-cut "$work/blocked.json" -published-cut "$work/published.json" \
    -report-cut "$work/resize.json" -rooms 32
