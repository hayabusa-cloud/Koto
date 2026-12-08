#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu

export GOWORK=off
lobby=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$lobby/../.." && pwd)
work=$(mktemp -d)
echo "Room certificates and independently replayable proofs are in $work"
cd "$root"
if [ -n "${KOTO_BIN:-}" ]; then
    koto=$(realpath "$KOTO_BIN")
else
    koto=$work/koto
    go build -o "$koto" ./cmd/koto
fi

"$koto" ir -timeout 8m -o "$work/referee.kir" "$lobby/testdata/revision/referee.kir"
"$koto" link -timeout 8m -emit-lean "$lobby/unanimous.json" > "$work/unanimous.lean"
"$koto" link -timeout 8m -emit-lean "$lobby/split.json" > "$work/split.lean"

pin=$(cat lean-toolchain)
elan run "$pin" lake build Proof
libraries=$(elan run "$pin" lake env printenv LEAN_PATH)
cd "$work"
export LEAN_PATH="$work:$libraries"
cp referee.kir.proof.lean Candidate.lean
sed 's/Koto\.LinkCertificate/Koto.AllReady/g' unanimous.lean > AllReady.lean
sed 's/Koto\.LinkCertificate/Koto.OneAway/g' split.lean > OneAway.lean
cp "$lobby/testdata/revision/schedules.lean" Schedules.lean
for name in Candidate AllReady OneAway; do
    elan run "$pin" lean -DwarningAsError=true -o "$name.olean" "$name.lean"
done
elan run "$pin" lean -DwarningAsError=true Schedules.lean

# Exercise the same candidate from entry. Both referees receive the same first
# vote in these rooms. The application checks the outcome at every role.
cp -R "$lobby" "$work/native"
cd "$work/native"
go build -buildvcs=false -mod=vendor -race -o "$work/original-room" .
for network in unanimous split; do
    "$work/original-room" -transport pipe -network "$network.json" -rooms 32 -handoff=true
done
"$koto" compile -timeout 8m -binding referee/host.json -host referee \
    -o referee/role_koto.go "$work/referee.kir"
go build -buildvcs=false -mod=vendor -race -o "$work/revised-room" .
"$work/revised-room" -transport pipe -network unanimous.json -rooms 32 -handoff=true
if "$work/revised-room" -transport pipe -network split.json > "$work/rejection.log" 2>&1; then
    echo "The revised referee accepted the split room" >&2
    exit 1
fi
cat "$work/rejection.log"
grep -Fq 'decision true, expected false' "$work/rejection.log"
