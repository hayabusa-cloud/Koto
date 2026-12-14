#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
cd "$(dirname "$0")"
root=$(cd ../.. && pwd -P)
export GOWORK=off
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp testdata/table.go player.koto court.koto "$work/"
go -C "$work" mod init example.org/courts
go -C "$work" mod edit -require code.hybscloud.com/koto@v0.0.0 -replace "code.hybscloud.com/koto=$root"
for role in player court; do
    koto compile -timeout 15m -binding "$role.json" -host "$work" -o "$work/$role.go" "$role.koto"
done
cp testdata/match_test.go "$work/"
go -C "$work" test -race -count=1 -timeout 60m -run '^TestMatch$' -v .

# Check the loan rule against the actual histories before the first round.
koto link -protocol -timeout 15m -calls "$work/early.json" -emit-lean "$work/match.json" > "$work/Early.lean"
cd "$root"
lake build Proof
lake env lean -DwarningAsError=true -R examples/ports -o "$work/settlement.olean" examples/ports/settlement.lean
lake env lean -DwarningAsError=true -R "$work" -o "$work/Early.olean" "$work/Early.lean"
LEAN_PATH="$work" lake env lean -DwarningAsError=true examples/ports/testdata/Loans.lean
