#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
cd "$(dirname "$0")"
export GOWORK=off
work=$(mktemp -d)
printf 'Transfer evidence: %s\n' "$work"
mkdir "$work/player" "$work/observed" "$work/award" "$work/round"
cp go.mod go.sum flow.lean loans.lean "$work/"
cp testdata/physical/player_test.go "$work/player/"
cp testdata/physical/table_test.go "$work/award/"
cp testdata/award/round.json testdata/award/table.koto testdata/award/player.koto testdata/award/guest.koto "$work/round/"
cp testdata/physical/trace/recorder.go "$work/observed/"
cp testdata/physical/instrument.go testdata/physical/charges.lean testdata/physical/routes.lean \
    testdata/physical/check.lean testdata/physical/overlap.lean "$work/"
cp ../ports/pair.json ../ports/player.koto ../ports/court.koto "$work/"
if [ -d vendor ]; then cp -R vendor "$work/"; fi
pin=$(cat ../../lean-toolchain)
(cd ../.. && elan run "$pin" lake build Proof)
lib=$(cd ../.. && elan run "$pin" lake env printenv LEAN_PATH)
cd "$work"
elan run "$pin" lean -DwarningAsError=true -o Flow.olean flow.lean
LEAN_PATH="$work:$lib" elan run "$pin" lean -DwarningAsError=true -o Loans.olean loans.lean
for provider in framed stream; do
    koto link -timeout 15m -protocol -role player -transport "$provider" -package player -o player/player.go pair.json
    koto link -timeout 15m -protocol -role court -transport "$provider" -o court.go pair.json
    koto link -timeout 15m -protocol -role table -transport "$provider" -package award -o award/table.go round/round.json
    if [ ! -d vendor ]; then go mod vendor; fi
    go build -o court court.go
    go run instrument.go > overlay.json
    go test -race -overlay=overlay.json -count=1 -timeout 60s -v ./player ./award
    header=0
    if [ "$provider" = framed ]; then header=1; fi
    {
        echo 'import Loans'
        cat player/player.go.proof.lean
        echo 'open Koto.Framed.Flow (Trace)'
        echo "def header : Nat := $header"
        cat charges.lean routes.lean
        cat player/transfer.events player/stop.events player/lateStop.events
        cat check.lean
    } > "$provider.lean"
    LEAN_PATH="$work:$lib" elan run "$pin" lean -DwarningAsError=true --run "$provider.lean" player/player.go pair.json
    {
        echo 'import Loans'
        cat award/table.go.proof.lean
        echo 'open Koto.Framed.Flow (Trace Lane)'
        echo "def header : Nat := $header"
        cat charges.lean routes.lean
        cat award/drain.events award/cancel.events award/mixed.events award/retryStop.events
        cat overlap.lean
    } > "$provider-table.lean"
    LEAN_PATH="$work:$lib" elan run "$pin" lean -DwarningAsError=true --run "$provider-table.lean" award/table.go round/round.json
done
