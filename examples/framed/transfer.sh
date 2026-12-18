#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
cd "$(dirname "$0")"
export GOWORK=off
work=$(mktemp -d)
printf 'Transfer evidence: %s\n' "$work"
mkdir "$work/player" "$work/observed"
cp go.mod go.sum flow.lean "$work/"
cp testdata/physical/player_test.go "$work/player/"
cp testdata/physical/trace/recorder.go "$work/observed/"
cp testdata/physical/instrument.go testdata/physical/check.lean "$work/"
cp ../ports/pair.json ../ports/player.koto ../ports/court.koto "$work/"
if [ -d vendor ]; then cp -R vendor "$work/"; fi
pin=$(cat ../../lean-toolchain)
(cd ../.. && elan run "$pin" lake build Proof)
lib=$(cd ../.. && elan run "$pin" lake env printenv LEAN_PATH)
cd "$work"
elan run "$pin" lean -DwarningAsError=true -o Flow.olean flow.lean
for provider in framed stream; do
    koto link -timeout 15m -protocol -role player -transport "$provider" -package player -o player/player.go pair.json
    koto link -timeout 15m -protocol -role court -transport "$provider" -o court.go pair.json
    if [ ! -d vendor ]; then go mod vendor; fi
    go build -o court court.go
    go run instrument.go > overlay.json
    go test -race -overlay=overlay.json -count=1 -timeout 60s -v ./player
    header=0
    if [ "$provider" = framed ]; then header=1; fi
    {
        echo 'import Flow'
        cat player/player.go.proof.lean
        echo 'open Koto.Framed.Flow (Trace)'
        echo "def header : Nat := $header"
        cat player/transfer.events player/stop.events player/lateStop.events
        cat check.lean
    } > "$provider.lean"
    LEAN_PATH="$work:$lib" elan run "$pin" lean -DwarningAsError=true --run "$provider.lean" player/player.go pair.json
done
