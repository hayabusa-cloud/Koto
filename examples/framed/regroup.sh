#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
export GOWORK=off
saved=
if [ "$#" -ne 0 ]; then
    if [ "$#" -ne 2 ] || [ "$1" != --replay ]; then
        echo "usage: sh $0 [--replay EVIDENCE]" >&2
        exit 2
    fi
    saved=$(CDPATH= cd -- "$2" && pwd -P)
fi
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
cd "$here"
work=$(mktemp -d)
if [ -n "$saved" ]; then
    trap 'rm -rf "$work"' EXIT
else
    printf 'Regrouping evidence: %s\n' "$work"
    mkdir "$work/award" "$work/observed"
    cp go.mod go.sum testdata/award/regroup.mjs "$work/"
    cp testdata/physical/regroup_test.go "$work/award/"
    cp testdata/physical/trace/recorder.go "$work/observed/"
    if [ -d vendor ]; then cp -R vendor "$work/"; fi
fi
cp flow.lean testdata/award/*.koto testdata/award/tree.json \
    testdata/award/Schedule.lean testdata/award/Placement.lean testdata/award/Tree.lean \
    testdata/award/Regroup.lean testdata/award/Rendezvous.lean testdata/award/Progress.lean \
    testdata/award/Continuation.lean testdata/award/CheckCut.lean testdata/physical/LiveProgress.lean \
    testdata/physical/charges.lean testdata/physical/routes.lean testdata/physical/Live.lean "$work/"

PIN=$(cat ../../lean-toolchain)
export PIN
(cd ../.. && elan run "$PIN" lake build Proof)
lib=$(cd ../.. && elan run "$PIN" lake env printenv LEAN_PATH)
cd "$work"
export LEAN_PATH="$work:$lib"
evidence=${saved:-$work}
checkLean() { elan run "$PIN" lean -DwarningAsError=true "$@"; }

# Replay compares each saved target and proof with a fresh projection.
project() {
    target=$1
    shift
    if [ -n "$saved" ]; then
        set -- -check "$@"
    fi
    koto link -protocol -timeout 15m -o "$evidence/$target" "$@" tree.json
}

if [ -z "$saved" ]; then
    koto link -protocol -timeout 15m tree.json > schedule.json
fi
project north.ts -role north
for role in south ada bo; do
    project "$role.wasm" -role "$role"
done
checkLean -o Flow.olean flow.lean
for unit in Schedule Placement Regroup Rendezvous Progress; do
    checkLean -o "$unit.olean" "$unit.lean"
done

for provider in framed stream; do
    project "$provider.go" -role table -transport "$provider" -package award
    if [ -z "$saved" ]; then
        cp "$provider.go" award/table.go
        if [ ! -d vendor ]; then go mod vendor; fi
        go run "$here/testdata/physical/instrument.go" > overlay.json
        PROVIDER="$provider" go test -race -count=1 -timeout 120s -overlay=overlay.json -v ./award
        cp award/live.events "$provider.events"
        cp cuts.json "$provider.json"
        cp outcomes.json "$provider-outcomes.json"
    fi

    # The logical roles agree, but each Lineup embeds its own Go bytes.
    mkdir "$provider"
    cp "$evidence/$provider.go.proof.lean" "$provider/Lineup.lean"
    (cd "$provider" && checkLean -o Lineup.olean Lineup.lean)
    for unit in Tree Continuation; do
        LEAN_PATH="$work/$provider:$work:$lib" checkLean -o "$provider/$unit.olean" "$unit.lean"
    done
done

# Check both rounds after both lineups exist, using only their own imports.
for provider in framed stream; do
    checkLean --run CheckCut.lean "$evidence/$provider.json" "$evidence/$provider-outcomes.json" \
        "$provider.summary" > "$provider.cut"
    read -r scope < "$provider.summary"
    case "$scope" in
        phases) phases=LiveProgress.lean ;;
        waiting)
            test -n "$saved" || exit 1
            phases=/dev/null
            ;;
        *) exit 1 ;;
    esac
    header=0
    if [ "$provider" = framed ]; then header=1; fi
    {
        echo 'import Continuation'
        echo 'import Progress'
        echo 'import Flow'
        echo 'set_option maxRecDepth 16384'
        echo 'set_option maxHeartbeats 8000000'
        echo 'open Koto.Framed.Flow (Trace Lane)'
        echo "def header : Nat := $header"
        cat charges.lean routes.lean "$evidence/$provider.events"
        echo 'open Koto.Port.Tournament.Regroup (Cut Network Hop Positions)'
        cat "$provider.cut" Live.lean "$phases"
    } > "$provider-live.lean"
    LEAN_PATH="$work/$provider:$work:$lib" checkLean --run "$provider-live.lean" "$evidence/$provider.go" tree.json
done

for provider in framed stream; do
    printf '%s: verified table, routes, replies and settlement\n' "$provider"
    sed '1d' "$provider.summary"
done
