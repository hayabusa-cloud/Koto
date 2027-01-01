#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
cd "$here"
root=$(cd ../.. && pwd)
export GOWORK=off
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp go.mod go.sum testdata/award/*.koto testdata/award/tree.json testdata/award/Tree.lean \
    testdata/award/Schedule.lean testdata/award/Placement.lean testdata/award/Select.lean testdata/award/tree.mjs "$work/"
if [ -d vendor ]; then cp -R vendor "$work/"; fi

(cd "$root" && lake build Proof)
pin=$(cat "$root/lean-toolchain")
lib=$(cd "$root" && lake env printenv LEAN_PATH)
cd "$work"
LEAN_PATH="$lib" elan run "$pin" lean -DwarningAsError=true -o Schedule.olean Schedule.lean
LEAN_PATH="$work:$lib" elan run "$pin" lean -DwarningAsError=true -o Placement.olean Placement.lean
for provider in framed stream; do
    mkdir "$provider"
    for role in table north south ada bo; do
        koto link -protocol -timeout 15m -role "$role" -transport "$provider" -o "$provider/$role.go" tree.json
        go build -o "$provider/$role" "$provider/$role.go"
    done
    cp "$provider/table.go.proof.lean" Lineup.lean
    LEAN_PATH="$work:$lib" elan run "$pin" lean -DwarningAsError=true -o Lineup.olean --run Lineup.lean "$provider/table.go" tree.json
    LEAN_PATH="$work:$lib" elan run "$pin" lean -DwarningAsError=true Tree.lean
    (cd "$provider" && LEAN_PATH="$work:$lib" GOMAXPROCS=1 node ../tree.mjs "$provider" "${1:-64}" "$pin")
done
