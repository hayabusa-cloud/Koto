#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
export GOWORK=off
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
lobby="$here/../lobby"
work=$(mktemp -d)
timeout=${KOTO_PROOF_TIMEOUT:-30m}
echo "Gallery decisions, generated hosts and polls in $work"
cp -R "$lobby/vendor" "$lobby/wire" "$work/"
cp "$lobby/go.mod" "$lobby/go.sum" "$lobby/session.go" "$here/testdata/gallery_test.go" "$work/"
mkdir "$work/ready"
cp "$lobby/ready/host.go" "$work/ready/"
cd "$work"
for name in preview withdraw open; do
    koto link -timeout "$timeout" -discover "$here/$name.json" "$here/pair.json" > "$name.json"
done
cp "$here/handoff.json" batch.json
koto link -timeout "$timeout" -discover batch.json "$here/pair.json" > handoff.json
for name in Visitor Guide; do
    role=$(printf '%s' "$name" | tr '[:upper:]' '[:lower:]')
    sed "s/\"Role\"/\"$name\"/" "$lobby/ready/host.json" > "$role.json"
    koto compile -timeout "$timeout" -binding "$role.json" -host ready -o "ready/$role.go" "$here/$role.koto"
done
go test -mod=vendor -tags koto_sess -race -count=1 -timeout 120s -v .
koto link -timeout "$timeout" -discover batch.json -applied applied.json "$here/pair.json" > replay.json
koto link -timeout "$timeout" -calls calls.json "$here/pair.json"
