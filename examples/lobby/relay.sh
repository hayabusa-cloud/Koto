#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu

export GOWORK=off
timeout=${KOTO_PROOF_TIMEOUT:-20m}
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
echo "Table graphs, machines and call histories in $work"
if [ -n "${KOTO_BIN:-}" ]; then
    koto=$(realpath "$KOTO_BIN")
else
    koto=$work/koto
    (cd "$src/../.." && go build -buildvcs=false -o "$koto" ./cmd/koto)
fi
cp -R "$src" "$work/lobby"
cd "$work/lobby"

# Compare both forms with the same Go host, binding and machine name.
for form in role relay; do
    "$koto" ir -timeout "$timeout" -o "table/$form.kir" "table/$form.koto"
    "$koto" compile -timeout "$timeout" -binding table/host.json -host table \
        -o table/role_koto.go "table/$form.kir"
    cp table/role_koto.go "$work/$form.go"
done
cmp "$work/role.go" "$work/relay.go"
"$koto" relocate -timeout "$timeout" -o "$work/resume.json" table/role.kir table/relay.kir
"$koto" relocate -timeout "$timeout" -o "$work/reverse.json" table/relay.kir table/role.kir
cmp "$work/resume.json" "$work/reverse.json"

# Each table runs the exact image named in the checked room.
go build -buildvcs=false -race -tags=koto_sess -mod=vendor -o "$work/play" .
for room in inferred unanimous; do
    manifest=$room-installed.json
    sed 's@"table/role\.koto"@"table/relay.kir"@g' "$room.json" > "$manifest"
    "$koto" link -timeout "$timeout" "$manifest" > "$work/$room-link.json"
    "$work/play" -transport sess -network "$manifest" -expect "$work/$room-link.json" \
        -rooms 32 -handoff=true -lose-reply -record-calls "$work/$room-calls.json"
    "$koto" link -timeout "$timeout" -calls "$work/$room-calls.json" "$manifest"
done
