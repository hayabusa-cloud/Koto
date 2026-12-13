#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu

export GOWORK=off
proof_timeout=${KOTO_PROOF_TIMEOUT:-20m}
source_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
echo "Pair decisions and machines: $work"
if [ -n "${KOTO_BIN:-}" ]; then
    koto=$(realpath "$KOTO_BIN")
else
    koto=$work/koto
    (cd "$source_dir/../.." && go build -o "$koto" ./cmd/koto)
fi
cp -R "$source_dir" "$work/lobby"
cd "$work/lobby"

sed 's/"machine": "Role"/"machine": "Approved"/' referee/host.json > referee/approved.json
"$koto" compile -timeout "$proof_timeout" -binding referee/host.json -host referee -o referee/role_koto.go referee/pairs.koto
"$koto" compile -timeout "$proof_timeout" -binding referee/approved.json -host referee -o referee/approved.go referee/approved.koto
"$koto" link -timeout "$proof_timeout" pairs.json > pairs-link.json
"$koto" link -timeout "$proof_timeout" -replace referee/change.json pairs.json > branches.json

cp testdata/pairs_test.go .
go test -tags=koto_sess -mod=vendor -race -count=1 -timeout 4m -v -run '^TestPairDecisions$' .
