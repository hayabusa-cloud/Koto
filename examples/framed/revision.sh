#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
cd "$(dirname "$0")"
export GOWORK=off
timeout=${KOTO_PROOF_TIMEOUT:-15m}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp go.mod go.sum host.go host.json send.koto export_test.go send_test.go owner_test.go testdata/revision/sender.kir "$work/"
if [ -d vendor ]; then
    cp -R vendor "$work/"
fi
src=$PWD
cd "$work"
sed 's/"machine": "Send"/"machine": "Revised"/' host.json > revised.json
koto ir -timeout "$timeout" -o original.kir send.koto
koto ir -timeout "$timeout" -o revised.kir sender.kir
koto ir -timeout "$timeout" -check -o revised.kir send.koto

tables() {
    koto relocate -timeout "$timeout" "$@" -o forward.json original.kir revised.kir
    koto relocate -timeout "$timeout" "$@" -o back.json revised.kir original.kir
}
tables
koto compile -timeout "$timeout" -binding host.json -host . -o send.go original.kir
cp "$src"/testdata/revision/*.go .
koto compile -timeout "$timeout" -binding revised.json -host . -o revised.go revised.kir
tables -check -host-report revised.go.json
go test -race -count=1 -timeout 120s -run '^TestFramedRevision$' -v .
