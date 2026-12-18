#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
usage() {
    echo "usage: sh award.sh [--proof new-directory] [zws-source zh3-source | --versions zws-version zh3-version]" >&2
    exit 2
}
proof=''
if [ "${1-}" = --proof ]; then
    [ -n "${2-}" ] || usage
    case $2 in
        /*) proof=$2 ;;
        *) proof=$PWD/$2 ;;
    esac
    shift 2
fi
case $# in
    0) ;;
    2) ws=$(CDPATH= cd -- "$1" && pwd -P); wt=$(CDPATH= cd -- "$2" && pwd -P) ;;
    3) [ "$1" = --versions ] || usage ;;
    *) usage ;;
esac
if [ -n "$proof" ]; then
    mkdir "$proof"
fi
CDPATH= cd -- "$(dirname -- "$0")"
root=$(cd ../.. && pwd)
export GOWORK=off
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp go.mod go.sum host.go send_koto.go export_test.go send_test.go owner_test.go routes_test.go \
    testdata/port/payload.go testdata/award/* "$work/"
if [ "$#" -gt 0 ]; then
    cp testdata/web/*.go "$work/"
elif [ -d vendor ]; then
    cp -R vendor "$work/"
fi
cd "$work"
if [ "$#" -gt 0 ]; then
    if [ "$#" = 2 ]; then
        go mod edit -require=code.hybscloud.com/zws@v0.0.0 -replace="code.hybscloud.com/zws=$ws" \
            -require=code.hybscloud.com/zh3@v0.0.0 -replace="code.hybscloud.com/zh3=$wt"
    else
        go mod edit -require="code.hybscloud.com/zws@$2" -require="code.hybscloud.com/zh3@$3"
    fi
    go mod tidy
    if [ "$#" = 3 ]; then
        go mod verify
        check_version() {
            actual=$(go list -m -f '{{if not .Replace}}{{.Version}}{{end}}' "code.hybscloud.com/$1")
            if [ "$actual" != "$2" ]; then
                echo "expected $1@$2, selected ${actual:-a replacement}" >&2
                exit 1
            fi
        }
        check_version zws "$2"
        check_version zh3 "$3"
    fi
    go list -m -f '{{.Path}} {{if .Replace}}{{.Dir}}{{else}}{{.Version}} {{.Sum}}{{end}}' \
        code.hybscloud.com/urex code.hybscloud.com/zh2 code.hybscloud.com/zqic \
        code.hybscloud.com/zws code.hybscloud.com/zh3
    # Check the operations from the same module graph used by the game.
    ws=$(go list -m -f '{{.Dir}}' code.hybscloud.com/zws)
    h2=$(go list -m -f '{{.Dir}}' code.hybscloud.com/zh2)
    quic=$(go list -m -f '{{.Dir}}' code.hybscloud.com/zqic)
    koto refine -timeout 15m -o http2.lean http2 "$h2/flowctrl.go"
    koto refine -timeout 15m -o mask.lean websocket "$ws/mask.go"
    koto refine -timeout 15m -o text.lean websocket-text "$ws/engine_input.go" "$ws/const.go"
    for operation in quic quic-varint-decode quic-byte-field; do
        koto refine -timeout 15m -o "$operation.lean" "$operation" "$quic/varint.go"
    done
fi
sh link-clients.sh
koto compile -timeout 15m -binding binding.json -host . -o award.go table.koto
koto verify -timeout 15m -binding binding.json -host . -target award.go table.koto
go test -race -count=1 -timeout 20m -run '^TestAward(Web)?$' -v .
for order in round reverse; do
    if [ "$#" -gt 0 ]; then
        cmp "calls-$order.json" "web-$order.json"
    fi
    koto link -protocol -timeout 15m -max-noncommitting 1 -calls "calls-$order.json" "$order.json" > "result-$order.json"
done
node --input-type=module <<'JS'
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
for (const [order, winner] of [['round', 1], ['reverse', 2]]) {
  const {returns, host_calls, execution} = JSON.parse(readFileSync(`result-${order}.json`, 'utf8'))
  assert.deepEqual(returns, {north: winner, south: winner, table: winner})
  assert.equal(host_calls, 13)
  assert.equal(execution.complete, true)
  assert.equal(execution.polls, 14)
  assert.deepEqual(execution.transport, {
    route: 2, copies: 5, consumed: 4, peak_loans: 2,
    required_owners: [], loans: [], in_transit: [], ready: []
  })
  console.log(`${order} awarded the item to ${winner === 1 ? 'Ada' : 'Bo'} and settled all five copies.`)
}
JS

if [ -n "$proof" ]; then
    (cd "$root" && lake build Proof)
    pin=$(cat "$root/lean-toolchain")
    export LEAN_PATH="$work:$root/.lake/build/lib/lean"
    elan run "$pin" lean -DwarningAsError=true -o Traffic.olean Traffic.lean
    for order in round reverse; do
        mkdir "$order"
        koto link -protocol -timeout 15m -max-noncommitting 1 -calls "calls-$order.json" \
            -emit-lean "$order.json" > "$order/Award.lean"
        cp Contest.lean "$order/"
        (
            cd "$order"
            export LEAN_PATH="$PWD:$LEAN_PATH"
            elan run "$pin" lean -DwarningAsError=true -o Award.olean Award.lean
            elan run "$pin" lean -DwarningAsError=true -o Contest.olean Contest.lean
            elan run "$pin" leanexport Contest -- transported transportContract \
                Koto.Port.Transport.Traffic.minimum Koto.Port.Transport.Contest.played \
                Koto.Port.Transport.Contest.optimal > "$proof/$order.export"
        )
    done
fi
