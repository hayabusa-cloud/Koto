#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
CDPATH= cd -- "$(dirname -- "$0")"
export GOWORK=off
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp go.mod go.sum testdata/award/*.koto testdata/award/*.json testdata/award/clients.mjs \
    testdata/award/seats.mjs testdata/award/link-clients.sh testdata/native/* "$work/"
if [ -d vendor ]; then cp -R vendor "$work/"; fi
cd "$work"

# Compare a single pair of symbols in the same non-race compilation. Keep
# the relocation records since unresolved calls can have identical bytes.
compare_code() {
    go test -trimpath -c -o inspect -gcflags=-S . 2>object || { tail -20 object >&2; exit 1; }
    for symbol in '(*machine).Step' '(*direct).step'; do
        awk -v fn=".$symbol" '
            $2=="STEXT" { active=(substr($1,length($1)-length(fn)+1)==fn); if(active) hits++; next }
            /^[^[:space:]]/ { active=0 }
            active && $1~/^0x[[:xdigit:]]+$/ && length($2)==2 { code++; print }
            active && $1=="rel" { reloc++; print }
            END { if(hits!=1 || !code || !reloc) exit 1 }
        ' object > "$symbol"
    done
    cmp '(*machine).Step' '(*direct).step'
    echo "$provider table instruction bytes and relocations match on $(go env GOVERSION)/$(go env GOARCH)"
}

sh link-clients.sh
for provider in framed stream; do
    for order in round reverse; do
        koto link -protocol -role table -transport "$provider" -timeout 15m -o main.go "$order.json"
        if [ "$order" = round ]; then
            mkdir -p award
            koto link -protocol -role table -transport "$provider" -package award -timeout 15m -o award/table.go "$order.json"
            go build -o table main.go
            cp main.go checked
            for peer in north south; do
                mkdir -p "$peer"
                koto link -protocol -role "$peer" -transport "$provider" -timeout 15m -o "$peer/main.go" "$order.json"
                go build -o "$peer/play" "$peer/main.go"
            done
            PROVIDER=$provider go test -race -count=1 -timeout 90s -v .
            if [ "${KOTO_COMPARE_CODE:-0}" = 1 ]; then compare_code; fi
        else
            # The same table sees different client programs in the two seats.
            cmp checked main.go
        fi
        node play.mjs "$provider" "$order"
    done
done
