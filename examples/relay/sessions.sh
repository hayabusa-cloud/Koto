#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
export GOWORK=off
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
echo "Go hosts and certificates in $work"
cp -R "$here/../lobby/vendor" "$work/"
cp "$here/../lobby/go.mod" "$here/../lobby/go.sum" "$here/testdata/"*.go "$work/"
cd "$work"
koto link -timeout 8m -repeat -placements "$here/relay.json" > plans.json
for mode in pause play; do
    koto link -timeout 8m -repeat -pool "$here/$mode.json" -local "$here/gates.json" > "$mode-policy.json"
done
for name in Anchor Runner Scout Echo Judge Lead Partner Finish Board Pair Clock Trio; do
    role=$(printf '%s' "$name" | tr '[:upper:]' '[:lower:]')
    source="$here/$role.koto"
    case "$name" in
        Lead|Partner|Finish) source="$here/detour/$role.koto" ;;
        Board|Pair|Clock|Trio) source="$here/finals/$role.koto" ;;
    esac
    case "$name" in
        Scout|Lead|Clock) methods='"send.bool":"SendBool"' ;;
        Judge|Finish|Board) methods='"recv.bool":"ReceiveBool"' ;;
        *) methods='"send.bool":"SendBool","recv.bool":"ReceiveBool"' ;;
    esac
    cat > "$role.json" <<EOF
{"package":"relay","machine":"$name","host":"Host",
 "methods":{$methods}}
EOF
    koto compile -timeout 8m -binding "$role.json" -host . -o "$role.go" "$source"
done
go test -mod=vendor -race -count=1 -v .
