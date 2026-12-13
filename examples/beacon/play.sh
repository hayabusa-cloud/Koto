#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
echo "Referee sources, certificates and trace in $work"
export GOWORK=off
if [ -n "${KOTO_BIN:-}" ]; then
    koto=$(realpath "$KOTO_BIN")
else
    koto=$work/koto
    (cd "$here/../.." && go build -o "$koto" ./cmd/koto)
fi
# Reuse the lobby's offline Go runtime dependencies in a disposable module.
cp -R "$here/../lobby/go.mod" "$here/../lobby/vendor" "$work/"
mkdir "$work/beacon"
cp "$here"/testdata/*.go "$here/referee.koto" "$here/host.json" "$work/beacon/"
cd "$work/beacon"
timeout=${KOTO_PROOF_TIMEOUT:-8m}
"$koto" ir -timeout "$timeout" -o referee.kir referee.koto
"$koto" compile -timeout "$timeout" -binding host.json -host . -o referee.go referee.kir
"$koto" verify -timeout "$timeout" -binding host.json -host . -target referee.go referee.kir
go test -mod=vendor -count=1 -v .
"$koto" target -timeout "$timeout" -o referee.wasm referee.kir
node "$here/compare.mjs"
