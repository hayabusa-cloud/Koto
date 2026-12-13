#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu

export GOWORK=off
timeout=${KOTO_PROOF_TIMEOUT:-20m}
lobby=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$lobby/../.." && pwd)
work=$(mktemp -d)
echo "Ballot programs and shared queue guards in $work"
if [ -n "${KOTO_BIN:-}" ]; then
    koto=$(realpath "$KOTO_BIN")
else
    koto=$work/koto
    (cd "$root" && go build -o "$koto" ./cmd/koto)
fi

cp -R "$lobby" "$work/lobby"
cd "$work/lobby/testdata/resize"
roles="PlayerEarly PlayerLate ModeratorEarly ModeratorLate"
for role in $roles; do
    case $role in
        Player*) binding=player.json ;;
        Moderator*) binding=moderator.json ;;
    esac
    sed "s/\"machine\": \"Role\"/\"machine\": \"$role\"/" "$binding" > "$work/$role.json"
    "$koto" compile -timeout "$timeout" -binding "$work/$role.json" -host . -o "$role.go" "$role.koto"
    awk -v scope="$role" 'NR == 2 {print "namespace " scope} {print} END {print "end " scope}' \
        "$role.go.proof.lean" > "$work/$role.lean"
done

pin=$(cat "$root/lean-toolchain")
(cd "$root" && elan run "$pin" lake build Proof.Audit)
libraries=$(cd "$root" && elan run "$pin" lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$libraries"
cp "$root/examples/resize-equivalence.lean" "$work/Comparison.lean"
cp Collect.lean "$work/"
(
    cd "$work"
    for name in Comparison Collect $roles; do
        elan run "$pin" lean -DwarningAsError=true -o "$name.olean" "$name.lean"
    done
)
elan run "$pin" lean -DwarningAsError=true --run guards.lean
gofmt -w guard.go predictions_test.go
go test -mod=vendor -race -count=1 -timeout 120s -v .
