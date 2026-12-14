#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
export GOWORK=off
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
lobby="$here/../lobby"
root=$(mktemp -d)
work="$root/examples/lobby"
timeout=${KOTO_PROOF_TIMEOUT:-30m}
echo "Gallery decisions, generated hosts and polls in $work"
# Preserve host and receipt import paths in one temporary module.
mkdir -p "$work/ready"
cp -R "$lobby/vendor" "$here/../../receipt" "$root/"
cp "$lobby/go.mod" "$lobby/go.sum" "$root/"
go -C "$root" mod edit -module code.hybscloud.com/koto
cp -R "$lobby/wire" "$work/"
cp "$lobby/session.go" "$here/testdata/"*_test.go "$work/"
cp "$lobby/ready/host.go" "$work/ready/"
cd "$work"
for name in preview withdraw open; do
    koto link -timeout "$timeout" -discover "$here/$name.json" "$here/pair.json" > "$name.json"
done
cp "$here/handoff.json" batch.json
koto link -timeout "$timeout" -discover batch.json "$here/pair.json" > handoff.json
cp "$here/shared.json" shared.json
koto link -timeout "$timeout" -discover shared.json "$here/pair.json" > shared-base.json
for name in Visitor Guide; do
    role=$(printf '%s' "$name" | tr '[:upper:]' '[:lower:]')
    sed "s/\"Role\"/\"$name\"/" "$lobby/ready/host.json" > "$role.json"
    koto compile -timeout "$timeout" -binding "$role.json" -host ready -o "ready/$role.go" "$here/$role.koto"
done
plans='^Test(Propose|SharedPlans)$'
go test -mod=vendor -tags koto_sess -race -count=1 -run "$plans" .
koto link -timeout "$timeout" -discover batch.json -applied proposal.json "$here/pair.json" > rollout.json
koto link -timeout "$timeout" -followup -receipts 4 -discover batch.json -applied strict.json "$here/pair.json" > strict-rollout.json
receipt() {
    table=$1
    shift
    case "$table" in
        *-paired) set -- "$@" -followup ;;
    esac
    koto link -timeout "$timeout" "$@" -receipts 32 -discover shared.json -applied "${table%-paired}-plans.json" "$here/pair.json"
}
tables='shared irregular iris lily all partial shared-paired lily-paired'
for name in $tables; do
    receipt "$name" > "$name-rollout.json"
done
go test -mod=vendor -tags koto_sess -race -count=1 -timeout 120s -skip "$plans" -v .
koto link -timeout "$timeout" -discover batch.json -applied applied.json "$here/pair.json" > replay.json
koto link -timeout "$timeout" -discover batch.json -applied mixed.json "$here/pair.json" > mixed-replay.json
koto link -timeout "$timeout" -calls calls.json "$here/pair.json"

# Compare every native label with the sender in the checked rollout.
for name in $tables; do
    mkdir "$name"
    receipt "$name" -emit-lean > "$name/Generated.lean"
    {
        cat "$here/Derived.lean"
        printf '\nexample : Koto.DiscoveryCertificate.derived = '
        cat "$name-derived.json"
        printf ' := by decide +kernel\n'
        case "$name" in
            *-paired)
                printf '\nopen Koto.DiscoveryCertificate in\ntheorem nativeBits : inputs.map replyBit = '
                cat "$name-bits.json"
                printf ' := by decide +kernel\n#print axioms nativeBits\n'
                ;;
        esac
    } > "$name/Native.lean"
done
{
    cat "$here/Shared.lean"
    printf '\nexample : Koto.DiscoveryCertificate.Shared.replies = '
    cat shared-labels.json
    printf ' := by decide +kernel\n'
    printf '\ntheorem nativeRechecks : Koto.DiscoveryCertificate.Shared.rechecks = '
    cat rechecks.json
    printf ' := by decide +kernel\n#print axioms nativeRechecks\n'
} > Checked.lean
cd "$here/../.."
lake build Proof
lake env lean -DwarningAsError=true --run "$here/Placement.lean" "$work"
for name in $tables; do
    dir="$work/$name"
    lake env lean -DwarningAsError=true -R "$dir" -o "$dir/Generated.olean" "$dir/Generated.lean"
    LEAN_PATH="$dir" lake env lean -DwarningAsError=true "$dir/Native.lean"
done
LEAN_PATH="$work/shared" lake env lean -DwarningAsError=true "$work/Checked.lean"
LEAN_PATH="$work/irregular" lake env lean -DwarningAsError=true "$here/Gap.lean"
