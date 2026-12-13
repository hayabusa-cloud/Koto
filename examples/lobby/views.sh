#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu

export GOWORK=off
timeout=${KOTO_PROOF_TIMEOUT:-20m}
source_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$source_dir/../.." && pwd)
work=$(mktemp -d)
echo "Regional reports and referee images: $work"
if [ -n "${KOTO_BIN:-}" ]; then
    koto=$(realpath "$KOTO_BIN")
else
    koto=$work/koto
    (cd "$root" && go build -o "$koto" ./cmd/koto)
fi
cp -R "$source_dir" "$work/lobby"
cd "$work/lobby"
compile_role() {
    name=$1
    source_file=$2
    package=$3
    output=$4
    machine=$5
    "$koto" ir -timeout "$timeout" -o "$work/$name.kir" "$source_file"
    awk -v scope="$name" 'NR == 2 {print "namespace " scope} {print} END {print "end " scope}' \
        "$work/$name.kir.proof.lean" > "$work/$name.lean"
    sed "s/\"machine\": \"Role\"/\"machine\": \"$machine\"/" "$package/host.json" > "$work/$name.json"
    "$koto" compile -timeout "$timeout" -binding "$work/$name.json" -host "$package" \
        -o "$package/$output.go" "$work/$name.kir"
}
compile_role Full testdata/views/full.koto referee role_koto Role
compile_role Open testdata/views/open.koto referee open Open
compile_referee() {
    mkdir "$2"
    sed "s/package referee/package $2/" referee/host.go > "$2/host.go"
    sed "s/\"referee\"/\"$2\"/" referee/host.json > "$2/host.json"
    compile_role "$1" "testdata/views/$3.koto" "$2" role_koto Role
    cp "$work/$1.kir" "$2/role.kir"
}
compile_referee Short short short
compile_referee Delay four delay
compile_referee Five five five
compile_referee Six six six
compile_role Ready ready/role.koto ready role_koto Role
compile_role Away away/role.koto away role_koto Role
compile_role Table table/role.koto table role_koto Role
# Link the exact images recorded as inputs to the installed machines.
cp "$work/Full.kir" referee/role.kir
cp "$work/Table.kir" table/role.kir
cp "$work/Ready.kir" ready/role.kir
sed -e 's@testdata/views/full\.koto@referee/role.kir@' \
    -e 's@/role\.koto@/role.kir@g' regions.json > installed.json
"$koto" link -timeout "$timeout" installed.json > regions-link.json

pin=$(cat "$root/lean-toolchain")
(cd "$root" && elan run "$pin" lake build Proof.Audit)
libraries=$(cd "$root" && elan run "$pin" lake env printenv LEAN_PATH)
(
    cd "$work"
    export LEAN_PATH="$work:$libraries"
    cp "$root/examples/port-support.lean" PortSupport.lean
    cp "$root/examples/optional-reports.lean" Notices.lean
    cp "$root/examples/participation.lean" Participation.lean
    set -- Producers Menus Replan Invitations Ballot Attendance Order Precedence Switch SixTables LiveOrder \
        SignalCut RepeatRows Repeated OrderRoom OrderTables
    for module in "$@"; do
        cp "lobby/testdata/views/$module.lean" .
    done
    for name in Full Delay Open Ready Away Table Short Five Six PortSupport Notices Participation "$@"; do
        elan run "$pin" lean -DwarningAsError=true -o "$name.olean" "$name.lean"
    done
    elan run "$pin" lean -DwarningAsError=true --run lobby/testdata/views/reports.lean \
        Full.kir Delay.kir Open.kir Ready.kir Away.kir Table.kir Short.kir Five.kir Six.kir \
        lobby/reports.json lobby/plans.json lobby/machine.json lobby/producers.json lobby/notices.json lobby/attendance lobby/order
)
for layout in attendance-early attendance-short order-original-56 \
              order-planned-56 order-planned-5 order-planned-6 order-planned-0 \
              order-constrained-56 order-constrained-5 order-constrained-6 order-constrained-0 \
              order-shifted-56 order-shifted-5 order-shifted-6 order-shifted-0; do
    "$koto" link -timeout "$timeout" "$layout.json" > "$layout-link.json"
done
cp testdata/views/*_test.go .
go test -tags=koto_sess -mod=vendor -race -count=1 -timeout 4m -v -run '^Test(RegionalReports|Participation|ReceiveOrder|SilentInstall|OptionalReports|RosterExchange|Replanning)$' .
