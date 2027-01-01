#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu

export GOWORK=off
proof_timeout=${KOTO_PROOF_TIMEOUT:-8m}
KOTO_LOBBY_TRANSPORT=${1:-pipe}
case "$KOTO_LOBBY_TRANSPORT" in
    pipe|tcp) set -- ;;
    sess) set -- -tags=koto_sess ;;
    *) echo 'usage: sh revision.sh [pipe|tcp|sess]' >&2; exit 2 ;;
esac
export KOTO_LOBBY_TRANSPORT
source_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
echo "Lobby sources, images and certificates: $work"
if [ -n "${KOTO_BIN:-}" ]; then
    koto=$(realpath "$KOTO_BIN")
else
    koto=$work/koto
    (cd "$source_dir/../.." && go build -o "$koto" ./cmd/koto)
fi
cp -R "$source_dir" "$work/lobby"
cd "$work/lobby"

"$koto" ir -timeout "$proof_timeout" -o referee/original.kir referee/role.koto
"$koto" ir -timeout "$proof_timeout" -o referee/revised.kir testdata/revision/referee.kir
# Check the intermediate policy offline. Only two machines run in the room.
resume_tables() {
    "$koto" relocate -timeout "$proof_timeout" "$@" -via testdata/revision/postpone.koto \
        -o referee/resume.json referee/original.kir referee/revised.kir
    "$koto" relocate -timeout "$proof_timeout" "$@" -o referee/back.json referee/revised.kir referee/original.kir
}
resume_tables

sed 's/"machine": "Role"/"machine": "Original"/' referee/host.json > referee/original.json
mkdir referee/revised
sed -e 's/"package": "referee"/"package": "revised"/' -e 's/"machine": "Role"/"machine": "Revised"/' \
    referee/host.json > referee/revised/binding.json
cp testdata/revision/revised/host.go referee/revised/host.go
"$koto" compile -timeout "$proof_timeout" -binding referee/revised/binding.json -host referee/revised -o referee/revised/machine.go referee/revised.kir
cp testdata/revision/role.go referee/live.go
"$koto" compile -timeout "$proof_timeout" -binding referee/original.json -host referee -o referee/role_koto.go referee/original.kir
resume_tables -check -host-report referee/role_koto.go.json
cp testdata/revision/revision_test.go revision_test.go

sed 's@referee/role.koto@referee/original.kir@' split.json > right-away.json
sed -e '/"name": "player1"/s@ready/role.koto@away/role.koto@' \
    -e '/"name": "player7"/s@away/role.koto@ready/role.koto@' right-away.json > left-away.json
for room in left-away right-away; do
    "$koto" link -timeout "$proof_timeout" "$room.json" > "$room-link.json"
done
if [ "$KOTO_LOBBY_TRANSPORT" = sess ]; then
    sed 's@"source": "referee.kir"@"source": "../../referee/revised.kir"@' \
        testdata/revision/change.json > testdata/revision/installed.json
    for room in left-away right-away; do
        "$koto" link -timeout "$proof_timeout" -replace testdata/revision/installed.json "$room.json" > "$room-change.json"
    done
    cp testdata/revision/player.go ready/change.go
    sed 's/"machine": "Role"/"machine": "Declined"/' ready/host.json > ready/declined.json
    "$koto" compile -timeout "$proof_timeout" -binding ready/declined.json -host ready -o ready/declined.go testdata/revision/declined.koto
    "$koto" link -timeout "$proof_timeout" -replace testdata/revision/player-change.json right-away.json > player-change.json
    sed '/"name": "player1"/s@ready/role.koto@away/role.koto@' right-away.json > both-away.json
    "$koto" link -timeout "$proof_timeout" both-away.json > both-away-link.json
    "$koto" link -timeout "$proof_timeout" -replace testdata/revision/guard.json both-away.json > either-table.json
    "$koto" link -timeout "$proof_timeout" -emit-lean -replace testdata/revision/branches.json split.json > "$work/SplitGuard.lean"
    "$koto" link -timeout "$proof_timeout" -emit-lean -resize testdata/revision/cut.json split.json > "$work/SplitResize.lean"
    mkdir referee/postpone
    sed 's/revised/postpone/g' referee/revised/binding.json > referee/postpone/binding.json
    sed 's/package revised/package postpone/' testdata/revision/revised/host.go > referee/postpone/host.go
    "$koto" compile -timeout "$proof_timeout" -binding referee/postpone/binding.json -host referee/postpone \
        -o referee/postpone/machine.go testdata/revision/postpone.koto
    root=$(CDPATH= cd -- "$source_dir/../.." && pwd)
    pin=$(cat "$root/lean-toolchain")
    (cd "$root" && elan run "$pin" lake build Proof.Audit)
    libraries=$(cd "$root" && elan run "$pin" lake env printenv LEAN_PATH)
    (
        cd "$work"
        export LEAN_PATH="$work:$libraries"
        for name in Binding Advisory; do
            case "$name" in Binding) role=original ;; Advisory) role=revised ;; esac
            awk -v scope="$name" 'NR == 2 {print "namespace " scope} {print} END {print "end " scope}' \
                "lobby/referee/$role.kir.proof.lean" > "$name.lean"
            elan run "$pin" lean -DwarningAsError=true -o "$name.olean" "$name.lean"
        done
        cp lobby/testdata/revision/queued.lean Queued.lean
        elan run "$pin" lean -DwarningAsError=true --run Queued.lean \
            lobby/referee/original.kir lobby/referee/revised.kir lobby/queued.json
        for name in SplitGuard SplitResize; do
            elan run "$pin" lean -DwarningAsError=true -o "$name.olean" "$name.lean"
        done
        elan run "$pin" lean -DwarningAsError=true lobby/testdata/revision/placement.lean
    )
    cp testdata/revision/queued_test.go queued_test.go
fi
go test "$@" -mod=vendor -race -count=1 -timeout 2m -v -run '^Test(RefereeRevision|QueuedReplacement|LinkedRoleChange|SiblingReport|AlternativeReports)$' .
