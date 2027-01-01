#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
cd "$(dirname "$0")"
export GOWORK=off
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# Keep the real custody package and the host in one offline module.
src="$work/examples/framed"
mkdir -p "$src" "$work/custody"
cp go.mod go.sum "$work/"
go -C "$work" mod edit -module=code.hybscloud.com/koto
cp ../../custody/admission.go "$work/custody/"
cp host.go send_koto.go export_test.go send_test.go owner_test.go testdata/round/*.go "$src/"
if [ -d vendor ]; then
  cp -R vendor "$work/"
fi
source=../execution/round.koto
binding=testdata/round/binding.json
cp "$source" testdata/round/player.koto testdata/round/room.json "$src/"
koto compile -binding "$binding" -host "$src" -o "$src/round_koto.go" "$source"
koto check -binding "$binding" -host "$src" -target "$src/round_koto.go" "$source"
go -C "$src" test -race -count=1 -timeout 120s -run '^TestRoundLive$' -v .
for phase in turn waiting settled; do
  koto link -repeat -fifo -calls "$src/$phase.index.json" "$src/room.json"
done

# Replay the complete match in the typed kernel, including close and release.
koto link -repeat -fifo -calls "$src/done.index.json" -emit-lean "$src/room.json" > "$work/Room.lean"
cd ../..
lake build Proof.RoleComposition Proof.RoleReceipts Proof.RoleContract Proof.RoleMinimum Proof.KernelRefinement
cp examples/execution/Segments.lean examples/execution/RoleText.lean examples/execution/RoleGo.lean "$work/"
cp examples/framed/testdata/round/Emitted.lean "$work/"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
for module in RoleText RoleGo Segments Room Emitted; do
  lake env lean -DwarningAsError=true --root="$work" -o "$work/$module.olean" "$work/$module.lean"
done
lake env lean -DwarningAsError=true examples/framed/testdata/round/Play.lean
