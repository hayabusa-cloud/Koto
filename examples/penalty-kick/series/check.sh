#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
cd "$(dirname "$0")/../../.."
series=examples/penalty-kick/series
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

koto link -repeat -emit-lean "$series/series.json" > "$work/Series.lean"
koto trace -events "$series/keeper.json" -proof "$work/Keeper.lean" "$series/keeper.koto"
koto link -repeat -fifo -calls "$series/cut.json" -emit-lean "$series/series.json" > "$work/Delivery.lean"
koto ir -compact -o "$work/referee.kir" "$series/referee.koto"
cp "$work/referee.kir.proof.lean" "$work/Referee.lean"
lake build Proof.RoleComposition Proof.RoleReceipts Proof.RoleContract Proof.RoleMinimum Proof.KernelRefinement Proof.RoleCompact
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
for name in Keeper Series Delivery Referee; do
  lake env lean -DwarningAsError=true --root="$work" -o "$work/$name.olean" "$work/$name.lean"
done
lake env lean -DwarningAsError=true "$series/Observers.lean"
lake env lean -DwarningAsError=true "$series/Compare.lean"
lake env lean -DwarningAsError=true --root="$series" -o "$work/Turns.olean" "$series/Turns.lean"
lake env lean -DwarningAsError=true "$series/Match.lean"
