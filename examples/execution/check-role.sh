#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
if [ "$#" -ne 2 ]; then
  echo "usage: sh check-role.sh role.koto events.json" >&2
  exit 2
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$1" "$work/round.koto"
cp "$2" "$work/events.json"
cd "$(dirname "$0")/../.."
export GOWORK=off
go run ./cmd/koto trace -events "$work/events.json" -proof "$work/History.lean" "$work/round.koto"
lake -q build Proof.Audit
cp examples/execution/RoleText.lean examples/execution/RoleGo.lean examples/execution/Retirement.lean examples/execution/Checked.lean "$work/"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
for module in RoleText RoleGo Retirement; do
  lake env lean -DwarningAsError=true --root="$work" -o "$work/$module.olean" "$work/$module.lean"
done
lake env lean -DwarningAsError=true --root="$work" -o "$work/History.olean" --run "$work/History.lean" "$work/round.koto" "$work/events.json"
lake env lean -DwarningAsError=true "$work/Checked.lean"
