#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
case ${1-} in
  '') proof='' ;;
  /*) proof=$1 ;;
  *) proof=$PWD/$1 ;;
esac
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
koto link -timeout 15m -protocol -max-noncommitting 2 -calls examples/ports/routes.json \
  -emit-lean examples/ports/pair.json > "$work/Routes.lean"
lake build Proof.Audit
cp examples/ports/testdata/Provision.lean "$work/"
pin=$(cat lean-toolchain)
export LEAN_PATH="$work:$PWD/.lake/build/lib/lean"
cd "$work"
for name in Routes Provision; do
  elan run "$pin" lean -DwarningAsError=true -o "$name.olean" "$name.lean"
done
if [ -n "$proof" ]; then
  scope=Koto.Port.Transport
  elan run "$pin" leanexport Provision -- \
    "$scope.transfer" "$scope.eliminate" "$scope.no_reuse" "$scope.switch_iff" \
    "$scope.Capacity.capacity_iff" "$scope.Capacity.optimal" \
    "$scope.proposal_exact" "$scope.Capacity.total" "$scope.Capacity.resume_optimal" \
    "$scope.Capacity.minimum_iff" "$scope.Capacity.pending_or_lost" \
    Provision.exact_slots Provision.reply > "$proof"
fi
