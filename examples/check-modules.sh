#!/usr/bin/env bash
# Copyright 2027 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -euo pipefail

cd -- "$(dirname -- "$0")/.."
export GOWORK=off
for dir in . examples/framed examples/lobby; do
    echo "Checking $dir/go.mod"
    go -C "$dir" mod tidy -diff
    go -C "$dir" mod verify
done

# The lobby bundles build inputs for offline use. Compare every architecture,
# including assembly that the current Go build would skip.
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
go -C examples/lobby mod vendor -o "$work/vendor"
source_manifest() (
    cd "$1"
    find . -type f \( -name '*.go' -o -name '*.s' -o -name modules.txt \) \
        -exec sha256sum {} + | LC_ALL=C sort -k2
)
source_manifest "$work/vendor" > "$work/published"
source_manifest examples/lobby/vendor > "$work/bundled"
diff -u --label published --label bundled "$work/published" "$work/bundled"
