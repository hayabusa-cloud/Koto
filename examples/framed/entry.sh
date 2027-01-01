#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
cd "$(dirname "$0")"
export GOWORK=off
work=$(mktemp -d)
printf 'Initial buffer evidence: %s\n' "$work"
mkdir "$work/player"
cp go.mod go.sum "$work/"
cp -R ../../custody "$work/"
cp testdata/entry/player_test.go "$work/player/"
if [ -d vendor ]; then cp -R vendor "$work/"; fi
# Test the local custody package with the provider versions of this example.
go -C "$work" mod edit -module=code.hybscloud.com/koto
for provider in framed stream; do
    koto link -timeout 15m -protocol -role player -transport "$provider" -package player -o "$work/player/player.go" testdata/entry/room.json
    koto link -timeout 15m -protocol -role court -transport "$provider" -o "$work/court.go" testdata/entry/room.json
    go -C "$work" build -o court court.go
    go -C "$work" test -race -count=1 -timeout 60s -v ./player
done
