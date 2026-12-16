#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
cd "$(dirname "$0")"
export GOWORK=off
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp go.mod go.sum host.go send_koto.go export_test.go send_test.go owner_test.go testdata/port/*.go "$work/"
if [ -d vendor ]; then
  cp -R vendor "$work/"
fi
koto compile -timeout 15m -binding testdata/port/binding.json -host "$work" -o "$work/verdict.go" testdata/port/verdict.koto
koto verify -timeout 15m -binding testdata/port/binding.json -host "$work" -target "$work/verdict.go" testdata/port/verdict.koto
go -C "$work" test -race -count=1 -timeout 120s -run '^TestFramedVerdict$' -v .
