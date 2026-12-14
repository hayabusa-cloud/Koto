#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
koto link -timeout 15m -protocol -max-noncommitting 2 -emit-lean pair.json > "$work/Pair.lean"
cp testdata/Boundary.lean "$work/"
(
  cd ../..
  lake build Proof
  pin=$(cat lean-toolchain)
  export LEAN_PATH="$work:$PWD/.lake/build/lib/lean"
  cd "$work"
  elan run "$pin" lean -DwarningAsError=true -o Pair.olean Pair.lean
  elan run "$pin" lean -DwarningAsError=true Boundary.lean
)
koto ir -timeout 15m -o "$work/court.kir" court.koto
for ext in go ts wasm hpp cs; do
  koto target -timeout 15m -o "$work/client.$ext" "$work/court.kir"
done
cp testdata/clients/* "$work/"
cd "$work"
GOWORK=off go test client.go client_test.go
tsc --strict --module commonjs --target ES2020 client.ts
node check.mjs
c++ -Wall -Wextra -Werror -std=c++17 check.cpp -o check
./check
export DOTNET_CLI_HOME="$work" DOTNET_NOLOGO=1 DOTNET_CLI_TELEMETRY_OPTOUT=1
sdk=$(dotnet --version)
export KotoSdkMajor=${sdk%%.*}
printf '%s\n' '<configuration><packageSources><clear/></packageSources></configuration>' > NuGet.Config
dotnet run --project Check.csproj
