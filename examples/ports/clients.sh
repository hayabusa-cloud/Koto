#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
cd "$(dirname "$0")"
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
work=$root/court
relay=$root/relay
mkdir "$work" "$relay"
koto link -timeout 15m -protocol -max-noncommitting 2 -emit-lean pair.json > "$work/Pair.lean"
cp testdata/clients/* "$work/"
for ext in go ts wasm hpp cs; do
  koto target -timeout 15m -o "$relay/client.$ext" relay.koto
done
cp "$relay/client.go.proof.lean" "$work/Relay.lean"
cp testdata/Boundary.lean testdata/Storage.lean "$work/"
(
  cd ../..
  lake build Proof
  pin=$(cat lean-toolchain)
  export LEAN_PATH="$work:$PWD/.lake/build/lib/lean"
  cd "$work"
  elan run "$pin" lean -DwarningAsError=true -o Pair.olean Pair.lean
  elan run "$pin" lean -DwarningAsError=true Boundary.lean
  elan run "$pin" lean -DwarningAsError=true -o Relay.olean Relay.lean
  elan run "$pin" lean -DwarningAsError=true Storage.lean
)
koto ir -timeout 15m -o "$work/court.kir" court.koto
for ext in go ts wasm hpp cs; do
  koto target -timeout 15m -o "$work/client.$ext" "$work/court.kir"
done
koto target -timeout 15m -o "$work/player.hpp" player.koto
for ext in hpp ts; do
  koto target -timeout 15m -o "$work/verdict.$ext" ../framed/testdata/port/verdict.koto
done
cp testdata/compact/* testdata/clients/Check.csproj "$relay/"
cd "$work"
GOWORK=off go test client.go client_test.go
tsc --strict --noUncheckedIndexedAccess --noUnusedLocals --noUnusedParameters \
  --module commonjs --target ES2020 client.ts verdict.ts
node check.mjs
c++ -Wall -Wextra -Werror -std=c++17 -O0 -c check.cpp player.cpp verdict.cpp
c++ check.o player.o verdict.o -o check
./check
c++ verdict.o player.o check.o -o check
./check
export DOTNET_CLI_HOME="$work" DOTNET_NOLOGO=1 DOTNET_CLI_TELEMETRY_OPTOUT=1
sdk=$(dotnet --version)
export KotoSdkMajor=${sdk%%.*}
printf '%s\n' '<configuration><packageSources><clear/></packageSources></configuration>' > "$root/NuGet.Config"
dotnet run --project Check.csproj
cd "$relay"
GOWORK=off go test client.go client_test.go
tsc --strict --noUncheckedIndexedAccess --noUnusedLocals --noUnusedParameters \
  --module commonjs --target ES2020 client.ts
node check.mjs
c++ -Wall -Wextra -Werror -std=c++17 check.cpp -o check
./check
dotnet run --project Check.csproj
