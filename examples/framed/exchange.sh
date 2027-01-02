#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
root=$(CDPATH= cd -- "$here/../.." && pwd -P)
export GOWORK=off GOTOOLCHAIN=local GOPROXY=off GOSUMDB=off
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
work=$(cd "$work" && pwd -P)
case "$#" in
  0) mode=live ;;
  1) mode=proof
     urex=$(CDPATH= cd -- "$1" && pwd -P)
     pin=$(cat "$root/lean-toolchain")
     cmp "$root/lean-toolchain" "$urex/proofs/lean-toolchain"
     # Pin the extraction tools and the independent proof inputs before
     # running either. Copy only sources into the fresh proof workspace.
     (cd "$urex" && {
         find proofs/Urex tools/verify -type f
         printf '%s\n' proofs/Urex.lean proofs/lean-toolchain proofs/lakefile.toml proofs/lake-manifest.json
       } | LC_ALL=C sort | xargs sha256sum | sha256sum > "$work/pin")
     grep -q '^dd4acb17424cb79d2d0b5b7cd6898e358dff4218aaa04ca19f17d5193120f3c7 ' "$work/pin" ||
       { echo "expected urex v0.3.0 proof sources and verifier" >&2; exit 1; } ;;
  *) echo "usage: sh exchange.sh [urex-source]" >&2; exit 2 ;;
esac
mkdir "$work/game"
cp "$here/../execution/round.koto" "$here/testdata/round/player.koto" "$here/testdata/round/room.json" "$work/game/"
for wire in framed stream; do
  dir="$work/$wire"
  mkdir -p "$dir/server" "$dir/player" "$dir/custody"
  cp "$here/go.mod" "$here/go.sum" "$dir/"
  go -C "$dir" mod edit -module=code.hybscloud.com/koto
  cp "$root/custody/admission.go" "$dir/custody/"
  if [ "$mode" = live ] && [ -d "$here/vendor" ]; then
    cp -R "$here/vendor" "$dir/"
  fi
  for role in server player; do
    koto link -timeout "${KOTO_PROOF_TIMEOUT:-8m}" -repeat -role "$role" -transport "$wire" \
      -record-bytes 8193 -package "$role" -o "$dir/$role/$role.go" "$work/game/room.json"
  done
  if [ "$mode" = live ]; then
    cp "$here/testdata/exchange/"*_test.go "$dir/server/"
    echo "Testing $wire"
    KOTO_TRANSPORT="$wire" go -C "$dir" test -race -count=1 -timeout 90s -v ./server
  fi
done
if [ "$mode" = live ]; then exit 0; fi

cp -R "$urex/tools/verify" "$work/checker"
for name in receipt_source native_source exchange_source; do
  cp "$here/testdata/${name}_test.go" "$work/checker/"
done
(cd "$work/checker" && GOENV=off GOFLAGS= KOTO_UREX_RELEASE="$urex" \
  KOTO_EXCHANGE_ROOT="$work" KOTO_EXCHANGE_MODEL="$work/OwnerSource.lean" \
  go test -count=1 -run '^TestKotoExchange$' .)
mkdir "$work/proofs"
for name in Urex Urex.lean lean-toolchain lakefile.toml lake-manifest.json; do
  cp -R "$urex/proofs/$name" "$work/proofs/"
done
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
(cd "$work/proofs" && elan run "$pin" lake build $(sed -n 's/^import \(Urex\.[A-Za-z0-9]*\)$/\1/p' ../OwnerSource.lean))
(cd "$root" && elan run "$pin" lake build Proof.PhysicalOwner)
export LEAN_PATH="$work:$root/.lake/build/lib/lean:$work/proofs/.lake/build/lib/lean"
elan run "$pin" lean -DwarningAsError=true -R "$work" -o "$work/OwnerSource.olean" "$work/OwnerSource.lean"
cp "$here/testdata/exchange/Owner.lean" "$work/Exchange.lean"
elan run "$pin" lean -DwarningAsError=true -R "$work" -o "$work/Exchange.olean" "$work/Exchange.lean"
if [ -n "${KOTO_EXCHANGE_EXPORT:-}" ]; then
  (cd "$work" && elan run "$pin" leanexport Exchange -- \
    Koto.Exchange.execution Koto.Exchange.emitted Koto.Exchange.stopped \
    Koto.Exchange.last_use Koto.Exchange.no_early_debit Koto.Exchange.debit Koto.Exchange.return_ready \
    Koto.Exchange.Valid.scan Koto.Exchange.Valid.exclusive Koto.Exchange.omission Koto.Exchange.shorter_replays \
    Koto.Exchange.Budget.output Koto.Exchange.Budget.unchanged Koto.Exchange.Budget.booking \
    Koto.Exchange.Budget.returned Koto.Exchange.submitted Koto.Exchange.refused) > "$KOTO_EXCHANGE_EXPORT"
fi
