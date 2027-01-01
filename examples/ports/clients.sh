#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
case ${1-} in
  '') proof='' ;;
  /*) proof=$1 ;;
  *) proof=$PWD/$1 ;;
esac
cd "$(dirname "$0")"
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
work=$root/court
relay=$root/relay
mkdir "$work" "$relay"
koto link -timeout 15m -protocol -max-noncommitting 2 -emit-lean pair.json > "$work/Pair.lean"
koto compile -timeout 15m -o "$work/score.ts" testdata/score.koto
cp "$work/score.ts.proof.lean" "$work/Score.lean"
cp testdata/score.koto testdata/score-events.json testdata/score-updates.json "$work/"
koto trace -timeout 15m -events testdata/score-events.json -updates testdata/score-updates.json \
  -proof "$work/Issued.lean" testdata/score.koto > "$work/score.json"
cp testdata/IssuedScore.lean "$work/"
cp testdata/handoff.json testdata/Triangle.lean testdata/Evolution.lean testdata/Retention.lean \
  testdata/Overlap.lean testdata/Delayed.lean testdata/InFlight.lean testdata/SingleReport.lean "$work/"
cp testdata/clients/* "$work/"
koto handoff -proof "$work/Joint.lean" testdata/handoff.json > "$work/handoff-result.json"
(
  cd "$work"
  node handoff.mjs --fixtures
  koto handoff -proof Changed.lean overlap2.json > overlap2-result.json
  mkdir "$root/transport" "$root/transport/handoff"
  koto handoff -proof Pending.lean -monitor "$root/transport/handoff/monitor.go" live.json > live-result.json
)
for ext in go ts wasm hpp cs; do
  koto compile -timeout 15m -o "$relay/client.$ext" relay.koto
done
cp "$relay/client.go.proof.lean" "$work/Relay.lean"
cp testdata/Boundary.lean testdata/Reports.lean testdata/Lanes.lean \
  testdata/Prediction.lean testdata/Alternatives.lean testdata/Choices.lean \
  testdata/Coverage.lean testdata/Repair.lean testdata/Storage.lean "$work/"
(
  cd ../..
  lake build Proof
  pin=$(cat lean-toolchain)
  export LEAN_PATH="$work:$PWD/.lake/build/lib/lean"
  cd "$work"
  elan run "$pin" lean -DwarningAsError=true -o Pair.olean Pair.lean
  elan run "$pin" lean -DwarningAsError=true Boundary.lean
  for mod in Score Reports Lanes Coverage Repair Prediction Alternatives Choices \
      Relay Storage Issued IssuedScore Joint Triangle Evolution Retention Overlap Changed Delayed Pending InFlight SingleReport; do
    elan run "$pin" lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  done
  if [ -n "$proof" ]; then
    cut=Koto.Port.Cut.Handoff
    target=Koto.Port.Target
    elan run "$pin" leanexport Choices -- \
      "$cut.Receipts.reserve_iff" "$cut.Receipts.maximum" "$cut.Receipts.Layout.continues" \
      "$cut.Receipts.Layout.recorded" "$cut.Receipts.Layout.remaining" "$cut.Transfer.reuse" \
      "$cut.Receipts.Layout.source_exact" "$cut.Receipts.Extension.static_restore" \
      "$cut.Receipts.Layout.survivor" "$cut.Receipts.Extension.hidden" "$cut.Receipts.Extension.conflict_sound" \
      "$cut.Receipts.Extension.total_iff" "$cut.Receipts.Extension.total_answer" \
      "$cut.Receipts.Extension.last_reply" "$cut.Receipts.Extension.continues" "$cut.Transfer.reuseExtension" \
      "$cut.Receipts.possible_iff" "$cut.Receipts.accepts_iff" "$cut.Transfer.survives_iff" \
      "$cut.Mixed.least_on_wire" "$cut.Mixed.refusal" "$cut.Transfer.mixed_iff" \
      "$target.Layout.optimal" "$target.Layout.play_exact" "$target.compact" \
      "$cut.optimal" "$cut.Update.last_test" "$cut.Update.last_iff" "$cut.Update.minimum" \
      "$cut.Update.messages_eq" "$cut.Update.decoder_iff" "$cut.Update.replay" \
      "$cut.Update.retained" "$cut.Update.encode_exact" "$cut.Archive.tag_at_cut" \
      "$cut.Archive.minimum" "$cut.Archive.simultaneous" "$cut.Archive.menu_iff" \
      "$cut.Barrier.rank_le" "$cut.Barrier.profile" "$cut.Barrier.batch_iff" \
      "$cut.Menu.coverage" "$cut.Menu.replay" "$cut.Specification.reaches" \
      "$cut.Specification.refusal" "$cut.Specification.delivered" \
      Coverage.independent Coverage.residual Coverage.lower Coverage.label_eq Coverage.scoreboard \
      Repair.preserves_iff Repair.minimum Repair.replay \
      Prediction.one Prediction.joint Prediction.mono \
      Prediction.factor Prediction.includes Prediction.chain \
      Prediction.extend Prediction.residual Prediction.merge \
      Prediction.accepts_iff Prediction.generated Prediction.laws \
      Prediction.quotient Prediction.worst Prediction.payload \
      Prediction.Payload.align Prediction.Payload.classification \
      Prediction.uniform Prediction.forced_iff Prediction.least_iff \
      Alternatives.single Alternatives.bit_iff Alternatives.split \
      Alternatives.observed Alternatives.determines Alternatives.indexed \
      Alternatives.gap Alternatives.cover_iff Alternatives.selection \
      Alternatives.universal Choices.allPairs Choices.alternatives \
      Choices.crossing Choices.independent Choices.criterion \
      Choices.decoders Choices.lower Choices.no_common \
      Choices.move_iff Choices.mixed_iff \
      Scoreboard.reachable Scoreboard.derived Scoreboard.cell_update Scoreboard.singleton_costs \
      Scoreboard.alternatives Scoreboard.decodersByMask Scoreboard.waiting_reachable \
      Scoreboard.no_tag Scoreboard.frontier > "$proof"
  fi
  printf '%s\n' 'import Choices' 'open Scoreboard' \
    '#eval IO.println s!"[{reportsByMask},{updatesByMask},{decodersByMask},{turns.map lane},{Choices.tables}]"' > Emit.lean
  elan run "$pin" lean -DwarningAsError=true Emit.lean > labels.json
)
koto ir -timeout 15m -o "$work/court.kir" court.koto
for ext in go ts wasm hpp cs; do
  koto compile -timeout 15m -o "$work/client.$ext" "$work/court.kir"
done
koto compile -timeout 15m -o "$work/player.hpp" player.koto
for ext in hpp ts; do
  koto compile -timeout 15m -o "$work/verdict.$ext" ../framed/testdata/port/verdict.koto
done
cp testdata/compact/* testdata/clients/Check.csproj "$relay/"
mkdir -p "$root/transport/score"
cp -R ../lobby/vendor "$root/transport/"
cp ../lobby/go.mod ../lobby/go.sum ../lobby/transport.go ../lobby/session.go \
  testdata/updates_test.go testdata/handoff_test.go "$root/transport/"
cp testdata/score/host.go "$root/transport/score/"
koto compile -timeout 15m -o "$root/transport/score/score.go" testdata/score.koto
cd "$work"
node updates.mjs --fixtures
for name in detail silent conflict agree uncertain before discarded overlap0 overlap1 flight0 flight1 flight2 forced sparse clash \
    early late reassigned ambiguous; do
  koto handoff "$name.json" > "$name-result.json"
done
koto trace -timeout 15m -events many-events.json -updates many-updates.json score.koto > many.json
for policy in lane-*-updates.json; do
  koto trace -timeout 15m -events waiting.json -updates "$policy" score.koto > "${policy%-updates.json}.json"
done
cp score.json handoff.json handoff-result.json overlap2-result.json live-result.json "$root/transport/"
GOWORK=off go -C "$root/transport" test -mod=vendor -tags=koto_sess -race -count=1 -v .
GOWORK=off go test client.go client_test.go
tsc --strict --noUncheckedIndexedAccess --noUnusedLocals --noUnusedParameters \
  --module commonjs --target ES2020 client.ts verdict.ts score.ts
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
