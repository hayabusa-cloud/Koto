#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
koto=$(CDPATH= cd -- "$here/../.." && pwd)
urex=$(CDPATH= cd -- "${1:?supply the urex source tree pinned in examples/framed/go.mod}" && pwd)
work=$(mktemp -d)
printf 'Receipt proof workspace: %s\n' "$work"
export GOWORK=off GOTOOLCHAIN=local GOPROXY=off GOSUMDB=off
pin=$(cat "$koto/lean-toolchain")
cmp "$koto/lean-toolchain" "$urex/proofs/lean-toolchain"
(cd "$here" && koto verify -timeout "${KOTO_PROOF_TIMEOUT:-8m}" -binding host.json -host . -target send_koto.go send.koto)
mkdir "$work/Urex"
(cd "$koto" && export GOENV=off GOFLAGS= && \
    go test -count=1 "$here/testdata/sources.go" "$here/testdata/sources_test.go" && \
    go build -o "$work/sources" "$here/testdata/sources.go")
flags=$(cd "$here" && go env GOFLAGS)
(cd "$here" && "$work/sources" "$here" "$flags" "$work")
cp "$here/send_koto.go.json" "$work/"
for file in native.go policy.go policy_state.go policy_budget.go runtime.go; do
    cmp "$work/provider/$file" "$urex/$file"
done
cp "$urex/proofs/Urex/Receipt.lean" "$urex/proofs/Urex/Reservation.lean" "$work/Urex/"
(cd "$work" && sha256sum -c "$here/testdata/urex-proofs.sha256")
cp -R "$urex/tools/verify" "$work/checker"
cp "$here/testdata/receipt_source_test.go" "$work/checker/koto_source_test.go"
(cd "$work/checker" && GOENV=off GOFLAGS= KOTO_RECEIPT_HOST="$work/host.go" KOTO_RECEIPT_SOURCE="$work/provider" KOTO_RECEIPT_MODEL="$work/ReceiptModel.lean" \
    go test -count=1 -run '^TestKotoReceipt' .)
(cd "$koto" && elan run "$pin" lake build Proof)
lib=$(cd "$koto" && elan run "$pin" lake env printenv LEAN_PATH)
cp "$here/send_koto.go.proof.lean" "$work/EndpointProgram.lean"
cp "$here/receipt.lean" "$work/ReceiptBridge.lean"
cd "$work"
export LEAN_PATH="$work:$lib"
elan run "$pin" lean -DwarningAsError=true -o Urex/Receipt.olean Urex/Receipt.lean
elan run "$pin" lean -DwarningAsError=true -o Urex/Reservation.olean Urex/Reservation.lean
elan run "$pin" lean -DwarningAsError=true -o ReceiptModel.olean ReceiptModel.lean
elan run "$pin" lean -DwarningAsError=true -o EndpointProgram.olean EndpointProgram.lean
elan run "$pin" lean -DwarningAsError=true -o ReceiptBridge.olean ReceiptBridge.lean
elan run "$pin" leanexport ReceiptBridge -- \
    Koto.Framed.admitted_release Koto.Framed.refused_send Koto.Framed.stored_at_admission \
    Koto.Framed.admission_guard Koto.Framed.reused_slot Koto.Framed.return_cut \
    Koto.Framed.port_release Koto.Framed.exact_debit Koto.Framed.stopped_pending \
    Koto.Framed.pending_prefix Koto.Framed.first_return \
    Koto.Framed.handoff_distinguishes_settlement > Receipt.export
printf 'Independent receipt proof: %s/Receipt.export\n' "$work"
