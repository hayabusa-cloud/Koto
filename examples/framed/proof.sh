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
(cd "$here" && koto check -timeout "${KOTO_PROOF_TIMEOUT:-8m}" -binding host.json -host . -target send_koto.go send.koto)
round="$here/testdata/award/round.json"
koto link -timeout "${KOTO_PROOF_TIMEOUT:-8m}" -protocol -role table -transport framed -o "$work/table.go" "$round"
koto link -timeout "${KOTO_PROOF_TIMEOUT:-8m}" -protocol -role table -transport stream -o "$work/stream.go" "$round"
koto link -timeout "${KOTO_PROOF_TIMEOUT:-8m}" -protocol -role table -transport framed -package award -o "$work/service.go" "$round"
koto link -timeout "${KOTO_PROOF_TIMEOUT:-8m}" -protocol -role table -transport stream -package award -o "$work/byte.go" "$round"
# The commands and services must use the very same manifest,
# endpoint, operands, dispatch and receipt indices.
for name in table stream service byte; do
    sed '/^def backend :/,$d' "$work/$name.go.proof.lean" > "$work/$name.link"
done
cmp "$work/table.link" "$work/stream.link"
cmp "$work/table.link" "$work/service.link"
cmp "$work/table.link" "$work/byte.link"
mkdir "$work/Urex"
(cd "$koto" && export GOENV=off GOFLAGS= && \
    go test -count=1 "$here/testdata/sources.go" "$here/testdata/sources_test.go" && \
    go build -o "$work/sources" "$here/testdata/sources.go")
flags=$(cd "$here" && go env GOFLAGS)
(cd "$here" && "$work/sources" "$here" "$flags" "$work")
cp "$here/send_koto.go.json" "$work/"
cp "$urex/proofs/Urex/Receipt.lean" "$urex/proofs/Urex/Reservation.lean" "$work/Urex/"
(cd "$work" && sha256sum -c "$here/testdata/urex-proofs.sha256")
cp -R "$urex/tools/verify" "$work/checker"
cp "$here/testdata/receipt_source_test.go" "$work/checker/koto_source_test.go"
cp "$here/testdata/native_source_test.go" "$work/checker/koto_native_test.go"
(cd "$work/checker" && GOENV=off GOFLAGS= KOTO_UREX_RELEASE="$urex" \
    KOTO_RECEIPT_HOST="$work/host.go" KOTO_RECEIPT_SOURCE="$work/provider" KOTO_RECEIPT_MODEL="$work/ReceiptModel.lean" \
    KOTO_SERVICE="$work/service.go" KOTO_BYTE="$work/byte.go" \
    KOTO_TABLE="$work/table.go" KOTO_STREAM="$work/stream.go" KOTO_TABLE_MODEL="$work/TableModel.lean" \
    go test -count=1 -run '^TestKotoReceipt' .)
(cd "$koto" && elan run "$pin" lake build Proof)
lib=$(cd "$koto" && elan run "$pin" lake env printenv LEAN_PATH)
# The bridge imports two executable certificates. Keep the native entry
# point for --run and give the already checked endpoint its own name.
sed 's/^def main := /def Koto.HostCertificate.replay := /' "$here/send_koto.go.proof.lean" > "$work/EndpointProgram.lean"
cp "$here/receipt.lean" "$work/ReceiptBridge.lean"
cp "$work/table.go.proof.lean" "$work/NativeProgram.lean"
cp "$here/table.lean" "$work/TableBridge.lean"
cp "$here/flow.lean" "$work/Flow.lean"
cp "$here/loans.lean" "$work/Loans.lean"
cp "$here/inventory.lean" "$work/Inventory.lean"
cd "$work"
export LEAN_PATH="$work:$lib"
elan run "$pin" lean -DwarningAsError=true -o Urex/Receipt.olean Urex/Receipt.lean
elan run "$pin" lean -DwarningAsError=true -o Urex/Reservation.olean Urex/Reservation.lean
elan run "$pin" lean -DwarningAsError=true -o ReceiptModel.olean ReceiptModel.lean
elan run "$pin" lean -DwarningAsError=true -o EndpointProgram.olean EndpointProgram.lean
elan run "$pin" lean -DwarningAsError=true -o ReceiptBridge.olean ReceiptBridge.lean
elan run "$pin" lean -DwarningAsError=true -o TableModel.olean TableModel.lean
elan run "$pin" lean -DwarningAsError=true -o NativeProgram.olean --run NativeProgram.lean table.go "$round"
elan run "$pin" lean -DwarningAsError=true --run stream.go.proof.lean stream.go "$round"
elan run "$pin" lean -DwarningAsError=true -o TableBridge.olean TableBridge.lean
elan run "$pin" lean -DwarningAsError=true -o Flow.olean Flow.lean
elan run "$pin" lean -DwarningAsError=true -o Loans.olean Loans.lean
elan run "$pin" lean -DwarningAsError=true -o Inventory.olean Inventory.lean
elan run "$pin" leanexport Inventory Loans -- \
    Koto.Framed.Ticket.execute_ticket \
    Koto.Framed.Ticket.paid Koto.Framed.Ticket.refine_prefix Koto.Framed.Ticket.every_cut \
    Koto.Framed.Flow.balance Koto.Framed.Flow.settlement Koto.Framed.Flow.late Koto.Port.Target.position_guard \
    Koto.Framed.Flow.submission Koto.Framed.Flow.target Koto.Framed.Flow.noRestart Koto.Framed.Flow.disposition \
    Koto.Port.Native.Policy.exact Role0.admission \
    Koto.Port.Native.transfer Koto.Port.Native.delegate_clear \
    Role0.frameAllocation Koto.Port.Native.Frames.separate Koto.Port.Native.Frames.minimum \
    Koto.Framed.Table.admission Koto.Framed.Table.poll_history Koto.Framed.Table.owner_iff \
    Koto.Framed.Table.replacement Koto.Framed.Table.reclaim_iff Koto.Framed.Table.notification \
    Koto.Framed.Table.conservation Koto.Framed.Table.completion Koto.Framed.Table.payment \
    Koto.Framed.Table.drained Koto.Framed.Table.sweep Koto.Framed.Table.settlement \
    Role0.directCost Koto.Port.Native.Drive.lowered Koto.Port.Target.routeAt Koto.Port.Target.specialize \
    Koto.Framed.Table.release Koto.Framed.Table.preserves_original Koto.Framed.Table.guard_exact \
    Koto.Framed.Table.preserves_copy Koto.Port.Native.Drive.projection Koto.Port.Native.Drive.exact \
    Koto.Port.Native.Drive.recover Koto.Port.Native.Drive.retired Koto.Port.Native.Drive.noRepeat \
    Koto.Framed.admitted_release Koto.Framed.refused_send Koto.Framed.stored_at_admission \
    Koto.Framed.admission_guard Koto.Framed.reused_slot Koto.Framed.return_cut \
    Koto.Framed.port_release Koto.Framed.exact_debit Koto.Framed.stopped_pending \
    Koto.Framed.pending_prefix Koto.Framed.first_return \
    Koto.Framed.moving_pending Koto.Framed.moving_return \
    Koto.Framed.handoff_distinguishes_settlement > Receipt.export
printf 'Independent receipt proof: %s/Receipt.export\n' "$work"
