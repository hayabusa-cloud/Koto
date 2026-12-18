#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu

# Keep both the endpoint and its proof bound to the lineup being played.
for order in round reverse; do
    koto link -protocol -role north -timeout 15m -o "$order-north.ts" "$order.json"
    koto link -protocol -role south -timeout 15m -o "$order-south.wasm" "$order.json"
done
