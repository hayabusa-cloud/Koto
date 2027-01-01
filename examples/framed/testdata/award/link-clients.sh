#!/bin/sh
# Copyright 2026 Hayabusa Cloud Co., Ltd.
# SPDX-License-Identifier: MIT
set -eu

# Bind both clients and their connection addresses to the same lineup.
for order in round reverse; do
    koto link -protocol -timeout 15m "$order.json" > "$order-schedule.json"
    koto link -protocol -role north -timeout 15m -o "$order-north.ts" "$order.json"
    koto link -protocol -role south -timeout 15m -o "$order-south.wasm" "$order.json"
done
