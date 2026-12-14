// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// The caller supplies the current site and its retained reply rank.
// Keep the same instance until the next installation.
export async function install(module, plan, site, rank, callbacks) {
    const row = plan.sites[site];
    if (!row || !Number.isInteger(rank) || rank < 0 || rank >= row.retain) {
        throw new RangeError("unavailable site or reply rank");
    }
    const roles = {};
    for (const [slot, offset] of plan.offsets.entries()) {
        // WebAssembly still requires a callable for an unused import.
        roles["role" + slot] = offset === null
            ? unused
            : callbacks[row.roles[(rank + offset) % row.roles.length]];
    }
    const instance = await WebAssembly.instantiate(module, {roles});
    return instance.exports.KotoApply;
}

function unused() {
    throw new Error("unexpected call to an unused import");
}
