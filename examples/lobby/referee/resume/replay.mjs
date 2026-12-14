// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Replay the same rows as resume.lean. The first 192 handoffs return
// to one view. The second 192 continue with two views.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {install} from "./install.mjs";

const [binary, report, trace, replacement] = process.argv.slice(2);
const module = await WebAssembly.compile(readFileSync(binary));
const plan = JSON.parse(readFileSync(report, "utf8"));
const next = replacement && JSON.parse(readFileSync(replacement, "utf8"));
const change = next && JSON.parse(readFileSync(new URL("./transfer.json", import.meta.url), "utf8"));
if (next) {
    assert.equal(change.required, next.sites[next.entry].retain);
    assert.equal(change.to, next.entry);
    assert.equal(change.sites[1].prepared, plan.sites[1].retain);
}
const rows = readFileSync(trace, "utf8").trimEnd().split("\n");
assert.equal(rows.length, 384);
for (const [i, row] of rows.entries()) {
    const [age, , held, , sent, rank, after, expected] = row.split(" ");
    const site = i < 192 ? 0 : 2;
    const prepared = Number(sent) % (change ? change.sites[site].prepared : plan.sites[site].retain);
    const received = prepared % plan.sites[site].retain;
    assert.equal(received, Number(rank));

    // Inspection preserved the held value. Only its updated report
    // and the destination select the next eighteen callbacks.
    let word = "i";
    const callback = (name, delta) => value => {
        word += name;
        return BigInt.asUintN(64, value * 33n + delta);
    };
    const callbacks = {
        camera: callback("c", 1n),
        score: callback("s", 2n),
    };
    const apply = await install(module, plan, site, received, callbacks);
    const result = apply(apply(apply(BigInt(held))));
    assert.equal(word, after);
    assert.equal(String(result), expected);
    if (next) {
        // Only the two-view referee can reach the last desk directly.
        // Each move projects the prepared rank without consuming a reply.
        let from = site;
        let desk = (prepared + 3 * plan.calls) % change.sites[from].prepared;
        for (const to of site === 0 ? [1, 3] : [3]) {
            assert.ok(plan.sites[from].next.includes(to));
            desk %= change.sites[to].prepared;
            from = to;
        }
        const inspect = await install(module, plan, 3, desk % plan.sites[3].retain, {
            inspect: value => { word += "i"; return value; },
        });
        const checked = inspect(result);
        const received = (desk + plan.calls) % change.required;
        const resume = await install(module, next, change.to, received, callbacks);
        const final = resume(checked);

        // Only the reference calculation reads the absolute cut.
        const start = Number(age) + 1 + 4 * plan.calls;
        const future = "cs".repeat(next.calls).slice(start % 2, start % 2 + next.calls);
        assert.equal(word, after + "i".repeat(plan.calls) + future);
        const want = [...future].reduce((v, role) =>
            BigInt.asUintN(64, v * 33n + (role === "c" ? 1n : 2n)), BigInt(expected));
        assert.equal(final, want);
    }
}
console.log("Replayed 384 lobby handoffs in WebAssembly" + (next ? " including policy changes" : ""));
