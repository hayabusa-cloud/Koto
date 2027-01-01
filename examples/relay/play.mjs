// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {mkdtempSync, readFileSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {fileURLToPath} from "node:url";

const work = mkdtempSync(join(tmpdir(), "koto-relay-"));
console.log(`Images and certificates in ${work}`);
const file = name => fileURLToPath(new URL(name, import.meta.url));
const koto = (command, ...args) => execFileSync("koto", [command, "-timeout", "8m", ...args], {
  cwd: work, encoding: "utf8", stdio: ["ignore", "pipe", "inherit"],
});

const images = {};
for (const name of ["anchor", "runner", "history"]) {
  koto("ir", "-o", name + ".kir", file(name + ".koto"));
  koto("compile", "-o", name + ".wasm", name + ".kir");
  const {instance} = await WebAssembly.instantiate(readFileSync(join(work, name + ".wasm")));
  images[name] = instance.exports;
}
const manifest = JSON.parse(readFileSync(file("relay.json")));
for (const role of manifest.roles) role.source = role.source.replace(/\.koto$/, ".kir");
writeFileSync(join(work, "relay.json"), JSON.stringify(manifest));
const uniform = JSON.parse(koto("link", "-repeat", "-fifo", "relay.json"));
const plans = JSON.parse(koto("link", "-repeat", "-placements", "relay.json"));
const widths = plans.minimal_allocations;
assert.equal(uniform.minimum_uniform_capacity, 2);
assert.deepEqual(widths.map(row => row.join("")).sort(), ["112", "121", "211"]);
assert.equal(plans.schedules.length, widths.length);
const names = manifest.roles.map(r => r.name);
assert.deepEqual(plans.routes, names.map((sender, i) => ({sender, recipient: names[(i + 1) % 3]})));

const moves = {};
for (const [old, next] of [["runner", "history"], ["history", "runner"]]) {
  koto("relocate", "-o", old + ".json", old + ".kir", next + ".kir");
  moves[old] = {next, rows: JSON.parse(readFileSync(join(work, old + ".json")))};
}

// At each local turn exactly one player holds the baton. Ada changes its
// color on each completed lap. This oracle never reads the target tables.
function expected(player, turn, field) {
  const held = player === turn % 3;
  return Number(held && (field === 0 || Math.floor(turn / 3) % 2 === 1));
}

function play(slots, rounds, schedule, resize = false) {
  const queues = [[], [], []];
  const position = [0, 0, 0];
  const pc = [0, 0, 0];
  const code = ["anchor", "runner", "runner"];
  let changes = 0;
  let overlap = false;
  let resized = false;
  function fits(next) {
    return plans.requirements.every(clause => clause.some(d => next[d.route] >= d.slots)) &&
      queues.every((q, i) => q.length <= next[i]);
  }
  function step(i, planned) {
    const at = position[i];
    if (at === rounds * 4) return false;
    const sending = at % 4 < 2;
    const previous = (i + 2) % 3;
    const route = sending ? i : previous;
    const q = queues[route];
    const image = images[code[i]];
    const offer = image.KotoOffer(pc[i]);
    if (planned) {
      assert.equal(planned.operation, sending ? "send" : "receive");
      assert.equal(planned.peer, names[sending ? (i + 1) % 3 : previous]);
      assert.equal(planned.value, undefined);
    }
    if (sending ? q.length === slots[route] : !q.length) {
      assert.equal(image.KotoNext(pc[i], 0, 0), pc[i]);
      return false;
    }
    const bit = sending ? offer - 4 : q.shift();
    assert.equal(bit, expected(route, Math.floor(at / 4), at % 2));
    if (sending) q.push(bit);
    else assert.equal(offer, 7);
    pc[i] = image.KotoNext(pc[i], 1, sending ? 0 : bit);
    position[i]++;
    if (i === 1 && at % 4 === 0) {
      // Bo's first bit is still queued. Preserve the pending second bit
      // across a retry and a change of implementation.
      const pending = image.KotoOffer(pc[i]);
      assert.equal(image.KotoNext(pc[i], 0, 0), pc[i]);
      const {next, rows} = moves[code[i]];
      const dst = rows[pc[i]];
      assert.ok(Number.isInteger(dst));
      assert.equal(images[next].KotoOffer(dst), pending);
      code[i] = next;
      pc[i] = dst;
      changes++;
    }
    if (resize && !resized) {
      const next = widths.find(row => row[1] === 2);
      if (i === 0 && at === 1) {
        // Ada has already published both bits. The new queue holds one.
        assert.equal(queues[0].length, 2);
        assert.equal(fits(next), false);
      }
      if (i === 1 && at === 2) {
        // Bo has read the first bit. Keep the second one and move the
        // spare slot to Bo's outgoing queue without rewinding either runner.
        assert.equal(queues[0].length, 1);
        assert.ok(fits(next));
        slots = next;
        resized = true;
      }
    }
    if (at % 4 === 0 && Math.min(...position) < at) overlap = true;
    return true;
  }
  if (schedule) {
    for (let r = 0; r < rounds; r++) {
      for (const event of schedule) assert.ok(step(names.indexOf(event.actor), event));
    }
  } else {
    // Give priority to the first enabled player, with no round barrier.
    while (names.some((_, i) => step(i))) {}
  }
  if (slots.every(n => n === 1)) {
    assert.deepEqual(position, [1, 1, 1]);
    return;
  }
  assert.deepEqual(position, names.map(() => rounds * 4));
  assert.deepEqual(queues, [[], [], []]);
  assert.equal(changes, rounds);
  if (!schedule) assert.ok(overlap);
  assert.equal(resized, resize);
}

play([1, 1, 1], 1);
play([2, 2, 2], 300, uniform.turns);
for (const [i, slots] of widths.entries()) play(slots, 300, plans.schedules[i]);
play(widths.find(row => row[0] === 2), 300, undefined, true);
console.log("1,500 turns per player in five runs. Moved one slot while a baton bit was in flight.");
