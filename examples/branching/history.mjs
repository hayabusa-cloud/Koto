// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from "node:assert/strict";
import {readFile} from "node:fs/promises";

const [oldFile, newFile, tableFile] = process.argv.slice(2);
async function load(file) {
  const {instance} = await WebAssembly.instantiate(await readFile(file));
  return instance.exports;
}
const old = await load(oldFile);
const replacement = await load(newFile);
const history = JSON.parse(await readFile(tableFile, "utf8"));

// The running host keeps only pc and tag. The reference machine below
// runs independently to check the destination after every possible poll.
function advance(pc, tag, committed, bit) {
  const cell = history[pc][tag];
  const next = old.KotoNext(pc, committed, bit);
  return [next, committed ? cell[1 + bit] : tag];
}

const seen = new Set();
const pending = [[0, 0, 0]];
while (pending.length) {
  const [pc, tag, reference] = pending.pop();
  const destination = history[pc][tag][0];
  assert.equal(destination, reference);
  const key = pc + "/" + tag;
  if (seen.has(key)) continue;
  seen.add(key);
  const offer = old.KotoOffer(pc);
  assert.equal(offer, replacement.KotoOffer(destination));
  assert.ok(offer >= 0);
  if (offer < 3) continue; // The return value is already available.
  for (const committed of [0, 1]) {
    for (const bit of [0, 1]) {
      const next = advance(pc, tag, committed, bit);
      if (!committed) assert.deepEqual(next, [pc, tag]);
      pending.push([...next, replacement.KotoNext(reference, committed, bit)]);
    }
  }
}
assert.equal(seen.size, history.reduce((count, row) => count + row.length, 0));
console.log("Exact destinations checked at", seen.size, "reachable cells.");
