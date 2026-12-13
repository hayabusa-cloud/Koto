// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import { readFileSync } from "node:fs";
import assert from "node:assert/strict";

const { instance } = await WebAssembly.instantiate(readFileSync("referee.wasm"));
const { KotoOffer, KotoNext } = instance.exports;
const turns = readFileSync("turns.bin");
assert.equal(turns.length, 20000);

let pc = 0;
for (let i = 0; i < turns.length; i += 2) {
  const input = turns[i];
  for (let shift = 2; shift >= 0; shift--) {
    assert.equal(KotoOffer(pc), 7);
    assert.equal(KotoNext(pc, 0, 1), pc);
    pc = KotoNext(pc, 1, (input >> shift) & 1);
  }
  let reply = 0;
  for (let bit = 0; bit < 2; bit++) {
    const offer = KotoOffer(pc);
    assert.ok(offer === 4 || offer === 5);
    assert.equal(KotoNext(pc, 0, 0), pc);
    reply = 2 * reply + offer - 4;
    pc = KotoNext(pc, 1, 0);
  }
  assert.equal(reply, turns[i + 1], `reply on turn ${i / 2}`);
}
assert.equal(pc, 0);
console.log(`Go and WebAssembly agree on ${turns.length / 2} turns.`);
