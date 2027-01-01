// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {mkdtempSync, readFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {pathToFileURL} from "node:url";

const work = mkdtempSync(join(tmpdir(), "koto-prize-"));
const north = join(import.meta.dirname, "north.koto");
const south = join(import.meta.dirname, "south.koto");
function koto(command, ...args) {
  execFileSync("koto", [command, "-timeout", "15m", "-against", north, ...args],
    {cwd: work, stdio: ["ignore", "ignore", "inherit"]});
}
function resume(name, before, after) {
  koto("relocate", "-o", name, before, after);
  return JSON.parse(readFileSync(join(work, name)));
}

koto("compile", "-o", "north.wasm", north);
koto("compile", "-o", "south.ts", south);
const {instance} = await WebAssembly.instantiate(readFileSync(join(work, "north.wasm")));
const rules = [instance.exports, await import(pathToFileURL(join(work, "south.ts")))];
const moves = [resume("south.json", north, south), resume("north.json", south, north)];
const sendFalse = 4, sendTrue = 5, receiveBool = 7;

// North wins in both cases. Try switching just before South hears the result.
function showSwitch(southBid) {
  let endpoint = rules[0], pc = 0;
  function commit(offer, bit = 0) {
    assert.equal(endpoint.KotoOffer(pc), offer);
    pc = endpoint.KotoNext(pc, 1, bit);
  }
  function switchToSouth() {
    const dst = moves[0][pc];
    if (dst === null) return false;
    endpoint = rules[1];
    pc = dst;
    return true;
  }

  commit(receiveBool, 1);
  commit(receiveBool, southBid);
  commit(sendTrue);
  const cut = pc;
  assert.equal(endpoint.KotoOffer(pc), sendFalse);
  const moved = switchToSouth();
  assert.equal(moved, southBid === 0);
  commit(sendFalse);
  if (!moved) assert.ok(switchToSouth());

  // North bids alone in the next round. Only a tie triggers cooldown.
  commit(receiveBool, 1);
  commit(receiveBool, 0);
  const northWins = endpoint.KotoOffer(pc) === sendTrue;
  assert.equal(northWins, southBid === 0);
  commit(northWins ? sendTrue : sendFalse);
  commit(sendFalse);
  const bids = southBid ? "Both bid" : "Only North bids";
  const when = moved ? "before" : "after";
  const result = northWins ? "North wins" : "No winner";
  console.log(`${bids} | pc ${cut} | switch ${when} South receives false | ${result} next round`);
}
showSwitch(0);
showSwitch(1);

// Play both bids, a retry and a possible change of rule at every reachable
// position. Only the generated endpoint and its address cross the host API.
// The extra fields in the queue describe what the two players should see.
const queue = [];
const seen = new Set();
function visit(rule, pc, rest, bids = [], pending = []) {
  const state = {rule, pc, rest, bids, pending};
  const key = JSON.stringify(state);
  if (seen.has(key)) return;
  seen.add(key);
  queue.push(state);
}
visit(0, 0, false);
let transfers = 0, refusals = 0;
for (const {rule, pc, rest, bids, pending} of queue) {
  const {KotoOffer, KotoNext} = rules[rule];
  assert.equal(KotoNext(pc, 0, 1), pc);
  const dst = moves[rule][pc];
  // Both policies enter cooldown on a winning tie. Only the old one
  // can finish its particular award and still enter that cooldown.
  if (rest && pending.length) {
    assert.equal(dst, null);
    refusals++;
  } else {
    assert.ok(Number.isInteger(dst));
    visit(1 - rule, dst, rest, bids, pending);
    transfers++;
  }
  if (pending.length) {
    assert.equal(KotoOffer(pc), sendFalse + pending[0]);
    visit(rule, KotoNext(pc, 1, 0), rest, [], pending.slice(1));
    continue;
  }
  assert.equal(KotoOffer(pc), receiveBool);
  for (const bit of [0, 1]) {
    const next = KotoNext(pc, 1, bit);
    if (bids.length === 0) {
      visit(rule, next, rest, [bit]);
      continue;
    }
    const players = [bids[0], bit];
    const tie = players.every(Boolean);
    const winner = rest ? -1 : tie ? rule : players.indexOf(1);
    visit(rule, next, !rest && tie, [], [Number(winner === 0), Number(winner === 1)]);
  }
}
assert.equal(refusals, 4);
assert.equal(transfers + refusals, moves[0].length + moves[1].length);
console.log(`Checked ${transfers} live transfers and ${refusals} pending tie refusals.\nArtifacts: ${work}`);
