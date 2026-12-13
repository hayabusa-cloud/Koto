// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {mkdtempSync, readFileSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {fileURLToPath} from "node:url";

const work = mkdtempSync(join(tmpdir(), "koto-series-"));
console.log(`Images and resume certificates in ${work}`);
const file = name => fileURLToPath(new URL(name, import.meta.url));
const koto = (command, ...args) => execFileSync("koto", [command, "-timeout", "8m", ...args], {
  cwd: work, encoding: "utf8", stdio: ["ignore", "pipe", "inherit"],
});

const images = {};
for (const role of ["referee", "striker", "history", "keeper", "score"]) {
  koto("ir", "-o", `${role}.kir`, file(`${role}.koto`));
  koto("target", "-o", `${role}.wasm`, `${role}.kir`);
  const {instance} = await WebAssembly.instantiate(readFileSync(join(work, `${role}.wasm`)));
  images[role] = instance.exports;
}

// Link the same images used by the clients and the relocation tables.
const series = JSON.parse(readFileSync(file("series.json"), "utf8"));
for (const role of series.roles) role.source = role.source.replace(/\.koto$/, ".kir");
writeFileSync(join(work, "series.json"), JSON.stringify(series));
const {prefix, period} = JSON.parse(koto("link", "-repeat", "series.json"));
assert.deepEqual(prefix, []);
assert.equal(period.length, 4);

function table(from, to) {
  const output = `${from}-to-${to}.json`;
  koto("relocate", "-o", output, `${from}.kir`, `${to}.kir`);
  const rows = JSON.parse(readFileSync(join(work, output), "utf8"));
  return {from: images[from], to: images[to], rows};
}
const remember = table("keeper", "history");
const compact = table("history", "keeper");
const incompatible = table("history", "striker");
const startScore = table("keeper", "score");
const stopScore = table("score", "keeper");
assert.equal(compact.rows.length, 8);
assert.equal(new Set(compact.rows).size, 4);

const pc = {referee: 0, striker: 0, keeper: 0};
const current = {...images};
let moves = 0;
function install({from, to, rows}) {
  if (current.keeper !== from) return false;
  const destination = rows[pc.keeper];
  if (destination === null) return false;
  assert.ok(Number.isInteger(destination));
  current.keeper = to;
  pc.keeper = destination;
  moves++;
  return true;
}

// Play two copies of the linked period with different keeper layouts.
for (let kick = 0; kick < 400; kick++) {
  const phase = kick % 8;
  if (phase === 0) assert.ok(install(remember));
  if (phase === 5) assert.equal(install(startScore), false); // stale request
  for (const {sender, recipient, value} of period[kick % period.length]) {
    const bit = Number(value.Bool);
    const send = current[sender];
    assert.equal(send.KotoOffer(pc[sender]), 4 + bit);
    assert.equal(current[recipient].KotoOffer(pc[recipient]), 7);
    if ((phase === 2 || phase === 4) && recipient === "keeper") {
      const at = pc.keeper;
      assert.equal(current.keeper.KotoNext(at, 0, bit), at);
      if (phase === 2) {
        assert.equal(install(incompatible), false);
        assert.equal(pc.keeper, at);
        assert.ok(install(compact));
        assert.deepEqual([at, pc.keeper], [7, 3]);
      } else {
        assert.ok(install(startScore));
      }
      assert.equal(current.keeper.KotoOffer(pc.keeper), 7);
      if (kick === 2) console.log(`Pending verdict moved from address ${at} to ${pc.keeper}.`);
    }
    pc[sender] = send.KotoNext(pc[sender], 1, 0);
    pc[recipient] = current[recipient].KotoNext(pc[recipient], 1, bit);
  }
  if (phase === 7) {
    // The messages repeated, but the scoring keeper is halfway through its cycle.
    assert.equal(pc.keeper, 4);
    assert.ok(install(stopScore));
    assert.equal(pc.keeper, 0);
  }
}
assert.equal(moves, 200);
assert.deepEqual(pc, {referee: 0, striker: 0, keeper: 0});
console.log(`400 kicks matched the checked schedule across ${moves} live changes.`);
