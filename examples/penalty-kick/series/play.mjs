// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {mkdtempSync, readFileSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {fileURLToPath} from "node:url";
import {checkProjections, checkScore, nextTag} from "./score.mjs";

const work = mkdtempSync(join(tmpdir(), "koto-series-"));
console.log(`Images and resume certificates in ${work}`);
const file = name => fileURLToPath(new URL(name, import.meta.url));
const koto = (command, ...args) => execFileSync("koto", [command, "-timeout", "8m", ...args], {
  cwd: work, encoding: "utf8", stdio: ["ignore", "pipe", "inherit"],
});

const images = {};
for (const role of ["referee", "striker", "history", "keeper", "score"]) {
  koto("ir", "-o", `${role}.kir`, file(`${role}.koto`));
  koto("compile", "-o", `${role}.wasm`, `${role}.kir`);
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

// The ordinary table preserves future dives. The history table also
// recovers the number of goals modulo four from the start of play.
koto("relocate", "-history", "-o", "history.json", "keeper.kir", "score.kir");
const history = JSON.parse(readFileSync(join(work, "history.json"), "utf8"));
checkScore(images.keeper, images.score, history);

// The return tables tell us where the compact keeper would be, even
// when we stay on the current implementation. Only the tag needs storage.
const projections = new Map([[compact.from, compact.rows], [stopScore.from, stopScore.rows]]);
checkProjections(images.keeper, projections);
const restoreScore = {from: images.keeper, to: images.score, history};
let scoreTag = 0;

const pc = {referee: 0, striker: 0, keeper: 0};
const current = {...images};
let moves = 0;
function install({from, to, rows, history}) {
  if (current.keeper !== from) return false;
  const destination = history ? history[pc.keeper][scoreTag][0] : rows[pc.keeper];
  if (destination === null) return false;
  assert.ok(Number.isInteger(destination));
  current.keeper = to;
  pc.keeper = destination;
  moves++;
  return true;
}

// Record the first three kicks in each player's own order. At the
// handoff back to the original keeper, all three addresses can be checked
// against the original images, even though the history used two layouts.
const recordings = new Map(series.roles.map(({name}) => [name, {requests: [], offers: [], events: []}]));
function poll(name, committed, bit) {
  const machine = current[name];
  const offer = machine.KotoOffer(pc[name]);
  const next = machine.KotoNext(pc[name], Number(committed), bit);
  if (name === "keeper") {
    const address = machine === images.keeper ? pc.keeper : projections.get(machine)[pc.keeper];
    scoreTag = nextTag(history, address, scoreTag, committed, bit);
  }
  const log = recordings.get(name);
  if (log) {
    log.offers.push(offer);
    const event = {kind: "poll", control: committed ? "ok" : "wouldBlock", progress: 0};
    if (offer === 7) event.value = Boolean(bit);
    log.events.push(event);
  }
  pc[name] = next;
}

function checkCut(buffered, pending) {
  const traces = {};
  for (const [name, log] of recordings) {
    traces[name] = `${name}.json`;
    writeFileSync(join(work, traces[name]), JSON.stringify(log));
  }
  writeFileSync(join(work, "calls.json"), JSON.stringify({format: "koto/role-calls/1", traces}));
  const mode = buffered ? ["-fifo"] : [];
  const cut = JSON.parse(koto("link", "-repeat", ...mode, "-calls", "calls.json", "series.json"));
  for (const {name, execution} of cut.participants) assert.equal(execution.position, pc[name]);
  assert.deepEqual(cut.in_flight, pending);
  if (buffered) assert.equal(cut.minimum_uniform_capacity, 1);
}

// Alternate the two scoring contracts every eight kicks.
for (let kick = 0; kick < 400; kick++) {
  const phase = kick % 8;
  const keepScore = kick % 16 >= 8;
  if (phase === 0) assert.ok(install(remember));
  if (phase === 5) assert.equal(install(startScore), false); // stale request
  for (const {sender, recipient, value} of period[kick % period.length]) {
    const bit = Number(value.Bool);
    const send = current[sender];
    assert.equal(send.KotoOffer(pc[sender]), 4 + bit);
    assert.equal(current[recipient].KotoOffer(pc[recipient]), 7);
    if ((phase === 2 || phase === 4) && recipient === "keeper") {
      const at = pc.keeper;
      poll("keeper", false, bit);
      assert.equal(pc.keeper, at);
      if (phase === 2) {
        assert.equal(install(incompatible), false);
        assert.equal(pc.keeper, at);
        assert.ok(install(compact));
        assert.deepEqual([at, pc.keeper], [7, 3]);
      } else {
        assert.ok(install(keepScore ? restoreScore : startScore));
        assert.equal(pc.keeper, keepScore ? 5 : 1);
        if (kick < 16) {
          console.log(`Pending verdict at ${at} moved to ${pc.keeper} with ${keepScore ? "two goals" : "a fresh score"}.`);
        }
      }
      assert.equal(current.keeper.KotoOffer(pc.keeper), 7);
      if (kick === 2) console.log(`Pending verdict moved from address ${at} to ${pc.keeper}.`);
    }
    poll(sender, true, 0);
    if (kick === 2 && recipient === "keeper") {
      checkCut(true, [{sender, recipient, bits: [Boolean(bit)]}]);
    }
    poll(recipient, true, bit);
  }
  if (kick === 2) {
    checkCut(false, []);
    recordings.clear();
    console.log("Both cuts match the installed addresses before and after the keeper reads the verdict.");
  }
  if (phase === 7) {
    // The second four kicks add two goals, wrapping a retained score to zero.
    assert.equal(pc.keeper, keepScore ? 0 : 4);
    assert.ok(install(stopScore));
    assert.equal(pc.keeper, 0);
  }
}
assert.equal(moves, 200);
assert.equal(scoreTag, 0);
assert.deepEqual(pc, {referee: 0, striker: 0, keeper: 0});
console.log(`400 kicks matched the checked schedule across ${moves} live changes.`);
