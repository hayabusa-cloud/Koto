// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {mkdtempSync, readFileSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {dirname, join, resolve} from "node:path";
import {fileURLToPath} from "node:url";

const work = mkdtempSync(join(tmpdir(), "koto-penalty-"));
console.log(`Round inputs, WebAssembly modules and decisions: ${work}`);
process.chdir(work);
const example = dirname(fileURLToPath(import.meta.url));
const round = JSON.parse(readFileSync(join(example, "round.json"), "utf8"));

function koto(command, ...args) {
  return execFileSync("koto", [command, "-timeout", "30m", ...args], {
    encoding: "utf8", stdio: ["ignore", "pipe", "inherit"],
  });
}

function writeJSON(file, value) {
  writeFileSync(file, JSON.stringify(value, null, 2) + "\n");
}

const images = {};
const sources = Object.fromEntries(round.roles.map(({name, source}) => [name, source]));
for (const name of ["referee", "striker", "keeper", "practice"]) {
  const source = name === "practice" ? "practice.koto" : sources[name];
  const image = `${name}.kir`;
  koto("ir", "-o", image, resolve(example, source));
  koto("compile", "-o", `${name}.wasm`, image);
  const {instance} = await WebAssembly.instantiate(readFileSync(`${name}.wasm`));
  images[image] = instance.exports;
}
writeJSON("cut.json", {
  format: "koto/fifo-cut/1", default_slots: 1,
  positions: {referee: 3, striker: 1, keeper: 1},
});

function checkChange(name, keeperImage, disclose) {
  const manifest = `${name}-round.json`;
  writeJSON(manifest, {
    ...round, roles: round.roles.map(role => ({
      ...role, source: role.name === "keeper" ? keeperImage : `${role.name}.kir`,
    })),
  });
  writeJSON(`${name}-change.json`, {
    format: "koto/role-change/1", role: "striker", source: "practice.kir",
    cut: "cut.json", reports: disclose ? {referee: 1} : {},
  });
  const linked = JSON.parse(koto("link", manifest));
  const result = koto("link", "-replace", `${name}-change.json`, manifest);
  writeFileSync(`${name}-decision.json`, result);
  return {linked, decision: JSON.parse(result).decision};
}

const recvBool = 7, close = 8;
function start(image) {
  return {image, pc: 0, position: 0};
}
function commit(role, offer, reply = 0) {
  assert.equal(role.image.KotoOffer(role.pc), offer);
  role.pc = role.image.KotoNext(role.pc, 1, Number(reply));
  role.position++;
}
function sendBool(role) {
  const offer = role.image.KotoOffer(role.pc);
  assert.ok(offer === 4 || offer === 5);
  commit(role, offer);
  return offer === 5;
}

function pollVerdict(striker, inbox) {
  const verdict = inbox[0];
  if (verdict === undefined) {
    assert.equal(striker.image.KotoOffer(striker.pc), recvBool);
    assert.equal(striker.image.KotoNext(striker.pc, 0, 0), striker.pc);
    return undefined;
  }
  commit(striker, recvBool, verdict);
  inbox.shift();
  return verdict;
}

function play(name, keeperImage, disclose, shouldSwitch) {
  const {linked, decision} = checkChange(name, keeperImage, disclose);
  const roles = Object.fromEntries(linked.participants.map(({name, source}) => [name, start(images[source])]));
  const {striker, keeper} = roles;
  const inbox = [];
  function canSwitch() {
    if (!decision.accepted || striker.pc !== decision.old_pc) return false;
    return decision.requirements.every(alternatives =>
      alternatives.some(({role, position}) => role === "keeper" && keeper.position >= position));
  }
  for (const {sender, recipient, value} of linked.messages) {
    const bit = sendBool(roles[sender]);
    assert.equal(bit, value.Bool);
    if (recipient === "striker") {
      inbox.push(bit);
      assert.equal(canSwitch(), false);
    } else {
      commit(roles[recipient], recvBool, bit);
    }
    if (sender === "striker") assert.equal(pollVerdict(striker, inbox), undefined);
  }

  const goal = linked.participants.find(role => role.name === "striker").value.Bool;
  assert.deepEqual(decision.reports.map(report => report.values), disclose ? [[goal]] : []);
  const switched = canSwitch();
  assert.equal(decision.accepted, shouldSwitch);
  assert.equal(switched, shouldSwitch);
  if (switched) {
    striker.image = images["practice.kir"];
    striker.pc = decision.resume_pc;
  }

  assert.equal(pollVerdict(striker, inbox), goal);
  assert.equal(inbox.length, 0);
  for (const {name, value} of linked.participants) {
    const role = roles[name];
    commit(role, close);
    assert.equal(role.image.KotoOffer(role.pc), value.Bool ? 2 : 1);
  }
  console.log(`${name}: ${switched ? "switched" : "kept original"}, returned ${goal}`);
}

play("goal", "keeper.kir", true, true);
play("goal-without-report", "keeper.kir", false, false);
play("save", "striker.kir", true, false);
