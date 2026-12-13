// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// Derive the observer from its answers. Only the host table sees the tag.
// The open striker can choose every shot, including histories that the
// fixed four-kick schedule never visits.
import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {mkdtempSync, readFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {fileURLToPath} from "node:url";

const work = mkdtempSync(join(tmpdir(), "koto-memory-"));
console.log("Role images and certificates in", work);
const source = name => fileURLToPath(new URL(name + ".koto", import.meta.url));
const koto = (command, ...args) => execFileSync("koto", [command, "-timeout", "8m", ...args], {
  cwd: work, stdio: ["ignore", "inherit", "inherit"],
});
async function compile(name) {
  const target = join(work, name + ".wasm");
  koto("target", "-o", target, source(name));
  const {instance} = await WebAssembly.instantiate(readFileSync(target));
  return instance.exports;
}
const keeper = await compile("keeper");
const referee = await compile("referee");
const detailed = await compile("score");
const output = join(work, "history.json");
koto("relocate", "-history", "-o", output, source("keeper"), source("score"));
const history = JSON.parse(readFileSync(output, "utf8"));
assert.deepEqual(history.map(row => row.length), [2, 2, 2, 2]);

const kicks = {
  events: [0, 1],
  views: {panel: window => window, final: window => window % 2},
  side: score => 2 * (score % 2),
  advance: (score, window, goal) => [(score + goal) % 4, (2 * window + goal) % 4],
};

// A different alphabet. Every player can challenge the current holder.
// Odd inputs transfer the baton. The panel records both challengers.
function relay(seats) {
  return {
    events: [...Array(2 * seats).keys()],
    views: {panel: window => window},
    side: () => 0,
    advance(holder, window, cmd) {
      const player = Math.floor(cmd / 2);
      return [cmd % 2 ? player : holder, (window % seats) * seats + player];
    },
  };
}

// Lock the last 0, 1 or 2 commits. A terminal reply belongs to the
// transition that delivers it.
function step(game, [phase, score, window], cmd, locks) {
  let answer = null;
  if (phase !== "done") {
    const [view, remaining] = phase.split(":");
    if (typeof cmd === "number") {
      [score, window] = game.advance(score, window, cmd);
      if (remaining === "1") {
        answer = game.views[view](window);
        phase = "done";
      } else if (remaining === "2") {
        phase = view + ":1";
      }
    } else if (cmd === "cancel" && remaining && Number(remaining) > locks[view]) {
      phase = "idle";
    } else if (phase === "idle" && cmd === "score") {
      answer = score;
      phase = "done";
    } else if (phase === "idle" && Object.hasOwn(locks, cmd)) {
      phase = cmd + ":2";
    }
  }
  return {next: [phase, score, window], answer};
}

function derive(game, locks) {
  const views = Object.keys(locks);
  const commands = [...game.events, "score", ...views, "cancel", "pending"];
  const phases = ["idle", ...views.flatMap(v => [v + ":2", v + ":1"]), "done"];
  // Close under every command, including repeated cancellation.
  const states = [], ids = new Map(), edges = [];
  function add(s) {
    const key = s.join("/");
    if (!ids.has(key)) {
      ids.set(key, states.length);
      states.push(s);
    }
    return ids.get(key);
  }
  add(["idle", 0, 0]);
  for (const s of states) {
    edges.push(commands.map(cmd => {
      const {next, answer} = step(game, s, cmd, locks);
      return [add(next), answer];
    }));
  }

  // Record only distinctions a future response can reveal. Keep phase
  // and keeper address available for free at each refinement.
  const addr = states.map(([phase, score]) => phase + "/" + game.side(score));
  let tags = states.map(() => 0);
  for (;;) {
    const cells = new Map();
    const next = edges.map((row, i) => {
      const key = JSON.stringify(row.map(([j, out]) => [out, addr[j], tags[j]]));
      if (!cells.has(addr[i])) cells.set(addr[i], new Map());
      const local = cells.get(addr[i]);
      if (!local.has(key)) local.set(key, local.size);
      return local.get(key);
    });
    if (next.every((v, i) => v === tags[i])) break;
    tags = next;
  }

  // Check that every reachable history in a cell gives the same row.
  const table = new Map();
  for (const [i, row] of edges.entries()) {
    const key = addr[i] + "/" + tags[i];
    const result = row.map(([j, out]) => [addr[j], tags[j], out]);
    if (table.has(key)) assert.deepEqual(table.get(key), result);
    table.set(key, result);
  }
  const widths = phases.map(p => 1 + Math.max(...tags.filter((_, i) => states[i][0] === p)));
  return {table, commands, widths, phases};
}

function commit(role, pc, offer, bit) {
  assert.equal(role.KotoOffer(pc), offer);
  assert.equal(role.KotoNext(pc, 0, 1 - bit), pc);
  return role.KotoNext(pc, 1, bit);
}

// Check a move at every poll boundary. Only the compact PC and tag
// are live in the tracker. The detailed PC is an independent oracle.
for (let word = 0; word < 256; word++) {
  let pc = 0, tag = 0, expected = 0, score = 0;
  for (let turn = 0; turn < 8; turn++) {
    const goal = word >> turn & 1;
    for (const bit of [0, goal]) {
      const cell = history[pc][tag];
      const dst = cell[0];
      assert.equal(dst, expected);
      assert.equal(detailed.KotoOffer(dst), keeper.KotoOffer(pc));
      assert.equal(keeper.KotoNext(pc, 0, 1 - bit), pc);
      assert.equal(detailed.KotoNext(dst, 0, 1 - bit), dst);
      pc = keeper.KotoNext(pc, 1, bit);
      tag = cell[1 + bit];
      expected = detailed.KotoNext(expected, 1, bit);
    }
    score = (score + goal) % 4;
    assert.equal(history[pc][tag][0], expected);
    // The four turn entries in this layout are ordered by goal count.
    assert.equal(expected, 2 * score);
  }
}
console.log("Exact score at every cut of all 256 eight-verdict histories.");

// Only a settled verdict counts. The score and window below are the test
// oracle. The observer is given just the current cell and command.
function replay({table, commands}, shots, lock, cancelAt) {
  let k = 0, r = 0, addr = "idle/0", tag = 0;
  let score = 0, window = 0, answer = null;
  function command(cmd) {
    [addr, tag, answer] = table.get(addr + "/" + tag)[commands.indexOf(cmd)];
    assert.equal(Number(addr.split("/")[1]), k);
  }
  function kick(shot) {
    const dive = keeper.KotoOffer(k) - 4;
    const goal = shot ^ dive;
    const held = [addr, tag];
    command("pending");
    assert.deepEqual([addr, tag], held);
    r = commit(referee, r, 7, shot);
    r = commit(referee, r, 7, dive);
    k = commit(keeper, k, 4 + dive, 0);
    r = commit(referee, r, 4 + goal, 0);
    r = commit(referee, r, 4 + goal, 0);
    k = commit(keeper, k, 7, goal);
    assert.equal(r, 0);
    command(goal);
    score = (score + goal) % 4;
    window = (2 * window + goal) % 4;
  }
  for (const shot of shots.slice(0, 3)) kick(shot);
  command("panel");
  if (cancelAt === "two") {
    command("cancel");
    if (lock < 2) {
      command("score");
      assert.equal(answer, score);
      return null;
    }
  }
  kick(shots[3]);
  assert.equal(answer, null);
  const cut = [addr, tag];
  if (cancelAt === "one") command("cancel");
  if (lock === 0 && cancelAt === "one") {
    command("score");
    assert.equal(answer, score);
  } else {
    kick(shots[4]);
    assert.equal(answer, window);
  }
  return cut;
}

for (const lock of [2, 1, 0]) {
  const observer = derive(kicks, {panel: lock});
  const {phases, widths} = observer;
  assert.deepEqual(widths, [2, lock < 2 ? 2 : 1, lock === 0 ? 4 : 2, 1]);
  console.log("Locked commits", lock, Object.fromEntries(phases.map((p, i) => [p, widths[i]])));
  const tagsAtZero = new Set();
  for (let i = 0; i < 32; i++) {
    const shots = Array.from({length: 5}, (_, j) => (i >> (4 - j)) & 1);
    for (const cancelAt of ["never", "two", "one"]) {
      const cut = replay(observer, shots, lock, cancelAt);
      if (cut?.[0] === "panel:1/0") tagsAtZero.add(cut[1]);
    }
  }
  assert.equal(tagsAtZero.size, lock === 0 ? 4 : 2);
}
console.log("288 runs agreed with the score and replay panel.");

// A second delayed view displays just the final verdict. Find the widest
// windows with two tags. The fully locked run gives the mandatory costs.
// Each phase too wide in the fully open run must be locked.
const closed = derive(kicks, {panel: 2, final: 2});
const open = derive(kicks, {panel: 0, final: 0});
assert.ok(Math.max(...closed.widths) <= 2);
const best = {panel: 0, final: 0};
for (const [i, phase] of open.phases.entries()) {
  if (open.widths[i] <= 2) continue;
  const [view, remaining] = phase.split(":");
  best[view] = Math.max(best[view], Number(remaining));
}
assert.deepEqual(best, {panel: 1, final: 0});
for (const panel of [0, 1, 2]) {
  for (const final of [0, 1, 2]) {
    const trial = derive(kicks, {panel, final});
    assert.equal(Math.max(...trial.widths) <= 2, panel >= best.panel && final >= best.final);
  }
}
console.log("Widest cancellation with two tags, locked commits", best, "(all 9 policies checked).");

for (const seats of [2, 3, 4, 8]) {
  const game = relay(seats);
  const [fixed, early, revocable] = [2, 1, 0].map(panel => derive(game, {panel}).widths);
  assert.deepEqual(fixed, [seats, 1, seats, 1]);
  assert.deepEqual(early, [seats, seats, seats, 1]);
  assert.deepEqual(revocable, [seats, seats, seats * seats, 1]);
  console.log(seats, "relay players, peak tag counts", Math.max(...fixed), Math.max(...early), Math.max(...revocable));
}
