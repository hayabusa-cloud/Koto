// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {copyFileSync, mkdirSync, mkdtempSync, readFileSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {pathToFileURL} from "node:url";

const work = mkdtempSync(join(tmpdir(), "koto-gate-"));
console.log(`Room sources, lineups and generated endpoints: ${work}`);
const options = {cwd: work, encoding: "utf8", stdio: ["ignore", "pipe", "inherit"]};
function koto(command, ...args) {
  return execFileSync("koto", [command, "-timeout", "30m", ...args], options);
}

// The two choices are fixed player programs. Compile each once per platform
// and start a fresh instruction pointer for each player in every round.
const ts = {}, wasm = {};
for (const [choice, player] of [["sun", "left"], ["moon", "right"]]) {
  copyFileSync(join(import.meta.dirname, player + ".koto"), join(work, choice + ".koto"));
  koto("ir", "-o", choice + ".kir", choice + ".koto");
  koto("compile", "-o", choice + ".ts", choice + ".kir");
  koto("compile", "-o", choice + ".wasm", choice + ".kir");
  ts[choice] = await import(pathToFileURL(join(work, choice + ".ts")));
  const {instance} = await WebAssembly.instantiate(readFileSync(join(work, choice + ".wasm")));
  wasm[choice] = instance.exports;
}

// The expected answers come from the puzzle specification, independently
// of both the linked trace and the generated gate.
const cases = [
  {a: "sun",  b: "sun",  first: true,  second: false},
  {a: "sun",  b: "moon", first: false, second: true},
  {a: "moon", b: "sun",  first: false, second: true},
  {a: "moon", b: "moon", first: true,  second: false},
];
const source = readFileSync(new URL("gate.koto", import.meta.url), "utf8");
const sendFalse = 4, receiveBool = 7, close = 8, returnFalse = 1, returnTrue = 2;
for (const room of ["first", "second"]) {
  const dir = join(work, room);
  mkdirSync(join(dir, "endpoint"), {recursive: true});
  const gate = room === "first" ? source : source.replace("sunA == sunB", "sunA != sunB");
  writeFileSync(join(dir, "gate.koto"), gate);
  const local = JSON.parse(koto("check", "-json", `${room}/gate.koto`));
  assert.equal(local.result_type, "Bool", room);
  assert.equal(local.residual.HasSession, false, room);
  koto("ir", "-o", `${room}/gate.kir`, `${room}/gate.koto`);

  // Match each choice and each reply to its route. Equal replies alone
  // cannot tell us which player received a message.
  for (const row of cases) {
    const {a, b} = row;
    const expected = row[room];
    const file = `${room}/${a}-${b}.json`;
    const roles = [
      {name: "gate", source: "gate.kir", peers: ["a", "b", "a", "b"]},
      {name: "a", source: `../${a}.kir`},
      {name: "b", source: `../${b}.kir`},
    ];
    writeFileSync(join(work, file), JSON.stringify({format: "koto/link/1", roles}, null, 2) + "\n");
    const report = JSON.parse(koto("link", file));
    assert.deepEqual(report.messages.map(m => [m.sender, m.recipient, m.value.Bool]), [
      ["a", "gate", a === "sun"], ["b", "gate", b === "sun"],
      ["gate", "a", expected], ["gate", "b", expected],
    ], file);
    assert.deepEqual(report.participants.map(p => p.value.Bool), [expected, expected, expected], file);
  }

  koto("compile", "-o", `${room}/endpoint/gate.go`, `${room}/gate.kir`);
  copyFileSync(join(import.meta.dirname, "testdata/gate/main.go"), join(dir, "main.go"));
  writeFileSync(join(dir, "go.mod"), "module example.com/room\n\ngo 1.27\n");
  // The generated module is independent of the caller's Go workspace.
  execFileSync("go", ["-C", dir, "build", "-o", "gate", "main.go"], {
    ...options, env: {...process.env, GOWORK: "off"},
  });

  // Drive the generated code with actual client choices and gate replies.
  // The expected column is only used for assertions.
  for (const row of cases) {
    const players = [ts[row.a], wasm[row.b]];
    const label = `${room} ${row.a} ${row.b}`;
    // Send offers 4 and 5 encode false and true. The gate receives 0 and 1.
    const choices = players.map(player => player.KotoOffer(0) - sendFalse);
    assert.deepEqual(choices, [Number(row.a === "sun"), Number(row.b === "sun")], label);
    const answers = JSON.parse(execFileSync(join(dir, "gate"), [JSON.stringify(choices)], options));
    const expected = row[room];
    assert.deepEqual(answers, [expected, expected, expected], label);
    for (const [i, player] of players.entries()) {
      let pc = player.KotoNext(0, 1, 0);
      assert.equal(player.KotoOffer(pc), receiveBool, label);
      pc = player.KotoNext(pc, 1, Number(answers[i]));
      assert.equal(player.KotoOffer(pc), close, label);
      pc = player.KotoNext(pc, 1, 0);
      assert.equal(player.KotoOffer(pc), expected ? returnTrue : returnFalse, label);
    }
    console.log(label, answers[2] ? "open" : "closed");
  }
}
