// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from "node:assert/strict";
import {once} from "node:events";
import {readFile} from "node:fs/promises";
import net from "node:net";

const [oldFile, newFile, trueClose, falseClose] = process.argv.slice(2);
if (!oldFile || !newFile || !trueClose) {
  throw new Error("usage: node relocate.mjs old.wasm new.wasm true-close-pc [false-close-pc]");
}
async function load(file) {
  const { instance } = await WebAssembly.instantiate(await readFile(file));
  return instance.exports;
}
const old = await load(oldFile);
const next = await load(newFile);

async function run(vote, destination) {
  const server = net.createServer({ allowHalfOpen: true });
  let client, peer;
  try {
    server.listen(0, "127.0.0.1");
    await once(server, "listening");
    const accepted = once(server, "connection");
    client = net.createConnection({ port: server.address().port, host: "127.0.0.1", allowHalfOpen: true });
    [peer] = await accepted;
    assert.equal(old.KotoOffer(0), 7);
    const incoming = once(client, "data");
    peer.write(Buffer.from([vote]));
    const slot = { payload: (await incoming)[0] };
    assert.deepEqual(slot.payload, Buffer.from([vote]));
    let pc = old.KotoNext(0, 1, slot.payload[0]);
    assert.equal(old.KotoOffer(pc), 4 + vote);
    const echoed = once(peer, "data");
    client.write(slot.payload);
    const [answer] = await echoed;
    assert.deepEqual(answer, slot.payload);
    pc = old.KotoNext(pc, 1, 0);
    assert.equal(old.KotoOffer(pc), 8);

    // The peer observes our FIN and deliberately holds its half open.
    const ours = once(peer, "end");
    const theirs = once(client, "end");
    client.end();
    await ours;
    assert.equal(client.readableEnded, false);
    assert.equal(old.KotoNext(pc, 0, 0), pc);
    assert.notEqual(destination, pc);
    assert.equal(next.KotoOffer(destination), 8);
    assert.equal(next.KotoNext(destination, 0, 0), destination);

    peer.end();
    await theirs;
    pc = next.KotoNext(destination, 1, 0);
    assert.equal(next.KotoOffer(pc), 9);
    slot.payload = null;
    pc = next.KotoNext(pc, 1, 0);
    assert.equal(next.KotoOffer(pc), 1 + vote);
    console.log(`vote=${Boolean(vote)} close resumed at ${destination}, peer FIN received, buffer released`);
  } finally {
    client?.destroy();
    peer?.destroy();
    server.close();
  }
}
await run(1, Number(trueClose));
if (falseClose !== undefined) await run(0, Number(falseClose));
