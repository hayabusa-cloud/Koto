// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {once} from "node:events";
import {mkdtempSync, readFileSync} from "node:fs";
import net from "node:net";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {pathToFileURL} from "node:url";

const work = mkdtempSync(join(tmpdir(), "koto-echo-"));
console.log(`Endpoints and resume tables in ${work}`);
function koto(command, ...args) {
  execFileSync("koto", [command, "-timeout", "8m", ...args],
    {cwd: work, stdio: ["ignore", "ignore", "inherit"]});
}

const original = join(import.meta.dirname, "echo.kir");
koto("compile", "-o", "echo.ts", original);
const old = await import(pathToFileURL(join(work, "echo.ts")));
const returnFalse = 1, sendFalse = 4, receiveBool = 7, close = 8, releasePayload = 9;

for (const name of ["relocated", "revised"]) {
  const image = join(import.meta.dirname, `echo-${name}.kir`);
  koto("compile", "-o", name + ".wasm", image);
  koto("relocate", "-o", name + ".json", original, image);
  const {instance} = await WebAssembly.instantiate(readFileSync(join(work, name + ".wasm")));
  const resume = JSON.parse(readFileSync(join(work, name + ".json"), "utf8"));
  for (const vote of [1, 0]) {
    const {from, at, switched, result} = await run(vote, instance.exports, resume);
    // Only the revised worker changes the result of a false vote.
    assert.equal(switched, name === "relocated" || vote === 1);
    assert.equal(result, vote);
    const action = switched ? `switch to WebAssembly at ${at}` : "stay in TypeScript";
    console.log(`${name}: vote=${Boolean(vote)}, close at ${from}, ${action}, returned ${Boolean(result)}`);
  }
}

async function run(vote, replacement, resume) {
  const server = net.createServer({ allowHalfOpen: true });
  let client, peer;
  try {
    server.listen(0, "127.0.0.1");
    await once(server, "listening");
    const accepted = once(server, "connection");
    client = net.createConnection({ port: server.address().port, host: "127.0.0.1", allowHalfOpen: true });
    [peer] = await accepted;
    assert.equal(old.KotoOffer(0), receiveBool);
    const incoming = once(client, "data");
    peer.write(Buffer.from([vote]));
    const slot = { payload: (await incoming)[0] };
    assert.deepEqual(slot.payload, Buffer.from([vote]));
    const send = old.KotoNext(0, 1, slot.payload[0]);
    assert.equal(old.KotoOffer(send), sendFalse + vote);
    const echoed = once(peer, "data");
    client.write(slot.payload);
    const [answer] = await echoed;
    assert.deepEqual(answer, slot.payload);
    const from = old.KotoNext(send, 1, 0);
    assert.equal(old.KotoOffer(from), close);

    // The peer observes our FIN and deliberately holds its half open.
    const ours = once(peer, "end");
    const theirs = once(client, "end");
    client.end();
    await ours;
    assert.equal(client.readableEnded, false);
    assert.equal(old.KotoNext(from, 0, 0), from);

    // Only the worker and its counter can change. The host still owns
    // the pending close and the payload on this connection.
    const destination = resume[from];
    const [active, at] = destination === null ? [old, from] : [replacement, destination];
    assert.equal(active.KotoOffer(at), close);
    assert.equal(active.KotoNext(at, 0, 0), at);

    peer.end();
    await theirs;
    const release = active.KotoNext(at, 1, 0);
    assert.equal(active.KotoOffer(release), releasePayload);
    slot.payload = null;
    const done = active.KotoNext(release, 1, 0);
    return {from, at, switched: active === replacement, result: active.KotoOffer(done) - returnFalse};
  } finally {
    client?.destroy();
    peer?.destroy();
    server.close();
  }
}
