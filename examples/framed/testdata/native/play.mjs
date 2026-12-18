// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from 'node:assert/strict'
import { once } from 'node:events'
import { execFile } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { createServer } from 'node:net'
import { promisify } from 'node:util'

const [provider, order] = process.argv.slice(2)
const { Endpoint } = await import(`./${order}-north.ts`)
const guest = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(`${order}-south.wasm`)))
const players = [new Endpoint(), guest.exports]
const header = provider === 'framed' ? 1 : 0

// Each client owns a separate connection. A rank can cross read boundaries.
async function seat(player) {
  const server = createServer()
  server.listen(0, '127.0.0.1')
  await once(server, 'listening')
  const address = '127.0.0.1:' + server.address().port
  const played = once(server, 'connection').then(async ([socket]) => {
    server.close()
    socket.setTimeout(10000, () => socket.destroy(new Error('missing verdict')))
    assert.equal(player.KotoOffer(), 1)
    const bid = Buffer.alloc(header + 4, 4)
    bid.writeUInt32BE(player.KotoValue(), header)
    socket.write(bid)
    assert.equal(player.KotoPeer(), 1)
    assert.equal(player.KotoCommit(1, 0), 1)
    assert.equal(player.KotoOffer(), 2)
    const parts = []
    for await (const chunk of socket) parts.push(chunk)
    const reply = Buffer.concat(parts)
    assert.equal(reply.length, bid.length)
    if (header) assert.equal(reply[0], 4)
    const rank = reply.readUInt32BE(header)
    assert.equal(player.KotoPeer(), 1)
    assert.equal(player.KotoCommit(2, rank), 0)
    assert.equal(player.KotoCommit(1, rank), 1)
    assert.equal(player.KotoOffer(), 3)
    assert.equal(player.KotoPeer(), 0)
    assert.equal(player.KotoCommit(0, 0), 1)
    assert.equal(player.KotoOffer(), 0)
    return player.KotoValue()
  })
  return { address, played }
}

const [north, south] = await Promise.all(players.map(seat))
const command = promisify(execFile)('./table', ['south', south.address, 'north', north.address], {timeout: 15000})
const [a, b, { stdout }] = await Promise.all([north.played, south.played, command])
const winner = order === 'round' ? 1 : 2
assert.deepEqual([a, b, Number(stdout)], [winner, winner, winner])
console.log(provider, order, 'both clients and the table returned', winner)
