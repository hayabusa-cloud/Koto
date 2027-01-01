// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { once } from 'node:events'
import { mkdtempSync, readFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { MessageChannel } from 'node:worker_threads'

// Use the same lineup as the Go service. Each port belongs to one peer
// for this round, so the payload needs no sender or session field.
const round = fileURLToPath(new URL('../framed/testdata/award/round.json', import.meta.url))
const link = ['link', '-timeout', '30m', '-protocol']
const { schedule } = JSON.parse(execFileSync('koto', [...link, round], { encoding: 'utf8' }))
const code = Object.fromEntries(schedule.filter(s => s.peer).map(s => [s.peer, s.peer_code]))
const work = mkdtempSync(join(tmpdir(), 'koto-ports-'))
console.log('Endpoints and certificates in', work)
async function endpoint(role, ext) {
  const file = join(work, role + '.' + ext)
  execFileSync('koto', [...link, '-role', role, '-o', file, round],
    { stdio: 'inherit' })
  if (ext === 'wasm') return (await WebAssembly.instantiate(readFileSync(file))).instance.exports
  const { Endpoint } = await import(pathToFileURL(file))
  return new Endpoint()
}

const table = await endpoint('table', 'ts')
const north = await endpoint('north', 'ts')
const south = await endpoint('south', 'wasm')

async function play(p, ports) {
  const buffers = new Map()
  while (p.KotoOffer() !== 0) {
    const peer = p.KotoPeer()
    const slot = p.KotoSlot()
    switch (p.KotoOffer()) {
      case 1: { // send
        const words = slot ? buffers.get(slot) : new Uint32Array(2)
        words.set([p.KotoExchange(), p.KotoValue()])
        ports[peer].postMessage(words) // copies the words before returning
        assert.equal(p.KotoCommitExchange(words[0], peer, 0), 1)
        continue
      }
      case 2: { // receive on the port bound to this peer
        const [[exchange, rank]] = await once(ports[peer], 'message')
        assert.equal(p.KotoCommitExchange(exchange, peer, rank), 1)
        continue
      }
      case 3: break // close
      case 4: assert.ok(buffers.delete(slot)); break
      case 5: buffers.set(slot, new Uint32Array(2)); break
      default: throw new Error('unexpected action in award round')
    }
    assert.equal(p.KotoCommit(0, 0), 1)
  }
  assert.equal(buffers.size, 0)
  return p.KotoValue()
}

const northLink = new MessageChannel()
const southLink = new MessageChannel()
try {
  // Submit south's bid first. The table still reads north's bid first.
  const result = await Promise.all([
    play(south, { [code.table]: southLink.port2 }),
    play(north, { [code.table]: northLink.port2 }),
    play(table, { [code.north]: northLink.port1, [code.south]: southLink.port1 }),
  ])
  assert.deepEqual(result, [1, 1, 1])
  console.log('Table and both players agree. Ada won.')
} finally {
  for (const { port1, port2 } of [northLink, southLink]) {
    port1.close()
    port2.close()
  }
}
