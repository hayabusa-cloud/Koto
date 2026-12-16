// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from 'node:assert/strict'
import { readFileSync, writeFileSync } from 'node:fs'

const history = JSON.parse(readFileSync('score-events.json'))
const spec = JSON.parse(readFileSync('score-updates.json'))

// clients.sh generates the examples here, then runs the installed CLI
// before the clients read its tables.
function tables(name) {
  return JSON.parse(readFileSync(name + '.json')).updates
}

const budgets = [[1, 2], [1, 3], [2, 2]]

const bit = q => 1 << (q.token - 1)

// Exercise the compiler's tables independently of the exhaustive decoder.
// The receiver uses only public keys, its previous label and one symbol.
function channel({ columns, full, send }) {
  function first(mask) {
    let q
    for (const c of columns) {
      if (mask & bit(c) && (!q || c.rank < q.rank)) q = c
    }
    return q
  }
  const profile = live => first(live)?.before ?? full
  return (live, old, batch, record) => {
    if (!batch) return old
    const q = first(batch)
    const row = send.find(r => r.kept === record.kept && r.tag === record.tag)
    const symbol = row.symbols[columns.indexOf(q)]
    const before = profile(live)
    const after = profile(live & ~batch)
    const i = before.findIndex((previous, j) => previous === old && q.packet[j] === symbol)
    assert.ok(i >= 0)
    return after[i]
  }
}

function checkBatches(Score, tables, labels, lanes) {
  assert.equal(tables.feasible, true)
  assert.deepEqual(tables.cells, [0])
  assert.deepEqual(tables.full, labels[0])
  assert.equal(tables.columns.length, 3)
  assert.deepEqual(tables.needed.map(bit).sort(), [1, 2, 4])
  for (const q of tables.columns) {
    assert.equal(q.generation, 1)
    assert.equal(q.rank, q.token === 3 ? 3 : 1)
    assert.deepEqual(q.before, labels[bit(q)])
    assert.equal(new Set(q.packet).size, q.token === 3 ? 2 : 6)
  }
  const update = channel(tables)
  const reversed = channel({ ...tables, columns: [...tables.columns].reverse(),
    send: tables.send.map(row => ({ ...row, symbols: [...row.symbols].reverse() })) })
  for (const [turn, kept] of lanes.entries()) {
    const endpoint = new Score()
    for (const arg of [turn, 0, 0, 0, 0]) assert.equal(endpoint.KotoCommit(arg), 1)
    assert.equal(endpoint.KotoPosition(), 5)
    // Inspect the generated bank inside this test, then overwrite it.
    const values = tables.cells.map(i => endpoint.data[i])
    const row = tables.save.find(r => r.kept === kept && r.values.every((v, i) => v === values[i]))
    assert.ok(row.tag >= 0 && row.tag < spec.tags)
    const record = { kept, tag: row.tag }
    endpoint.data.fill(99)
    for (let live = 0; live < 8; live++) {
      for (let batch = 0; batch < 8; batch++) {
        const old = labels[live][turn]
        const next = update(live, old, batch, record)
        assert.equal(next, labels[live & ~batch][turn])
        assert.equal(reversed(live, old, batch, record), next)
        for (let more = 0; more < 8; more++) {
          assert.equal(update(live & ~batch, next, more, record), labels[live & ~(batch | more)][turn])
        }
      }
    }
  }
}

// Once the board settles, enumerate every binary or ternary packet
// assignment independently. Count distinct messages within each lane.
function possible(lanes, tags, symbols) {
  for (let code = 0; code < symbols ** lanes.length; code++) {
    const packet = lanes.map((_, i) => Math.floor(code / symbols ** i) % symbols)
    if ([0, 2, 4].some(i => packet[i] === packet[i + 1])) continue
    if (lanes.every(lane => new Set(packet.filter((_, i) => lanes[i] === lane)).size <= tags)) return true
  }
  return false
}

// Test the minimum repair against the offers of the compiled endpoint.
// Losing a grant can be invisible until another grant arrives.
function checkRepairs(table, offers, clockMatters) {
  // Vary the three original keys. All newer grants have arrived.
  const needed = table.needed.filter(q => q.generation === 1).reduce((mask, q) => mask | bit(q), 0)
  const masks = offers.map((_, i) => i)
  const subsets = mask => masks.filter(m => !(m & ~mask))
  function preserves(received, issued) {
    return masks.every(more => {
      const actual = offers[7 & ~(received | more)]
      const target = offers[7 & ~(issued | more)]
      return actual.every((v, x) => actual.every((w, y) => v !== w || target[x] === target[y]))
    })
  }
  let count = 0
  for (const issued of masks) {
    const choices = subsets(issued)
    for (const ack of choices) {
      const possible = choices.filter(m => (m & ack) === ack)
      const pending = (issued & needed) & ~ack
      for (const batch of choices) {
        const sufficient = possible.every(m => preserves(m | batch, issued))
        assert.equal(sufficient, (pending & ~batch) === 0)
        count++
      }
    }
  }
  assert.equal(count, 125)
  assert.deepEqual(offers[7], offers[3])
  assert.equal(preserves(0, 4), !clockMatters)
}

export function checkUpdates(Score, labels, lanes, offers) {
  const score = tables('score')
  checkBatches(Score, score, labels, lanes)
  checkRepairs(score, offers, true)
  for (const [tags, symbols] of budgets) {
    const result = tables(`lane-${tags}-${symbols}`)
    assert.equal(result.feasible, possible(lanes, tags, symbols))
    if (!result.feasible) continue
    const update = channel(result)
    for (const [x, kept] of lanes.entries()) {
      const { tag } = result.save.find(r => r.kept === kept && r.values[0] === x)
      assert.equal(update(4, labels[4][x], 4, { kept, tag }), labels[0][x])
    }
  }

  const large = tables('many')
  assert.equal(large.feasible, true)
  assert.equal(large.columns.length, 25)
  assert.equal(large.needed.length, 24)
  assert.ok(large.needed.every(q => q.token !== 3))
  assert.equal(new Set(large.needed.map(q => JSON.stringify(q))).size, 24)
  checkRepairs(large, offers.map(row => row.filter((_, i) => i % 2)), false)
  console.log('Checked 384 updates, 3072 pairs, 250 repairs, three lane budgets and 25 live requests.')
}

if (process.argv[2] === '--fixtures') {
  const waiting = structuredClone(history)
  for (const token of [1, 2]) {
    waiting.events.push({ kind: 'cqe', token, generation: 1, more: false })
  }
  writeFileSync('waiting.json', JSON.stringify(waiting))
  for (const [tags, symbols] of budgets) {
    const requests = [{ token: 3, generation: 1, symbols }]
    writeFileSync(`lane-${tags}-${symbols}-updates.json`, JSON.stringify({ ...spec, tags, requests }))
  }

  // The clock cannot hide a distinction when all three turns are ready.
  const requests = spec.requests.map(q => ({ ...q, symbols: q.token === 3 ? 1 : 3 }))
  for (let generation = 2; generation <= 23; generation++) {
    const key = { token: 1, generation }
    history.requests.push({ ...key, loans: ['board'] })
    history.events.push({ kind: 'admit', ...key })
    requests.push({ ...key, symbols: 3 })
  }
  const turns = spec.turns.filter(t => t.inputs[0] % 2)
  writeFileSync('many-events.json', JSON.stringify(history))
  writeFileSync('many-updates.json', JSON.stringify({ ...spec, turns, tags: 1, requests }))
}
