import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { Endpoint } from './client.js'
import { Endpoint as Score } from './score.js'
import { checkPredictions } from './predictions.mjs'
import { checkUpdates } from './updates.mjs'
import { checkHandoff } from './handoff.mjs'

const mod = await WebAssembly.compile(readFileSync('client.wasm'))
for (const create of [() => new Endpoint(), () => new WebAssembly.Instance(mod).exports]) {
  for (let r = 0; r < 7; r++) {
    const c = create()
    const v = [0, 0, 0, 1, 1, 2, 2][r]
    for (const [i, op] of [2, 7, 1, 3, 4, 0].entries()) {
      assert.equal(c.KotoPosition(), i)
      assert.equal(c.KotoOffer(), op)
      assert.equal(c.KotoSlot(), [0, 1, 1, 0, 1, 0][i])
      assert.equal(c.KotoSize(), [7, 0, 3, 0, 0, 3][i])
      assert.equal(c.KotoValue(), [0, 0, v, 0, 0, v][i])
      assert.equal(c.KotoCommit(r), Number(i < 5))
    }
  }
  const bad = create()
  assert.equal(bad.KotoCommit(7), 0)
  assert.equal(bad.KotoCommit(0), 0)
  assert.equal(bad.KotoPosition() >>> 0, 0xffffffff)
}

// The host withholds a release while any request borrows its slot.
// Compare every visible offer up to and including the blocked one.
function score(turn, live) {
  const s = new Score()
  for (const op of [2, 5, 5, 1, 1]) {
    assert.equal(s.KotoOffer(), op)
    assert.equal(s.KotoCommit(op === 2 ? turn : 0), 1)
  }
  const trace = []
  for (const [op, slot, value] of [
    [4, 1, 0], [1, 0, turn >> 1], [4, 2, 0], [3, 0, 0], [0, 0, turn & 1],
  ]) {
    const view = [s.KotoOffer(), s.KotoSlot(), s.KotoSize(), s.KotoValue()]
    assert.deepEqual(view, [op, slot, op === 1 ? 3 : op === 0 ? 2 : 0, value])
    trace.push(view)
    if (op === 4 && (live & (slot === 1 ? 3 : 4))) break
    assert.equal(s.KotoCommit(0), Number(op !== 0))
  }
  return trace
}

// Two requests borrow the board (bits 0 and 1), one the clock (bit 2).
const [labels, updates, rows, lanes, predictions] = JSON.parse(readFileSync('labels.json', 'utf8'))
assert.equal(labels.length, 8)
const offers = []
for (let live = 0; live < 8; ++live) {
  const views = Array.from({ length: 6 }, (_, turn) => JSON.stringify(score(turn, live)))
  offers.push(views)
  const distinct = [...new Set(views)]
  assert.equal(distinct.length, live & 3 ? 1 : live & 4 ? 3 : 6)
  assert.deepEqual(labels[live], views.map(view => distinct.indexOf(view)))
}
checkPredictions(offers, predictions)
checkHandoff(Score, offers)

// Load the worker's tables independently of the turns and sender.
assert.equal(rows.length, 8)
const decoders = rows.map(batch => {
  assert.equal(batch.length, 8)
  return batch.map(table => {
    const decoder = new Map(table.map(([old, symbol, next]) => [`${old},${symbol}`, next]))
    assert.equal(decoder.size, table.length)
    return decoder
  })
})
function receive(live, old, batch, symbol) {
  return decoders[batch][live].get(`${old},${symbol}`)
}

// Only the owner knows the turn. Only the worker knows which earlier
// batches it received. Its new label suffices for the next update.
assert.equal(updates.length, 8)
for (const [batch, symbols] of updates.entries()) {
  assert.equal(symbols.length, 6)
  let needed = 0
  for (let live = 0; live < 8; ++live) {
    const after = labels[live & ~batch]
    const possible = new Set()
    const groups = new Map()
    for (const [turn, previous] of labels[live].entries()) {
      possible.add(`${previous},${symbols[turn]}`)
      const next = receive(live, previous, batch, symbols[turn])
      assert.equal(next, after[turn])
      for (const [more, extra] of updates.entries()) {
        assert.equal(receive(live & ~batch, next, more, extra[turn]), labels[live & ~(batch | more)][turn])
      }
      if (!groups.has(previous)) groups.set(previous, new Set())
      groups.get(previous).add(after[turn])
    }
    assert.deepEqual(new Set(decoders[batch][live].keys()), possible)
    for (const group of groups.values()) needed = Math.max(needed, group.size)
  }
  // Count distinguishable next answers independently across all priors.
  assert.deepEqual([...new Set(symbols)].sort(), Array.from({ length: needed }, (_, i) => i))
  assert.equal(needed, batch & 3 ? 6 : batch & 4 ? 2 : 1)
}

// The board has cleared. Sending the lane lets a worker that knows the
// move recover the ready bit. Try every binary encoding of those lanes.
assert.deepEqual(lanes, [0, 1, 1, 2, 2, 0])
for (const [turn, lane] of lanes.entries()) {
  const move = labels[4][turn]
  const ready = (lane + 3 - move) % 3
  assert.equal(receive(4, move, 4, ready), labels[0][turn])
}
for (let code = 0; code < 8; ++code) {
  const pairs = lanes.map((lane, turn) => [labels[4][turn], (code >> lane) & 1].join(','))
  assert.ok(new Set(pairs).size < new Set(labels[0]).size)
}
checkUpdates(Score, labels, lanes, offers)
