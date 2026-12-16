// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from 'node:assert/strict'
import { readFileSync, writeFileSync } from 'node:fs'

const read = name => JSON.parse(readFileSync(name + '.json'))
const triangle = read('handoff')

// The second scoreboard's move is all the sender retains. The receiver
// knows the first move and wants to recover its ready bit.
const [first, second] = triangle.ports
const cases = {
  handoff: [triangle, 3, true],
  detail: [{ ...triangle, ports: [{ ...first, stored: first.target }, { ...second, stored: undefined }] }, 2, false],
  silent: [{ ...triangle, ports: [{ ...first, known: first.target }, second] }, 1, true],
  conflict: [{ ...triangle, turns: [...triangle.turns, [[1], [0]]] }, 0],
}

// Add Red to the first player's menu. The old two-symbol code groups
// the second player's Red and Blue moves together. Represent just that
// bit by Red or Scout on the second board, keeping the recorded pair.
cases.before = [{ ...triangle, turns: triangle.turns.slice(2) }, 2, true]
cases.discarded = [{ ...triangle, turns: triangle.turns.map(([a, [b]]) => [a, [b === 2 ? 0 : b]]) }, 0]

// A third worker has kept only whether the other two players agree.
// The recorded turn must remain possible when the rule changes.
const board = { source: first.source, events: first.events }
const team = {
  format: triangle.format,
  ports: [{ ...board, known: first.target }, { ...board, target: first.target }, { ...board, stored: first.target }],
  turns: [[[4], [4], [5]], [[4], [5], [4]], [[5], [4], [4]], [[5], [5], [5]]],
}
cases.agree = [team, 2, true]
cases.uncertain = [{ ...team, turns: [...team.turns, [[5], [4], [5]]] }, 0]

// The second ready bit selects the rule and is private to the sender.
// A new Blue observation reverses the answer. Scout stays unchanged.
// Old wire names 0 and 1 selected Blue and Scout respectively.
const fresh = [[[2], [5]], [[3], [3]], [[4], [3]], [[5], [5]]]
const pending = [[[2], [2]], [[4], [2]], [[3], [4]], [[5], [4]]]
for (let d = 0; d <= 2; d++) {
  const ports = [first, { ...second, stored: first.target }]
  const turns = [...fresh, ...pending.slice(0, 2 * d)]
  cases['overlap' + d] = [{ ...triangle, ports, turns }, 2 + d, true]

  // A pending delivery already carries its wire number. The fresh sender
  // needs only the move, even when a delayed turn has the same move.
  const old = pending.slice(0, 2 * d).map((turn, i) => ({ turn, symbol: i >> 1 }))
  cases['flight' + d] = [{ ...triangle, turns: fresh, pending: old }, 2 + d, true]
}

// The same joint turn can be fresh and have two old names.
cases.sparse = [{ ...triangle, pending: [7, 1].map(symbol => ({ turn: [[2], [2]], symbol })) }, 8, true]
cases.clash = [{ ...triangle, turns: fresh, pending: [
  { turn: [[2], [2]], symbol: 0 }, { turn: [[3], [4]], symbol: 0 },
] }, 0]
// At range two each fresh move must choose a different number. With a
// third available, a constant fresh message works for both receiver moves.
cases.forced = [{ ...triangle, turns: [[[2], [3]], [[5], [5]]], pending: [
  { turn: [[3], [2]], symbol: 0 }, { turn: [[4], [4]], symbol: 1 },
] }, 2, false]

// The first two old turns both carry symbol 0. An earlier receipt
// excludes turn 1. After both sends it can no longer exclude either.
function traffic(input, events) {
  const { pending: messages, ...spec } = input
  return { ...spec, traffic: { messages, events } }
}
const firstSend = { send: 1 }, secondSend = { send: 0 }, either = { retire: [0, 1] }
const [one] = cases.flight1
cases.early = [traffic(one, [firstSend, either, secondSend]), 2, true, [0]]
cases.late = [traffic(one, [firstSend, secondSend, either]), 3, true, [0, 1]]
cases.reassigned = [traffic(one, [firstSend, secondSend, either, { retire: [0] }]), 2, true, []]
// One old reply per number remains. Either receiver move is possible.
cases.live = [traffic(cases.flight2[0], [
  { send: 0 }, { send: 1 }, either, { send: 2 }, { send: 3 }, { retire: [2, 3] },
]), 4, true, [0, 1, 2, 3]]
cases.live[0].traffic.reports = [[0, 1], [2, 3]]
cases.live[0].traffic.additional_reports = [[0], [1], [2], [3]]
// Exactly one answer remains, but no single decoder covers both possibilities.
cases.ambiguous = [traffic(cases.clash[0], [firstSend, secondSend, either]), 0, undefined, [0, 1]]

if (process.argv[2] === '--fixtures') {
  for (const [name, [input]] of Object.entries(cases)) {
    if (name !== 'handoff') writeFileSync(name + '.json', JSON.stringify(input))
  }
}

// Enumerate partitions of the actual sender records without relying on
// Koto's graph, labels, search order or lower bound.
function partitions(keys, labels = [], next = 0) {
  if (keys.length === labels.length) return [labels]
  const prior = keys.indexOf(keys[labels.length])
  if (prior < labels.length) return partitions(keys, [...labels, labels[prior]], next)
  const all = []
  for (let i = 0; i <= next; i++) all.push(...partitions(keys, [...labels, i], Math.max(i + 1, next)))
  return all
}

const key = JSON.stringify
const determines = (a, b) => a.every((x, i) => a.every((y, j) => x !== y || b[i] === b[j]))

function labels(turns, ports, role, offers) {
  const columns = ports.map((p, i) => {
    if (!p[role]) return turns.map(() => 0)
    const live = p[role].reduce((m, q) => m & ~(1 << (q.token - 1)), 7)
    const views = turns.map(row => offers[live][row[i][0]])
    const names = [...new Set(views)]
    return views.map(v => names.indexOf(v))
  })
  return turns.map((_, j) => columns.map(col => col[j]))
}

function save(Score, turn, port) {
  const endpoint = new Score()
  for (const op of [2, 5, 5, 1, 1]) {
    assert.equal(endpoint.KotoOffer(), op)
    assert.equal(endpoint.KotoCommit(op === 2 ? turn : 0), 1)
  }
  const bank = port.cells.map(i => endpoint.data[i])
  const matches = port.save.filter(row => key(row.values) === key(bank))
  assert.equal(matches.length, 1)
  endpoint.data.fill(99)
  return matches[0]
}

// The receiver knows the ordered pair now and may lose it later.
// A move is the observable offer after the board is released. The
// sender also knows which side was selected, even for equal moves.
function retention(offers) {
  const records = partitions(offers[0])
  const moves = offers[4]
  assert.equal(records.length, 203)
  const wires = records.filter(f => {
    for (let i = 0; i < 6; i += 2) {
      for (let j = 1; j < 6; j += 2) {
        if (moves[i] !== moves[j] && f[i] === f[j]) return false
      }
    }
    return true
  })
  const cost = new Map()
  for (const saved of records) {
    if (!determines(saved, moves)) continue
    const n = new Set(saved).size
    for (const f of wires) {
      if (!determines(saved, f)) continue
      cost.set(n, Math.min(cost.get(n) ?? Infinity, new Set(f).size))
    }
  }
  assert.deepEqual([...cost].sort(), [[3, 3], [4, 3], [5, 3], [6, 2]])
}

// Enumerate all wire assignments, including gaps and reuse of old names.
// Above the last old number, one new number per record always suffices
// unless the fresh records or the old replies already contradict each other.
function minimum(keys, pins, decodes) {
  const unique = [...new Set(keys)]
  const start = Math.max(-1, ...pins) + 1
  for (let k = start; k <= start + unique.length; k++) {
    for (let n = 0; n < k ** unique.length; n++) {
      const f = keys.map(x => Math.floor(n / k ** unique.indexOf(x)) % k)
      if (decodes([...f, ...pins])) return k
    }
  }
  return 0
}

export function checkHandoff(Score, offers) {
  retention(offers)
  for (const [name, [spec, symbols, least, indices]] of Object.entries(cases)) {
    const { plan, extension_total } = read(name + '-result')
    // The live checkpoint converts, but its two old groups hide multiplicities.
    assert.equal(extension_total, name === 'live' ? false : undefined, name)
    assert.deepEqual(plan.pending_indices, indices, name)
    const old = spec.traffic ? indices.map(i => spec.traffic.messages[i]) : spec.pending ?? []
    const pins = old.map(r => r.symbol)
    const turns = [...spec.turns, ...old.map(r => r.turn)]
    const n = spec.turns.length
    const [s, a, t] = ['stored', 'known', 'target'].map(role => labels(turns, spec.ports, role, offers))
    assert.deepEqual(plan.views, turns.map((_, i) => ({ stored: s[i], known: a[i], target: t[i] })))
    const keys = s.slice(0, n).map(x => key(x))
    const decodes = f => determines(f.map((m, i) => key([a[i], m])), t.slice(0, f.length).map(x => key(x)))
    const valid = partitions(keys).filter(decodes)
    const optimum = minimum(keys, pins, decodes)
    assert.equal(optimum, symbols, name)
    assert.equal(plan.feasible, symbols !== 0, name)
    if (!plan.feasible) {
      const [x, y] = plan.collision
      if (x < n) {
        assert.ok(y < n)
        assert.deepEqual(s[x], s[y])
      } else {
        assert.ok(y >= n)
        assert.equal(pins[x - n], pins[y - n])
      }
      assert.deepEqual(a[x], a[y])
      assert.notDeepEqual(t[x], t[y])
      assert.equal(plan.send, undefined)
      continue
    }
    const width = Math.max(...a.map(k => new Set(t.flatMap((v, i) => key(k) === key(a[i]) ? [key(v)] : [])).size))
    assert.equal(plan.lower_bound, Math.max(width, ...pins.map(m => m + 1)))
    assert.equal(plan.symbols, symbols)
    const send = new Map(plan.send.map(r => [key(r.stored), r.symbol]))
    const receive = new Map(plan.receive.map(r => [key([r.known, r.symbol]), r.target]))
    assert.equal(send.size, plan.send.length)
    assert.equal(send.size, new Set(keys).size)
    assert.equal(receive.size, plan.receive.length)
    const chosen = turns.map((turn, i) => {
      const saved = turn.map(([input], j) => save(Score, input, plan.ports[j]))
      const stored = saved.map(r => r.stored)
      const known = saved.map(r => r.known)
      assert.deepEqual(stored, s[i])
      assert.deepEqual(known, a[i])
      const msg = i < n ? send.get(key(stored)) : pins[i - n]
      assert.ok(Number.isInteger(msg) && msg >= 0 && msg < symbols)
      assert.deepEqual(receive.get(key([known, msg])), t[i])
      return msg
    })
    assert.equal(plan.least, valid.every(f => determines(f, chosen.slice(0, n))))
    assert.equal(plan.least, least)
    if (name === 'flight1') {
      // With 1 retired, the solver can reuse it. A late 1 meant ready
      // for either move, so this plan would misread at least one answer.
      assert.ok([1, 3].some(i => key(receive.get(key([a[i], 1]))) !== key(t[i])))
    }
    if (name === 'forced') assert.ok(decodes([2, 2, ...pins]))
    if (name === 'before') {
      // The masks put Blue, Scout, Red, Scout in this order.
      assert.equal(chosen[0], chosen[2])
      assert.notEqual(chosen[0], chosen[1])
    }
  }
  for (const [traffic, direct] of [['late', 'flight1'], ['reassigned', 'flight0'], ['live', 'flight2'], ['ambiguous', 'clash']]) {
    assert.deepEqual(read(traffic + '-result').plan, {
      ...read(direct + '-result').plan, pending_indices: cases[traffic][3],
    })
  }
  console.log(`Checked local capture, minimum ranges, least information and conflicts on ${Object.keys(cases).length} populations and all 203 partitions.`)
}
