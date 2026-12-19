// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// This launcher exchanges addresses and checks exits. Only generated
// commands connect to one another or read and write game messages.
import assert from 'node:assert/strict'
import { execFileSync, spawn } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { createInterface } from 'node:readline'

const [provider, size = '64', pin] = process.argv.slice(2)
const count = Number(size)
assert(Number.isSafeInteger(count) && count >= 2)

// Sum the actual policies of the commands that will be installed.
// Keep control requests separate from ordinary requests.
function policy(role) {
  const source = readFileSync(role + '.go', 'utf8')
  const field = name => Number(source.match(new RegExp('\\b' + name + ':\\s*(\\d+),'))[1])
  const control = field('ControlReservations')
  const controlRequests = Number(source.match(/ControlReserve: urex.Resources\{Requests: (\d+)\}/)[1])
  return {
    ordinary: field('Reservations') - control, control,
    bytes: field('Bytes'), blocks: field('Blocks'), records: field('Records'), spans: field('Spans'),
    requests: field('Requests') - controlRequests, controlRequests,
    receipts: field('Receipts'), waiters: field('Waiters')
  }
}
const [table, relay, pass, ada, bo] = ['table', 'north', 'south', 'ada', 'bo'].map(policy)
assert.deepEqual(pass, ada)
assert.deepEqual(pass, bo)
const budget = Object.fromEntries(Object.keys(table).map(k =>
  [k, table[k] + (count - 2) * relay[k] + count * pass[k]]))

async function play(bids, tree, name) {
  assert.deepEqual(tree.flat(Infinity), bids)
  const running = new Set()
  const reports = []
  let stopped = false
  function stop() {
    stopped = true
    for (const child of running) child.kill()
  }
  const timer = setTimeout(stop, 60000)
  const start = async (name, args, parent) => {
    if (stopped) throw new Error('tournament stopped')
    if (parent) args.push(parent, 'listen://127.0.0.1:0')
    const child = spawn('./' + name, args, { stdio: ['ignore', 'pipe', 'inherit'] })
    running.add(child)
    const address = Promise.withResolvers()
    const result = Promise.withResolvers()
    const lines = []
    createInterface({ input: child.stdout }).on('line', line => {
      if (parent && !lines.length) address.resolve(line)
      lines.push(line)
    })
    child.once('error', err => result.resolve({ name, err }))
    child.once('close', code => {
      running.delete(child)
      if (parent && !lines.length) address.reject(new Error(name + ' failed to listen'))
      result.resolve({ name, code, lines, parent })
    })
    reports.push(result.promise)
    return parent ? address.promise : undefined
  }
  async function build(node, root) {
    if (!Array.isArray(node)) {
      const bid = node
      return start(['south', 'ada', 'bo'][bid], [], bid ? 'north' : 'table')
    }
    assert.equal(node.length, 2)
    const [a, b] = await Promise.all(node.map(child => build(child, false)))
    if (root) return start('table', ['north', a, 'south', b])
    return start('north', ['ada', a, 'bo', b], 'table')
  }
  try {
    await build(tree, true)
    const results = await Promise.all(reports)
    const winner = bids.find(x => x !== 0) ?? 0
    assert.equal(results.length, 2 * bids.length - 1)
    for (const { name, code, lines, parent, err } of results) {
      if (err) throw err
      assert.equal(code, 0, name)
      assert.equal(lines.length, parent ? 2 : 1, name)
      assert.equal(lines.at(-1), String(winner), name)
    }
    console.log(provider, bids.length, 'players,', results.length, 'commands,', name, 'winner', winner)
  } finally {
    clearTimeout(timer)
    stop()
  }
}

function split(xs, divisor) {
  if (xs.length === 1) return xs[0]
  const k = Math.max(1, Math.floor(xs.length / divisor))
  return [split(xs.slice(0, k), divisor), split(xs.slice(k), divisor)]
}

function select(bids, ready, deadline, room) {
  const seats = bids.map((v, i) => v + ':' + ready[i])
  return JSON.parse(execFileSync('elan', [
    'run', pin, 'lean', '-DwarningAsError=true', '--run', '../Select.lean',
    provider, String(deadline), JSON.stringify(room), ...seats
  ], { encoding: 'utf8' }))
}

const bids = Array.from({ length: count }, (_, i) => i < Math.floor(count / 3) ? 0 : 1 + (i % 2))
await play(bids, split(bids, 2), 'halves')
await play(bids, split(bids, 3), 'thirds')
const passes = Array(count).fill(0)
await play(passes, split(passes, 2), 'halves')

// A late seat forces a different shape. Refuse the tighter deadline
// before starting any game process.
const late = Math.ceil(Math.log2(count))
const ready = [late, ...Array(count - 1).fill(0)]
assert.deepEqual(select(bids, ready, late, budget), [late + 1, budget, null])
const short = { ...budget, receipts: budget.receipts - 1 }
assert.deepEqual(select(bids, ready, late + 1, short), [late + 1, budget, null])
const shifted = { ...budget, controlRequests: budget.controlRequests - 1, requests: budget.requests + 1 }
assert.deepEqual(select(bids, ready, late + 1, shifted), [late + 1, budget, null])
const [cost, reserved, plan] = select(bids, ready, late + 1, budget)
assert.deepEqual(reserved, budget)
assert.equal(cost, late + 1)
assert.equal(plan[0], bids[0])
await play(bids, plan, 'planned in ' + cost + ' with ' + reserved.receipts + ' receipts and ' +
  reserved.controlRequests + ' control requests')

// All earlier commands have drained. Replace the first player and
// give everyone the same readiness. Reuse the same compiled roles.
const replacement = [bids.find(x => x !== 0) === 1 ? 2 : 1, ...bids.slice(1)]
const [next, renewed, changed] = select(replacement, passes, late, budget)
assert.deepEqual(renewed, budget)
assert.equal(next, late)
await play(replacement, changed, 'new roster in ' + next)
