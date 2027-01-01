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
const lineup = { players: count, tables: 1, relays: count - 2 }
function charge({ players, tables, relays }) {
  return Object.fromEntries(Object.keys(table).map(k =>
    [k, tables * table[k] + relays * relay[k] + players * pass[k]]))
}
const budget = charge(lineup)
const units = players => charge({ players, tables: 0, relays: 0 })

// Partition the local processes by host. Check the actual generated
// policies against each allocation before starting even the first child.
function provision(limits, jobs) {
  assert.equal(jobs.length, limits.length)
  const hosts = limits.map(() => new Set())
  const slots = { players: [], tables: [], relays: [] }
  for (const [i, group] of jobs.entries()) {
    for (const [k, need] of Object.entries(charge(group))) {
      assert(need <= limits[i][k], 'host ' + i + ' lacks ' + k)
    }
    for (const kind of Object.keys(slots)) slots[kind].push(...Array(group[kind]).fill(hosts[i]))
  }
  for (const kind of Object.keys(slots)) assert.equal(slots[kind].length, lineup[kind])
  return { hosts, slots }
}

async function play(bids, tree, name, limits = [budget], jobs = [lineup]) {
  assert.deepEqual(tree.flat(Infinity), bids)
  const { hosts, slots } = provision(limits, jobs)
  const reports = []
  let stopped = false
  function stop() {
    stopped = true
    for (const running of hosts) for (const child of running) child.kill()
  }
  const timer = setTimeout(stop, 60000)
  const start = async (name, args, parent) => {
    if (stopped) throw new Error('tournament stopped')
    const running = (name === 'table' ? slots.tables : name === 'north' ? slots.relays : slots.players).pop()
    assert(running, 'unassigned ' + name)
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
    for (const group of Object.values(slots)) assert.equal(group.length, 0)
    const results = await Promise.all(reports)
    const winner = bids.find(x => x !== 0) ?? 0
    assert.equal(results.length, 2 * bids.length - 1)
    for (const { name, code, lines, parent, err } of results) {
      if (err) throw err
      assert.equal(code, 0, name)
      assert.equal(lines.length, parent ? 2 : 1, name)
      assert.equal(lines.at(-1), String(winner), name)
    }
    console.log(provider, bids.length, 'players,', results.length, 'commands,', hosts.length,
      hosts.length === 1 ? 'partition,' : 'partitions,', name, 'winner', winner)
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
assert.deepEqual(select(bids, ready, late, [budget]), [late + 1, budget, null])
const short = { ...budget, receipts: budget.receipts - 1 }
assert.deepEqual(select(bids, ready, late + 1, [short]), [late + 1, budget, null])
const shifted = { ...budget, controlRequests: budget.controlRequests - 1, requests: budget.requests + 1 }
assert.deepEqual(select(bids, ready, late + 1, [shifted]), [late + 1, budget, null])

// Equal totals. Each relay takes three units on one host. Four isolated
// units cannot seat the table, but two pairs can.
const groups = Array(count - 2).fill(units(4))
const fragmented = [...groups, pass, pass, pass, pass]
const hosts = [...groups, units(2), units(2)]
const stranded = structuredClone(hosts)
stranded.at(-2).controlRequests--
stranded.at(-1).controlRequests++
for (const limits of [fragmented, stranded, hosts]) {
  for (const k of Object.keys(budget)) assert.equal(limits.reduce((s, b) => s + b[k], 0), budget[k])
}
assert.deepEqual(select(bids, ready, late + 1, fragmented), [late + 1, budget, null])
assert.deepEqual(select(bids, ready, late + 1, stranded), [late + 1, budget, null])
if (count > 2) {
  const noRelayFits = Array(2 * (count - 1)).fill(units(2))
  assert.deepEqual(select(bids, ready, late + 1, noRelayFits), [late + 1, budget, null])
}
const [cost, reserved, [plan, jobs]] = select(bids, ready, late + 1, hosts)
assert.deepEqual(reserved, budget)
assert.equal(cost, late + 1)
assert.equal(plan[0], bids[0])
await play(bids, plan, 'planned in ' + cost + ' with ' + reserved.receipts + ' receipts and ' +
  reserved.controlRequests + ' control requests', hosts, jobs)

// All earlier commands have drained. Replace the first player and
// give everyone the same readiness. Reuse the same compiled roles.
const replacement = [bids.find(x => x !== 0) === 1 ? 2 : 1, ...bids.slice(1)]
const moved = [units(4 * count - 6), units(2)]
const [next, renewed, [changed, reassigned]] = select(replacement, passes, late, moved)
assert.deepEqual(renewed, budget)
assert.equal(next, late)
await play(replacement, changed, 'new roster in ' + next, moved, reassigned)
