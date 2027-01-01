// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

// One generated endpoint per actor. Only the two top links use sockets.
// Inside each group an exchange copies one rank before its sender advances.
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { once } from 'node:events'
import { readFileSync, writeFileSync } from 'node:fs'
import { createServer } from 'node:net'
import { createInterface } from 'node:readline'
import { Endpoint } from './north.ts'

const [provider, pin] = process.argv.slice(2)
const framed = provider === 'framed'
const seats = Array.from({ length: 64 }, (_, id) => ({
  player: { id, bid: id === 60 ? 1 : id === 61 ? 2 : 0 }
}))

// Number the inner relays after their children. A shared left subtree
// then keeps its identities as the north group grows.
function network(northSize, balanced = true) {
  let fresh = seats.length + 2
  function group(xs, id) {
    if (xs.length === 1) return structuredClone(xs[0])
    const k = balanced ? Math.floor(xs.length / 2) : xs.length - 1
    const left = group(xs.slice(0, k))
    const right = group(xs.slice(k))
    return { relay: { id: id ?? fresh++, left, right } }
  }
  return { north: group(seats.slice(0, northSize), seats.length), south: group(seats.slice(northSize), seats.length + 1) }
}

// Rotate ((a, b), c) to (a, (b, c)) without changing the seat order.
function rotate(g) {
  const r = g.relay
  const l = r.left.relay
  r.left = l.left
  r.right = { relay: { id: l.id, left: l.right, right: r.right } }
}

function check(file, ...args) {
  return JSON.parse(execFileSync('elan', [
    'run', pin, 'lean', '-DwarningAsError=true', '--run', 'CheckCut.lean', file, ...args
  ], { encoding: 'utf8' }))
}

const opening = network(60, false)
const old = network(62, false)
const actors = new Map()
const identity = new WeakMap()
const bids = []
const inputs = new Map()
let sends = 0

// Bind each template port once. Regrouping changes which instance is at
// the other end. The bid and award always come from the live sender.
const { schedule } = JSON.parse(readFileSync('schedule.json', 'utf8'))
function port(role, peer) {
  const pair = schedule.filter(s => s.role === role && s.peer === peer)
  const send = pair.find(s => s.action.startsWith('send.'))
  const recv = pair.find(s => s.action.startsWith('recv.'))
  assert.ok(pair.length === 2 && send && recv, `${role} and ${peer} must exchange one bid and one award`)
  return { send, recv }
}

const players = [['south', 'table'], ['ada', 'north'], ['bo', 'north']].map(([role, peer]) => ({
  module: new WebAssembly.Module(readFileSync(role + '.wasm')),
  ...port(role, peer)
}))
const parent = port('north', 'table')
const leftChild = port('north', 'ada')
const rightChild = port('north', 'bo')

// Read the next instruction of each relay. A finished relay has sent
// both awards. Keep the chronological history separate for offline replay.
function resume(old, next, conflict, award = null) {
  const action = award === null ? 'recv' : 'send'
  const positions = { leftOnly: [], both: [] }
  for (const id of inputs.keys()) {
    const pc = actors.get(id)?.KotoPosition()
    if (pc === undefined || pc > rightChild[action].position) positions.both.push(id)
    else if (pc > leftChild[action].position) positions.leftOnly.push(id)
  }
  writeFileSync('phase.json', JSON.stringify({ old, proposals: [next, conflict], award, positions }))
  const [[compatible, plan], [sameRoster, refused]] = check('phase.json', 'phase')
  assert.ok(compatible && plan, 'expected a continuation')
  assert.ok(sameRoster && refused === null, 'a used port would change peer')
  return { positions, plan }
}

function send(p, { send: step }) {
  assert.equal(p.KotoPosition(), step.position)
  assert.equal(p.KotoOffer(), 1)
  const value = p.KotoValue()
  assert.equal(p.KotoCommitExchange(step.exchange, step.peer_code, 0), 1)
  sends++
  return value
}

function receive(p, { recv: step }, rank) {
  assert.equal(p.KotoPosition(), step.position)
  assert.equal(p.KotoOffer(), 2)
  assert.equal(p.KotoCommitExchange(step.exchange, step.peer_code, rank), 1)
}

function start(g) {
  const { id, bid } = g.player ?? g.relay
  const p = g.player ? new WebAssembly.Instance(players[bid].module).exports : new Endpoint()
  assert(!actors.has(id))
  actors.set(id, p)
  identity.set(p, id)
  if (g.relay) {
    inputs.set(id, {})
    start(g.relay.left)
    start(g.relay.right)
  }
}

function link(id) {
  return id < seats.length ? players[seats[id].player.bid] : parent
}

function submit(id) {
  const sent = send(actors.get(id), link(id))
  if (inputs.has(id)) bids.push({ id, ...inputs.get(id), sent })
  else assert.equal(sent, seats[id].player.bid)
  return sent
}

function edge(g, right) {
  const child = right ? g.relay.right : g.relay.left
  return { parent: g.relay.id, child: (child.player ?? child.relay).id, right }
}

function collect({ parent, child, right }) {
  const rank = submit(child)
  receive(actors.get(parent), right ? rightChild : leftChild, rank)
  inputs.get(parent)[right ? 'right' : 'left'] = rank
  return { parent, child, right, rank }
}

const outcomes = []
function finish(id, rank) {
  const p = actors.get(id)
  assert.equal(p.KotoOffer(), 3)
  assert.equal(p.KotoCommit(0, 0), 1)
  assert.equal(p.KotoOffer(), 0)
  assert.equal(p.KotoValue(), rank)
  outcomes.push([identity.get(p), p.KotoValue()])
  actors.delete(id)
}

function deliver(id, rank) {
  receive(actors.get(id), link(id), rank)
  if (id < seats.length) finish(id, rank)
}

function distribute({ parent, child, right }) {
  const rank = send(actors.get(parent), right ? rightChild : leftChild)
  deliver(child, rank)
  if (right) finish(parent, rank)
  return { parent, child, right, rank }
}

function* descent(g) {
  if (!g.relay) return
  yield edge(g, false)
  yield edge(g, true)
  yield* descent(g.relay.left)
  yield* descent(g.relay.right)
}

function execute(plan, step) {
  const observed = plan.map(step)
  assert.deepEqual(observed, plan)
  return observed
}

async function listen(group) {
  const bid = submit(group.relay.id)
  const word = Buffer.alloc(framed ? 5 : 4)
  if (framed) word[0] = 4
  word.writeUInt32BE(bid, word.length - 4)
  const received = Promise.withResolvers()
  const server = createServer(socket => {
    server.close()
    socket.write(word)
    let input = Buffer.alloc(0)
    socket.on('data', data => {
      input = Buffer.concat([input, data])
      assert(input.length <= word.length, 'repeated award')
      if (input.length === word.length) {
        if (framed) assert.equal(input[0], 4)
        received.resolve({ recipient: group.relay.id, award: input.readUInt32BE(input.length - 4) })
      }
    })
    socket.on('end', () => assert.equal(input.length, word.length))
  })
  server.listen(0, '127.0.0.1')
  await once(server, 'listening')
  return { address: '127.0.0.1:' + server.address().port, pending: received.promise }
}

// One relay has both bids, its parent only the first. The other
// participants have not acted. Move the boundary past both claimants.
start(opening.north)
start(opening.south)
let pair = opening.north
while (pair.relay.left.relay.left.relay) pair = pair.relay.left
const first = pair.relay.left
const early = [edge(first, false), edge(first, true), edge(pair, false)].map(collect)
const { positions: bidPositions, plan: [unbid, deferred] } = resume(opening, old, network(62))
assert.deepEqual(deferred, [])
const collection = { positions: bidPositions, past: early, now: execute(unbid, collect), later: deferred }
const north = await listen(old.north)
const south = await listen(old.south)
console.log(north.address, south.address)
const pending = await north.pending
const commands = createInterface({ input: process.stdin })[Symbol.asyncIterator]()
console.log('queued', pending.award)
assert.equal((await commands.next()).value, 'switch')
assert.equal(actors.size, 126)
for (const [id, p] of actors) {
  assert.equal(p.KotoOffer(), 2)
  assert.equal(p.KotoPosition(), link(id).recv.position)
}

const prefix = sends
// Check one plan with the whole history, then refine it using only
// the two route plans. No endpoint advances between these choices.
const cut = { old, bids, next: network(48), ...pending }
const next = network(32)
function altered(change) {
  const c = structuredClone(cut)
  change(c)
  return c
}
const permitted = {
  original: cut,
  reorderedRecords: altered(c => c.bids.reverse())
}
const rejected = {
  wrongRecipient: altered(c => { c.recipient = c.old.south.relay.id }),
  changedWinner: altered(c => { c.award = 2 }),
  changedBid: altered(c => { c.bids.at(-1).sent = 1 }),
  missingRecord: altered(c => { c.bids.pop() }),
  duplicateRelay: altered(c => { c.next.north.relay.id = c.next.south.relay.id }),
  swappedRoots: altered(c => {
    const { north, south } = c.next
    north.relay.id = old.south.relay.id
    south.relay.id = old.north.relay.id
  }),
  swappedPassers: altered(c => {
    let g = c.next.north
    while (g.relay.left.relay) g = g.relay.left
    // The first two players both passed. Swapping them must still fail.
    const first = g.relay.left.player
    let second = g.relay.right
    while (second.relay) second = second.relay.left
    first.id = 1
    second.player.id = 0
  })
}
const proposals = { ...permitted, ...rejected }
writeFileSync('cuts.json', JSON.stringify([Object.values(proposals), next]))
const [verdicts, rebound] = check('cuts.json')
const names = Object.keys(proposals)
assert.equal(verdicts.length, names.length)
names.forEach((name, i) => assert.equal(verdicts[i], Object.hasOwn(permitted, name), name))
assert.equal(rebound, true, 'second route choice')
assert.equal(bids.find(b => b.id === pending.recipient).sent, 1)
assert(seats.slice(0, 32).every(s => s.player.bid === 0))
// Finish a branch of eight players before its parent sends to the other
// branch. This preserves local order but departs from the default traversal.
deliver(pending.recipient, pending.award)
const left = next.north.relay.left
const late = [
  edge(next.north, false), edge(next.north, true), edge(left, false),
  ...descent(left.relay.left)
].map(distribute)
assert.equal(outcomes.filter(([id]) => id < seats.length).length, 8)
console.log('partial', pending.award)
assert.equal((await commands.next()).value, 'continue')
const installed = structuredClone(next)
rotate(installed.north.relay.right)
const conflict = structuredClone(next)
rotate(conflict.north.relay.left.relay.left)
const { positions: awardPositions, plan: [remaining, waiting] } = resume(next, installed, conflict, pending.award)
const completed = execute(remaining, distribute)
console.log('switched', pending.award)
const second = await south.pending
assert.equal(second.recipient, installed.south.relay.id)
assert.equal(second.award, pending.award)
deliver(second.recipient, second.award)
const delivery = { positions: awardPositions, past: late, now: completed, later: execute(waiting, distribute) }
assert.equal(actors.size, 0)
writeFileSync('outcomes.json', JSON.stringify({
  opening, collection, installed, delivery, forwarded: sends - prefix, replies: outcomes
}))
console.log('done', second.award)
