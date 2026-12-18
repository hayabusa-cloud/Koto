// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { createInterface } from 'node:readline'

const order = process.argv[2] ?? 'round'
const { Endpoint } = await import(`./${order}-north.ts`)
const wasm = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(`${order}-south.wasm`)))
const players = [new Endpoint(), wasm.exports]
const input = createInterface({input: process.stdin})
for (const p of players) {
  assert.equal(p.KotoOffer(), 1)
  const bid = p.KotoValue()
  assert.equal(p.KotoPeer(), 1)
  assert.equal(p.KotoCommit(1, 0), 1)
  assert.equal(p.KotoOffer(), 2)
  console.log(bid)
}

for await (const line of input) {
  const [seat, rank] = line.split(' ').map(Number)
  const p = players[seat - 1]
  const receive = p.KotoOffer() === 2
  if (!receive) assert.equal(p.KotoOffer(), 3)
  assert.equal(p.KotoPeer(), receive ? 1 : 0)
  assert.equal(p.KotoCommit(receive ? 1 : 0, rank), 1)
  assert.equal(p.KotoOffer(), receive ? 3 : 0)
  console.log(receive ? p.KotoOffer() : p.KotoValue())
}
for (const p of players) assert.equal(p.KotoOffer(), 0)
