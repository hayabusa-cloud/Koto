// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from 'node:assert/strict'
import { createInterface } from 'node:readline'
import { loadSeats } from './seats.mjs'

const seats = await loadSeats(process.argv[2] ?? 'round')
const input = createInterface({ input: process.stdin })
for (const { endpoint: p, table, bid } of seats) {
  const rank = p.KotoValue()
  assert.equal(p.KotoCommitExchange(bid, table, 0), 1)
  assert.equal(p.KotoOffer(), 2)
  console.log(rank)
}

for await (const line of input) {
  const [seat, rank] = line.split(' ').map(Number)
  const { endpoint: p, table, award } = seats[seat - 1]
  if (p.KotoOffer() === 2) {
    assert.equal(p.KotoPeer(), table)
    assert.equal(p.KotoCommitExchange(award, table, rank), 1)
    assert.equal(p.KotoOffer(), 3)
    console.log(p.KotoOffer())
  } else {
    assert.equal(p.KotoOffer(), 3)
    assert.equal(p.KotoPeer(), 0)
    assert.equal(p.KotoCommit(0, rank), 1)
    assert.equal(p.KotoOffer(), 0)
    console.log(p.KotoValue())
  }
}
for (const { endpoint } of seats) assert.equal(endpoint.KotoOffer(), 0)
