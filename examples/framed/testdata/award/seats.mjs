// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

// Each seat has one ordered connection to the table and one message in
// each direction. Bind the addresses once. Ranks come from the live game.
export async function loadSeats(order) {
  const { schedule } = JSON.parse(readFileSync(`${order}-schedule.json`, 'utf8'))
  const { Endpoint } = await import(`./${order}-north.ts`)
  const wasm = new WebAssembly.Module(readFileSync(`${order}-south.wasm`))

  function sent(from, to) {
    const sends = schedule.filter(s =>
      s.role === from && s.peer === to && s.action.startsWith('send.'))
    assert.equal(sends.length, 1, `expected one send from ${from} to ${to}`)
    return sends[0]
  }

  function seat(name, endpoint) {
    const bid = sent(name, 'table')
    const award = sent('table', name)
    // Check both seats before either client can put a bid on the wire.
    assert.equal(endpoint.KotoOffer(), 1)
    assert.equal(endpoint.KotoPeer(), bid.peer_code)
    assert.equal(endpoint.KotoExchange(), bid.exchange)
    return {
      endpoint, code: award.peer_code, table: bid.peer_code,
      bid: bid.exchange, award: award.exchange
    }
  }

  return [seat('north', new Endpoint()), seat('south', new WebAssembly.Instance(wasm).exports)]
}
