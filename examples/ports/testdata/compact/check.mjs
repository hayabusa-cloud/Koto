// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { Endpoint } from './client.js'

const mod = await WebAssembly.compile(readFileSync('client.wasm'))
for (const create of [() => new Endpoint(), () => new WebAssembly.Instance(mod).exports]) {
  for (let x = 0; x < 16; x++) {
    const c = create()
    const first = x >> 3, practice = (x >> 2) & 1, middle = (x >> 1) & 1, last = x & 1
    const replies = [first, practice, middle, 0, last, 0, 0]
    const values = [0, 0, 0, first * 2 + middle, 0, middle * 2 + last, 0, last]
    for (const [i, op] of [2, 2, 2, 1, 2, 1, 3, 0].entries()) {
      assert.equal(c.KotoPosition(), i)
      assert.equal(c.KotoOffer(), op)
      assert.equal(c.KotoValue(), values[i])
      assert.equal(c.KotoCommit(replies[i] ?? 0), Number(op !== 0))
    }
  }
  const bad = create()
  assert.equal(bad.KotoCommit(0), 1)
  assert.equal(bad.KotoCommit(2), 0)
  assert.equal(bad.KotoPosition() >>> 0, 0xffffffff)
}
