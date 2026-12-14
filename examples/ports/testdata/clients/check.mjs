import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { Endpoint } from './client.js'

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
