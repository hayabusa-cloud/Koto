import assert from 'node:assert/strict'

// Compare the finite Lean test with full offer traces from the generated
// endpoint. A worker's report is a tuple of traces at one fixed mask.
export function checkPredictions(offers, tables) {
  const masks = Array.from({ length: 8 }, (_, m) => m)
  const ready = (d, key, bit) => offers[d & (1 << key) ? 0 : 4][bit]
  const population = turns => masks.map(d => turns.map(turn => JSON.stringify(
    turn.map((bit, key) => ready(d, key, bit)))))
  const triples = masks.map(m => [m & 1, (m >> 1) & 1, m >> 2])
  const even = triples.filter(([p, q, r]) => (p ^ q) === r)
  const odd = triples.filter(([p, q, r]) => (p ^ q) !== r)
  // Two grants can reveal the move on one board. A third can reveal
  // the very same distinction on a second board with a fixed move.
  const mixed = masks.map(d => [0, 1].map(x => JSON.stringify([
    offers[7 ^ (d & 3)][2 * x], ready(d, 2, x),
  ])))

  function determines(from, to) {
    const decode = new Map()
    for (const [index, value] of from.entries()) {
      if (decode.has(value) && decode.get(value) !== to[index]) return false
      decode.set(value, to[index])
    }
    return true
  }

  const cases = [population(even), population(triples), mixed, population(odd)]
  assert.equal(tables.length, cases.length)
  for (const [j, views] of cases.entries()) {
    const direct = masks.map(d => masks.map(i => masks.every(f =>
      determines(views[d | f], views[i | f])) ? 1 : 0))
    assert.deepEqual(tables[j], direct)

    // The sender has only a lower bound on delivery. Try every actual
    // prior including a complete delivery with a lost acknowledgment.
    for (const issued of masks) {
      const subsets = masks.filter(m => (m & issued) === m)
      for (const ack of subsets) {
        const priors = subsets.filter(d => (d & ack) === ack)
        for (const batch of subsets) {
          assert.equal(tables[j][ack | batch][issued] === 1,
            priors.every(d => direct[d | batch][issued] === 1))
        }
      }
    }
  }

  // Both groups can recover q from p and r. The joint population
  // contains opposite answers for the same pair of input bits.
  assert.deepEqual(tables[0], tables[3])
  assert.equal(tables[0][5][7], 1)
  assert.equal(tables[1][5][7], 0)
  assert.equal(determines(mixed[0], mixed[1]), true)
  assert.equal(tables[2][0][1], 0)
}
