// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from "node:assert/strict";

// Explore each address once. A pending poll must stay at the exact
// address, even when two addresses would offer the same dive.
function transitions(machine) {
  const steps = new Map();
  const seen = new Set([0]);
  for (const pc of seen) {
    const next = [];
    for (const bit of [0, 1]) {
      assert.equal(machine.KotoNext(pc, 0, bit), pc, `Pending poll at PC ${pc}, bit ${bit}`);
      next[bit] = machine.KotoNext(pc, 1, bit);
      seen.add(next[bit]);
    }
    steps.set(pc, next);
  }
  return steps;
}

export function checkProjections(keeper, projections) {
  // Bit zero suffices to distinguish the compact addresses.
  const compact = transitions(keeper);
  const pairs = new Set();
  for (const [pc, next] of compact) {
    const key = keeper.KotoOffer(pc) + "/" + keeper.KotoOffer(next[0]);
    assert.ok(!pairs.has(key), `Offers ${key} identify more than one keeper address`);
    pairs.add(key);
  }

  // Projecting before or after a poll must agree for either verdict.
  for (const [machine, rows] of projections) {
    assert.equal(rows[0], 0, "Return address at kickoff");
    for (const [pc, next] of transitions(machine)) {
      const address = rows[pc];
      const expected = compact.get(address);
      assert.ok(expected, `Missing compact address for PC ${pc}`);
      assert.equal(machine.KotoOffer(pc), keeper.KotoOffer(address), `Offer at PC ${pc}`);
      for (const bit of [0, 1]) {
        assert.equal(rows[next[bit]], expected[bit], `Return address after PC ${pc}, bit ${bit}`);
      }
    }
  }
}

// A tag belongs to the compact address before the poll.
export function nextTag(history, pc, tag, committed, bit) {
  return committed ? history[pc][tag][1 + bit] : tag;
}

export function checkScore(keeper, detailed, history) {
  assert.deepEqual(history.map(row => row.length), [2, 2, 2, 2]);

  // The test follows the compact PC and tag. In the score keeper,
  // address 2 * score sends the dive and the next address awaits the verdict.
  const pending = [[0, 0]];
  const seen = new Set();
  let polls = 0;
  assert.equal(history[0][0][0], 0);
  for (const [pc, tag] of pending) {
    const key = pc + "/" + tag;
    if (seen.has(key)) continue;
    seen.add(key);
    const dst = history[pc][tag][0];
    const score = Math.floor(dst / 2);
    const waiting = dst % 2 === 1;
    const offer = waiting ? 7 : 4 + score % 2;
    assert.equal(keeper.KotoOffer(pc), offer);
    assert.equal(detailed.KotoOffer(dst), offer);
    for (const committed of [0, 1]) {
      for (const bit of [0, 1]) {
        const next = keeper.KotoNext(pc, committed, bit);
        const updated = nextTag(history, pc, tag, committed, bit);
        const reference = detailed.KotoNext(dst, committed, bit);
        if (!committed) {
          assert.deepEqual([next, updated], [pc, tag]);
          assert.equal(reference, dst);
        } else if (waiting) {
          assert.equal(reference, 2 * ((score + bit) % 4));
        } else {
          assert.equal(reference, dst + 1);
        }
        // Check even a transition back to a cell we have already explored.
        assert.equal(history[next][updated][0], reference,
          `pc ${pc}, tag ${tag}, committed ${committed}, bit ${bit}`);
        pending.push([next, updated]);
        polls++;
      }
    }
  }
  assert.equal(seen.size, history.flat().length);
  console.log(`Exact score checked at ${seen.size} reachable cells across ${polls} poll transitions.`);
}
