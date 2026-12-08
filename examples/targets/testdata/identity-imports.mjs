// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from 'node:assert/strict';
import {writeFileSync} from 'node:fs';

// (module (func (export "KotoApply") (param externref) (result externref) local.get 0))
const header = [0, 0x61, 0x73, 0x6d, 1, 0, 0, 0];
const section = (id, bytes) => [id, bytes.length, ...bytes];
const type = section(1, [1, 0x60, 1, 0x6f, 1, 0x6f]);
const empty = section(2, [0]);
const functions = section(3, [1, 0]);
const exported = section(7, [1, 9, ...Buffer.from('KotoApply'), 0, 0]);
const code = section(10, [1, 4, 0, 0x20, 0, 0x0b]);
const custom = section(0, [1, 0x78, 0xff]);
const selfCall = section(10, [1, 6, 0, 0x20, 0, 0x10, 0, 0x0b]);
const binary = (...sections) => Uint8Array.from([header, type, ...sections].flat());

for (const [file, bytes] of [
  ['omitted.wasm', binary(functions, exported, code)],
  ['explicit.wasm', binary(empty, functions, exported, code)],
  ['metadata-only.wasm', binary(custom, custom, functions, exported, code)],
]) {
  const module = new WebAssembly.Module(bytes);
  assert.deepEqual(WebAssembly.Module.imports(module), []);
  const apply = new WebAssembly.Instance(module).exports.KotoApply;
  for (const value of [{}, Symbol('host'), null]) assert.strictEqual(apply(value), value);
  writeFileSync(file, bytes);
}

for (const [file, bytes] of [
  ['missing-vector.wasm', binary(section(2, []), functions, exported, code)],
  ['duplicate.wasm', binary(empty, custom, empty, functions, exported, code)],
  ['late.wasm', binary(functions, empty, exported, code)],
]) {
  assert.equal(WebAssembly.validate(bytes), false, file);
  writeFileSync(file, bytes);
}

// With no imports, function zero is the defined function itself.
const recursive = binary(functions, exported, selfCall);
assert(WebAssembly.validate(recursive));
writeFileSync('self-call.wasm', recursive);
