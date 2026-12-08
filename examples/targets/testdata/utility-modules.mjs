// Copyright 2026 Hayabusa Cloud Co., Ltd.
// SPDX-License-Identifier: MIT

import assert from 'node:assert/strict';
import {readFileSync, writeFileSync} from 'node:fs';

const original = readFileSync('utility.wasm');
const header = original.subarray(0, 8);

// All integers in this fixture fit seven bits. Encode each in five bytes,
// the maximum WebAssembly permits for a u32.
function u32(n) {
  assert(n >= 0 && n < 128);
  return [0x80 + n, 0x80, 0x80, 0x80, 0];
}
const sized = bytes => [...u32(bytes.length), ...bytes];
const text = name => sized(new TextEncoder().encode(name));
const section = (id, body) => [id, ...sized(body)];
const custom = (name, data) => section(0, [...text(name), ...data]);

// The standard name section supplies a module name in subsection zero.
const debug = custom('name', [0, ...sized(text('Koto'))]);
const debugModule = [...header, ...original.subarray(8), ...debug];
const mark = custom('λ', [0xff, 0x10, 0x0b]);
const signature = [0x60, ...u32(1), 0x6f, ...u32(1), 0x6f];
const type = section(1, [...u32(1), ...signature]);
const role = name => [...text('roles'), ...text(name), 0, ...u32(0)];
const imports = section(2, [...u32(2), ...role('role0'), ...role('role1')]);
const functions = section(3, [...u32(1), ...u32(0)]);
const exports = section(7, [...u32(1), ...text('KotoApply'), 0, ...u32(2)]);
const call = index => [0x10, ...u32(index)];
const body = [...u32(0), 0x20, ...u32(0), ...call(0), ...call(1), ...call(1), 0x0b];
const code = section(10, [...u32(1), ...sized(body)]);
const padded = [...header, ...type, ...imports, ...functions, ...exports, ...code];
const annotated = [...header, ...custom('', []), ...type, ...mark, ...mark,
  ...imports, ...functions, ...exports, ...code, ...debug];

for (const [file, bytes, valid] of [
  ['debug.wasm', debugModule, true],
  ['padded.wasm', padded, true],
  ['annotated.wasm', annotated, true],
  ['bad-name.wasm', [...original, 0, 2, 1, 0xff], false],
  ['truncated-name.wasm', [...original, 0, 1, 1], false],
  ['long-count.wasm', [...header, ...section(1, [0x81, 0x80, 0x80, 0x80, 0x80, 0,
    ...signature]), ...imports, ...functions, ...exports, ...code], false],
  ['extra-memory.wasm', [...header, ...type, ...imports, ...functions,
    ...section(5, [1, 0, 1]), ...exports, ...code], true],
]) {
  const data = Uint8Array.from(bytes);
  assert.equal(WebAssembly.validate(data), valid, file);
  writeFileSync(file, data);
}
const module = new WebAssembly.Module(Uint8Array.from(annotated));
assert.equal(WebAssembly.Module.customSections(module, 'name').length, 1);
assert.equal(WebAssembly.Module.customSections(module, 'λ').length, 2);
assert.equal(WebAssembly.Module.customSections(module, '').length, 1);
const roles = {role0: x => 10*x + 1, role1: x => 10*x + 2};
assert.equal(new WebAssembly.Instance(module, {roles}).exports.KotoApply(0), 122);
