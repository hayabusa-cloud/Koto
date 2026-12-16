// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

using System;

for (uint x = 0; x < 16; ++x) {
    var c = new Endpoint();
    foreach (uint v in new uint[] { x >> 3, (x >> 2) & 1, (x >> 1) & 1 })
        if (c.KotoCommit(v) != 1) throw new Exception("receive");
    if (c.KotoValue() != (x >> 3) * 2 + ((x >> 1) & 1)) throw new Exception("first pair");
    if (c.KotoCommit(0) != 1 || c.KotoCommit(x & 1) != 1 || c.KotoValue() != (x & 3))
        throw new Exception("second pair");
    if (c.KotoCommit(0) != 1 || c.KotoCommit(0) != 1 || c.KotoOffer() != 0 || c.KotoValue() != (x & 1))
        throw new Exception("last turn");
}
