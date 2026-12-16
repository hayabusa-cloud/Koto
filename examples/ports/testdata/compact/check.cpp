// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

#include "client.hpp"
#include <cassert>

static_assert(sizeof(koto::Endpoint) == 3 * sizeof(std::uint32_t));

int main() {
    for (unsigned x = 0; x < 16; ++x) {
        koto::Endpoint c;
        assert(c.KotoCommit(x >> 3) && c.KotoCommit((x >> 2) & 1) && c.KotoCommit((x >> 1) & 1));
        assert(c.KotoValue() == ((x >> 3) * 2 + ((x >> 1) & 1)));
        assert(c.KotoCommit(0) && c.KotoCommit(x & 1));
        assert(c.KotoValue() == (x & 3));
        assert(c.KotoCommit(0) && c.KotoCommit(0));
        assert(c.KotoOffer() == 0 && c.KotoValue() == (x & 1));
    }
}
