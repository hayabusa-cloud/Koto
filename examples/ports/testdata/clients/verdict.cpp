// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

#include "verdict.hpp"
#include <cassert>

// The sender never receives a rank. Only its position survives.
static_assert(sizeof(koto::Endpoint) == sizeof(std::uint32_t));

void verdict() {
    koto::Endpoint sender;
    const unsigned ops[] = {5,1,3,4,0};
    for (auto op : ops) {
        assert(sender.KotoOffer() == op);
        if (op == 1 || op == 0) assert(sender.KotoValue() == 1);
        assert(sender.KotoCommit(0) == (op != 0));
    }
}
