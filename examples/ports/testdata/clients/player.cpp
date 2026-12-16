// ©Hayabusa Cloud Co., Ltd. 2026. All rights reserved.
// Use of this source code is governed by a MIT-style
// license that can be found in the LICENSE file.

#include "player.hpp"
#include <cassert>

unsigned court(unsigned turn);

void play() {
    koto::Endpoint player;
    assert(player.KotoOffer() == 5 && player.KotoCommit(0));
    assert(player.KotoOffer() == 1);
    const auto turn = player.KotoValue();
    assert(turn == 6 && player.KotoCommit(0));
    assert(player.KotoOffer() == 6 && player.KotoCommit(0));
    assert(player.KotoOffer() == 2 && player.KotoCommit(court(turn)));
    assert(player.KotoOffer() == 3 && player.KotoCommit(0));
    assert(player.KotoOffer() == 0 && player.KotoValue() == 2);
}
