#include "client.hpp"
#include <cassert>

unsigned court(unsigned turn) {
    koto::Endpoint c;
    const unsigned ops[] = {2,7,1,3,4,0};
    unsigned reply = 0;
    for (auto op : ops) {
        assert(c.KotoOffer() == op);
        if (op == 1) reply = c.KotoValue();
        assert(c.KotoCommit(op == 2 ? turn : 0) == (op != 0));
    }
    assert(c.KotoValue() == reply);
    return reply;
}

void play();
void verdict();

int main() {
    const unsigned results[] = {0,0,0,1,1,2,2};
    for (unsigned r = 0; r < 7; ++r) assert(court(r) == results[r]);
    koto::Endpoint bad;
    assert(!bad.KotoCommit(7) && !bad.KotoCommit(0));
    play();
    verdict();
}
