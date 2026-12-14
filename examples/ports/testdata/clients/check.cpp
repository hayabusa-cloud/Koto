#include "client.hpp"
#include <cassert>

int main() {
    const unsigned results[] = {0,0,0,1,1,2,2};
    const unsigned ops[] = {2,7,1,3,4,0};
    for (unsigned r = 0; r < 7; ++r) {
        koto::Endpoint c;
        for (auto op : ops) {
            assert(c.KotoOffer() == op);
            if (op == 1 || op == 0) assert(c.KotoValue() == results[r]);
            assert(c.KotoCommit(r) == (op != 0));
        }
    }
    koto::Endpoint bad;
    assert(!bad.KotoCommit(7) && !bad.KotoCommit(0));
}
