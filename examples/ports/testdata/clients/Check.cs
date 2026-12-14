using System;

uint[] results = {0,0,0,1,1,2,2};
foreach (uint rank in new uint[] {0,1,2,3,4,5,6}) {
    var c = new Endpoint();
    foreach (uint op in new uint[] {2,7,1,3,4,0}) {
        if (c.KotoOffer() != op || ((op == 1 || op == 0) && c.KotoValue() != results[rank]))
            throw new Exception("wrong offer");
        if ((c.KotoCommit(rank) == 1) != (op != 0)) throw new Exception("wrong commit");
    }
}
var bad = new Endpoint();
if (bad.KotoCommit(7) != 0 || bad.KotoCommit(0) != 0) throw new Exception("spare code");
