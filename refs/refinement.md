# Progress in Refinement

Stoyle, Hicks, Bierman, Sewell and Neamtiu's Proteus uses capabilities to constrain type changes at each update point. Koto checks a finite endpoint revision at a pair of addresses with equal remaining continuations. With the host state retained, the original surface program accounts for the execution across the switch, including pending replies. [Proteus, POPL 2005, §4](https://www.cs.umd.edu/~mwh/papers/proteus-popl.pdf) · [Koto live replacement](../realization/endpoint-ir.md#resume-in-another-layout)

Brijesh Dongol, Gerhard Schellhorn and Heike Wehrheim,
[*Weak Progressive Forward Simulation Is Necessary and Sufficient for Strong
Observational Refinement*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CONCUR.2022.31),
CONCUR 2022, LIPIcs 243, 31:1–31:23.

The publisher abstract reports that ordinary forward simulation does not
preserve hyperliveness when both finite and infinite traces are considered.
The paper adds weak progress conditions and characterizes strong observational
refinement in its setting.

This supports the separate complete-execution obligation in the
[realization interface](../realization/contract.md#realization-evidence).
It supplies no Koto theorem, scheduler fairness, physical deadline or resource
retirement guarantee. A theorem application must first identify compatible
execution and observation semantics and discharge its premises.

Route: observation preservation in `Obs` and progress obligations in `Φ`;
no additional endpoint-control case or resource authority follows.

## Observing a session through its peer

Xia and colleagues define bind on interaction trees by substituting a
continuation at each return and carrying the actual operation answer into
the appropriate subtree. Koto applies this construction before projecting
the session word. [Interaction Trees, POPL 2020, Fig. 3](https://www.cis.upenn.edu/~stevez/papers/XZHH%2B20.pdf)

Gay and Hole give offered and selected labels opposite variance. Bernardi
and Hennessy interpret a contract through the peers with which it complies.
Kavanagh defines experiments on observed communications in a recursive
session language and relates a testing equivalence to barbed congruence.
These works motivate quantifying over peers and specifying what an
experiment can observe. [Gay and Hole, §3.3](https://www.dcs.gla.ac.uk/~simon/publications/acta05.pdf)
· [Bernardi and Hennessy, CONCUR 2014](https://www.scss.tcd.ie/matthew.hennessy/pubs/2014/concur14.pdf)
· [Kavanagh, communication-based testing](https://arxiv.org/abs/2104.01065)

Kouzapas, Pérez and Yoshida use characteristic values and processes to
reduce the tests needed for higher-order session bisimilarity. Their result
provides a precedent for replacing quantification over contexts with
type-directed experiments. [Characteristic bisimulation for higher-order session processes](https://eprints.gla.ac.uk/140280/)

Koto’s finite question fixes a particular returning word and the residual
protocol that the peer must leave on every input branch. The checked search
exhibits such a peer exactly when one exists. Its tests observe the local
return as well as the word. Allowing the peer to continue across the cut
changes which differences it can exercise. For finite normalized binary
behaviors, one completion that returns its incoming answer characterizes
substitution under every typed continuation. [Peer construction](../Proof/SessionPeer.lean)
· [Continuations across a cut](../Proof/SessionComposition.lean)

## Replacing one participant

Cruz-Filipe, Larsen and Montesi derive a choreography from communicating
programs. Their Theorem 2 establishes behavioral correspondence for finite
networks, using independence of actions at different participants. Koto's
linker specializes this idea to a concrete returning execution. Its local
test compares exact peer, direction, and payload sequences and final returns
with the other participants fixed. [The Paths to Choreography Extraction, §4](https://arxiv.org/pdf/1610.10050)
· [Link semantics](../realization/linking.md#replacing-a-role-with-its-peers-fixed)

Dezani-Ciancaglini and colleagues prove that subtyping precisely characterizes
safe substitution for their synchronous multiparty session calculus. Their
test ranges over typing contexts. Koto's fixed-room test can accept a change
in one room and reject it in another room with the same local session type.
[Precise Subtyping for Synchronous Multiparty Sessions](https://arxiv.org/abs/1602.03593)

## Buffered execution

Chandy and Lamport identify a FIFO channel's state at a distributed snapshot
from the messages sent and received at the respective process frontiers.
Koto uses the same ordered difference. Given a complete run of its finite
endpoints, Koto also checks the lower and upper occupancy bounds that make a
choice of local positions reachable in bounded queues.
[Distributed Snapshots](https://lamport.azurewebsites.net/pubs/chandy.pdf)
· [Reachable cuts](../realization/linking.md#which-local-positions-can-occur-together)

Deniélou and Yoshida characterize a class of communicating automata from
which a global session type can be synthesized over asynchronous channels.
Stutz and Zufferey study channel restrictions, including whether each exchange
can be scheduled within a bound. Koto asks two questions about a given finite
room. How small can its queues be if every participant must return? After
execution starts, which size changes preserve all the observable schedules
the room still permits? Those questions have different answers even on an
eight-role ring. [Multiparty Compatibility](https://arxiv.org/abs/1304.1902)
· [Comparing Channel Restrictions](https://arxiv.org/abs/2208.05559)
· [Ballot ring](../examples/lobby/README.md#moving-a-queue-slot)

Stuijk, Geilen and Basten compute exact storage and throughput trade-offs
for synchronous dataflow graphs with fixed production and consumption rates.
Brodsky, Pedersen and Wagner show how the complexity of buffer allocation
depends on the message-passing model. Koto's finite endpoints can branch on
a received value. Its placement certificate checks which directed capacities
allow the endpoints to return with all messages delivered, and which ordered
payloads each role observes. [Storage and throughput trade-offs](https://doi.org/10.1145/1146909.1147138)
· [Message-passing buffer allocation](https://www.cs.ubc.ca/tr/2003/tr-2003-03)
· [Placement certificate](../Proof/BufferPlacement.lean)
