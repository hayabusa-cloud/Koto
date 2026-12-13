# Local reports and allowed combinations

A [held referee](../realization/retained-reports.md) sees only a report from each site and a public request. The following results explain the choice of observation and information order. The allowed histories and permitted changes belong to the application contract. A distinction in Obs grants no authority over an endpoint, its resources or its schedule.

- Rathinakumar Appuswamy, Massimo Franceschetti, Nikhil Karamchandani and Ken Zeger. 2010. [Network Coding for Computing: Cut-Set Bounds](https://arxiv.org/abs/0912.2820). arXiv v3.

Definition 1.5 compares two partial inputs under every completion. Remark 1.7 explains the resulting separation requirement for a message from one source to a receiver. The [two-site compiler](../Proof/ReportTable.lean) uses this comparison in both directions, ranging over the entire set of future requests as well as the other region's input.

- Michael Benedikt, Pierre Bourhis, Louis Jachiet and Efthymia Tsamoura. 2020. [Balancing expressiveness and inexpressiveness in view design](https://arxiv.org/abs/2006.00875). arXiv v2.

Proposition 2 uses equivalence in all other source contexts to obtain a minimally informative distributed view. Proposition 6 shows how replication can defeat existence. The [report order](../Proof/ReportKernel.lean) compares information separately at each publisher, even when the inputs are correlated. A replica cannot stand in for another publisher in this order.

- Vishal Doshi, Devavrat Shah, Muriel Médard and Sidharth Jaggi. 2007. [Distributed Functional Compression through Graph Coloring](https://www.mit.edu/~medard/itmanet/papers/dcc.pdf). *Proc. Data Compression Conference (DCC '07)*, 93–102.
- Soheil Feizi and Muriel Médard. 2010. [On Network Functional Compression](https://arxiv.org/abs/1011.5496). arXiv v2.

For two publishers the zigzag condition preceding Doshi et al.'s Theorem 1 asks that two allowed pairs admit a cross combination. Feizi and Médard's Definition 24 and Lemma 29 relate it to agreement inside joint color classes. A given decision can work on a disconnected class. In Koto, the [test for all decisions](../Proof/ReportSpace.lean) requires a move toward each destination and a separate condition on values that can replace one another at a single site. The scope is one deterministic message per publisher. Neither coding rates nor channel capacity enter the table execution theorem.

- Alireza Mofidi. 2020. [On partial cubes, well-graded families and their duals with some applications in graphs](https://arxiv.org/abs/2212.08373). *Discrete Applied Mathematics* 283, 207–230.

Definition 2.3 identifies well-graded families by equality of graph and Hamming distances. On binary inputs with context and old reports fixed, the allowed tuples satisfy the destination condition exactly when their single-site graph has this property. Each move fixes one difference. Conversely a shortest path of Hamming length must start with such a move.

## Repeated exchanges

- Mikołaj Bojańczyk. 2015. [Recognisable Languages over Monads](https://arxiv.org/html/1502.04898). arXiv v1.
- Hemant Kowshik and P. R. Kumar. 2011. [Optimal Function Computation in Directed and Undirected Graphs](https://arxiv.org/pdf/1105.0240). arXiv v2.

Theorem 3.1 of the first paper gives the syntactic morphism under a finitary recognition hypothesis. Section 3 uses unary polynomials as tests. Theorem 1 of the second compares local inputs against every partner in a zero-error computation. For [table exchanges](../realization/exchanges.md) a sequence of cuts can isolate every group that travels together. This gives both the partner test and a bound on the length of a distinguishing experiment.

- David Basin, Felix Klaedtke and Eugen Zălinescu. 2019. [Runtime Verification over Out-of-order Streams](https://arxiv.org/pdf/1909.11593). arXiv v1.

Section 3 uses three truth values for partial observations of a stream. In the lobby, uncertainty ranges over the original rosters consistent with the reports. A third verdict requires two possible rosters with opposite installation decisions.

- Leah London Arazi and Amir Shpilka. 2025. [On the Complexity of Hazard-Free Formulas](https://arxiv.org/pdf/2411.09026). arXiv v3.

Definition 1.8 assigns a Boolean result when all resolutions of uncertain inputs agree. The [closure proof](../examples/replanning.lean) establishes why this test is exact here. Every resolution of the one unknown bit is a possible roster. Treating several correlated unknowns as independent would require a new proof.

## Separating queue order from message values

- Edward A. Lee and David G. Messerschmitt. 1987. [Static Scheduling of Synchronous Data Flow Programs for Digital Signal Processing](https://ptolemy.berkeley.edu/publications/papers/87/staticscheduling/). IEEE Transactions on Computers C-36(1), 24–35.
- Felix Stutz and Damien Zufferey. 2022. [Comparing Channel Restrictions of Communicating State Machines, High-level Message Sequence Charts, and Multiparty Session Types](https://arxiv.org/pdf/2209.10328). GandALF, arXiv v1.
- Benedikt Bollig, Marie Fortin and Paul Gastin. 2025. [High-Level Message Sequence Charts: Satisfiability and Realizability Revisited](https://arxiv.org/pdf/2504.19814). arXiv v1.

Lee and Messerschmitt use fixed production and consumption rates to schedule dataflow programs statically. Definitions 5 and 6 of Stutz and Zufferey distinguish a bounded order from the existence of one. Definition 1 of Bollig, Fortin and Gastin gives local orders and FIFO matching with unmatched events at a composition boundary.

The [port proof](../examples/port-support.lean) uses a finite order with a capacity on each route. It reconstructs the committed values from local programs and ordered queue equations. To reuse a decision about increasing a queue's capacity it also checks the opportunities to send that were invisible in the original order.

## Reports that distinguish versions

- Neeraj Mittal and Vijay K. Garg. 2003. [Techniques and Applications of Computation Slicing](https://arxiv.org/pdf/cs/0303010). arXiv v1, Theorem 8.
- Derya Malak. 2022. [Fractional Graph Coloring for Functional Compression with Side Information](https://arxiv.org/pdf/2204.11927). arXiv v2, Section II.A.

Mittal and Garg relate exact slices to sets of consistent cuts closed under union and intersection. Malak describes the characteristic graph in which two inputs are adjacent if common side information makes them require different outputs. In the [queue comparison](../examples/resize-equivalence.lean), a host knows the snapshot and the proposed widths. Koto computes whether a pair of versions conflicts by projecting the last unsafe rows onto their shared reachable snapshots. The result tests a given assignment of tags. It does not optimize a coding rate.

## Counts sampled at different times

- Himanshu Chauhan, Vijay K. Garg, Aravind Natarajan and Neeraj Mittal. 2013. [A Distributed Abstraction Algorithm for Online Predicate Detection](https://arxiv.org/pdf/1304.4326). arXiv v3, Theorem 1.
- Yuanhao Wei, Naama Ben-David, Guy E. Blelloch, Panagiota Fatourou, Eric Ruppert and Yihan Sun. 2020. [Constant-Time Snapshots with Applications to Concurrent Data Structures](https://arxiv.org/pdf/2007.02372). arXiv v3, p. 2.

Chauhan and colleagues recall the lattice of consistent cuts. The [collection proof](../examples/lobby/testdata/resize/Collect.lean) uses a meet of reachable cuts to reconstruct an ordered sequence of reads ending at a specified room. Wei and colleagues describe accessing selected values through a common snapshot. This is the contract of one group read. Separately sampled groups need their own reachability test. Koto assumes the group read and assigns no cost bound to its implementation.

## Deciding with partial evidence

- Yoram Moses. 2016. [Relating Knowledge and Coordinated Action: The Knowledge of Preconditions Principle](https://arxiv.org/pdf/1606.07525). *EPTCS* 215, 231–245. Theorem 3.1.
- Guy Goren and Yoram Moses. 2018. [Silence](https://arxiv.org/pdf/1805.07954). arXiv v1, Theorem 2.
- David Basin, Felix Klaedtke and Eugen Zălinescu. 2019. [Runtime Verification over Out-of-order Streams](https://arxiv.org/pdf/1909.11593). arXiv v1, Definitions 3.9 and 3.11.
- Joseph M. Hellerstein. 2026. [Complete CALM: A Unified Criterion for Coordination](https://arxiv.org/pdf/2602.09435). arXiv v6, Theorem 1.

Moses gives a knowledge condition for a conscious action. Goren and Moses study when silence can convey information in synchronous rounds with possible failures. In the [lobby](../examples/lobby/README.md#who-can-stay-silent) a late reply can imitate an unused invitation for any finite time.

Basin and colleagues distinguish a verdict under a three-valued semantics from one forced by all compatible completions. The [optional report proof](../examples/optional-reports.lean) checks the latter over a finite set of possible rooms. Functional CALM relates consistency to monotonicity. Here a final Boolean verdict can only stay equal as evidence grows. Comparing complete deliveries in that order gives a test for which reports must distinguish two rooms. The lobby applies that test to the decisions computed from the participants' programs.

## Orders and observers

- Rupak Majumdar, Madhavan Mukund, Felix Stutz and Damien Zufferey. 2022. [Generalising Projection in Asynchronous Multiparty Session Types](https://arxiv.org/pdf/2107.03984v3). Introduction, pp. 35:1–35:2.
- Viliam Geffert and Abuzer Yakaryılmaz. 2014. [Classical Automata on Promise Problems](https://arxiv.org/pdf/1405.6671v2). Definition of solving a promise problem, p. 4.
- Florian Renkin, Philipp Schlehuber-Caissier, Alexandre Duret-Lutz and Adrien Pommellet. 2022. [Effective Reductions of Mealy Machines](https://arxiv.org/pdf/2206.10228v1). Theorem 1.

Majumdar and colleagues use causal information about available messages when projecting a protocol. In the [lobby](../examples/lobby/README.md#why-read-table-four-before-table-three) the receive order determines which histories can be mistaken for one another. A sender may already have voted while the referee is still waiting for a different table.

Geffert and Yakaryılmaz restrict correctness to promised inputs. Renkin and colleagues characterize minimum specializations of incompletely specified machines by closed covers with nonempty outputs. Here the endpoint programs supply the allowed vote streams. The [observer](../examples/participation.lean) receives no end marker. It must decide on each complete stream and cannot retract that answer on any permitted extension. The memory count includes only states still waiting for a vote.

## Precedence and disclosure

- Antoine Amarilli and Charles Paperman. 2018. [Topological Sorting under Regular Constraints](https://arxiv.org/pdf/1707.04310v3). *ICALP 2018*, Article 115. Full version, §2.
- Peter Faymonville, Bernd Finkbeiner, Markus N. Rabe and Leander Tentrup. 2017. [Encodings of Bounded Synthesis](https://arxiv.org/pdf/1803.09570v1). *TACAS 2017*. Preprint, §3.

Amarilli and Paperman ask whether a labeled partial order has a linear extension in a fixed language. The [order proof](../examples/lobby/testdata/views/Order.lean) derives the language from the observer budget. Reading a proposed schedule backwards, an optional slot can occur only at odd offsets of at least three, counting from zero. The [planner](../examples/lobby/testdata/views/Precedence.lean) handles two ordered chains with precedence edges between them.

Faymonville and colleagues encode the existence of a bounded transition system and a valid annotation of its product with a specification automaton. Here the cut obligations come from possible omissions. They determine the two-state transition table up to renaming, even though the compiler can choose how to encode each vote. The bound counts waiting states and excludes final verdicts.

## Live updates

- Bernd Finkbeiner, Felix Klein and Niklas Metzger. 2021. [Live Synthesis](https://arxiv.org/pdf/2107.01136v1). In *ATVA 2021*, 153–169. Preprint, Definitions 1 and 2.
- Mila Dalla Preda, Maurizio Gabbrielli, Saverio Giallorenzo, Ivan Lanese and Jacopo Mauro. 2015. [Dynamic Choreographies – Safe Runtime Updates of Distributed Applications](https://arxiv.org/pdf/1407.0970). In *COORDINATION 2015*, 67–82. Extended report, Definition 9 and Theorem 2.

Finkbeiner, Klein and Metzger distinguish the obligation after one known trace from obligations over every possible trace. In the [transfer proof](../examples/lobby/testdata/views/Switch.lean) one entry must serve every history that leaves the same old state and the same signal. A scheduled position can be known even when the history is unavailable.

Dalla Preda and colleagues prove weak trace equivalence between a connected choreography and its projection under their update model. The [lobby](../examples/lobby/testdata/views/LiveOrder.lean) allows the referee to observe a different order. It preserves the buffered prefix, the other roles' local words and the agreed verdict.

## Signal placement

- Peter Bulychev, Franck Cassez, Alexandre David, Kim G. Larsen, Jean-François Raskin and Pierre-Alain Reynier. 2012. [Controllers with Minimal Observation Power (Application to Timed Systems)](https://arxiv.org/pdf/1207.1276). In *ATVA 2012*, 223–237. Full version, Definition 6.
- Marco Vassena, Craig Disselkoen, Klaus V. Gleissenthall, Sunjay Cauligi, Rami Gökhan Kıcı, Ranjit Jhala, Dean Tullsen and Deian Stefan. 2021. [Automatically Eliminating Speculative Leaks from Cryptographic Code with Blade](https://arxiv.org/pdf/2005.00294). *Proc. ACM Program. Lang.* 5, POPL, Article 49. Preprint, §4.

Bulychev and colleagues minimize the cost of observations that permit a winning strategy in a timed safety game. In the [lobby](../realization/retained-reports.md#repeated-changes) the choices are permissions on particular directed changes. Each permission is charged once, however often the change occurs.

Vassena and colleagues use a cut in a use-def graph to locate variables for a compiler transformation. Here an unmarked path keeps two histories indistinguishable. The [placement proof](../examples/lobby/testdata/views/Repeated.lean) also needs a separate condition on exits from the modular counter and an invariant that turns a cut into actual transfer tables.
