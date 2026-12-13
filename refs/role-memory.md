# Memory during a change

[Changing the scoreboard](../realization/role-memory.md) · [Local reports](reports.md)

## Future answers

- Paweł Gawrychowski, Artur Jeż and Andreas Maletti. 2011. [On minimising automata with errors](https://arxiv.org/abs/1102.5682). arXiv v1, §2, equation (1) and §3, Definitions 1 and 2.
- Alberto Larrauri and Roderick Bloem. 2021. [Minimization and Synthesis of the Tail in Sequential Compositions of Mealy Machines](https://arxiv.org/abs/2105.10292). arXiv v2, Theorem 4.

The first paper measures the length beyond which two languages agree on every word. The idle test in `Menu.exact_profile` uses that quantifier separately for each requested observation. Here the notice period starts when a request arrives, which can be arbitrarily late. Every answer actually requested must be exact. The paper's state comparison also involves the levels at which the states can be entered.

The second paper relates implementations of an observation machine to closed covers of compatible states. A complete deterministic command interface simplifies the local memory problem. Every command has an outcome, including a specified response to commands arriving out of phase. The visible address evolves from visible data. At a fixed address, equal future answers partition histories. A partially specified interface may admit overlapping covers. These comparisons concern the observations and the cost of realizing them in the runner.

## Changing requirements

- Bernd Finkbeiner, Felix Klein and Niklas Metzger. 2021. [Live Synthesis](https://arxiv.org/abs/2107.01136). arXiv v1, Definitions 1 and 2.
- Devora Chait-Roth, Kedar S. Namjoshi and Thomas Wies. 2026. [Composing Updates in Time and Space](https://arxiv.org/abs/2611.36631). arXiv v1, Theorems 4.1 and 5.2.

Live Synthesis distinguishes obligations for a particular history from those for all histories of an old implementation. In the scoreboard example the host instead has a public address and a tag. The observer must work for every history that can be represented by that pair.

Chait-Roth and colleagues give an impossibility for myopic update algorithms in their distributed model and a sufficient composition condition for pairwise disjoint subcomputations with isolating consistency. A local tag supplies information to one owner. The scheduler and the protocol still need their own evidence for a distributed change.
