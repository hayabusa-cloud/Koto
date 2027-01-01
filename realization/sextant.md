# What is the least state a moving worker must keep?

A worker asks a question and leaves before the reply arrives. It may send one label to its successor. The successor sees that label and the reply. It cannot consult the old report or the question. Repeat this as often as the public schedule requires.

[Sextant](../examples/SextantContract.lean) is a Lean research language built on [Sounding](sounding.md). Its inputs are local observations, possible private states and the behavior of local sensors. A compiler derives the initial report, adaptive queries, carry values and direct execution tables. This example has no new surface syntax in the Koto CLI.

## Local meaning

For a finite local view `i`, give a list `input i` of possible private states. A [law](../examples/SextantWorld.lean) provides a finite cover of questions, an output `due x` and all possible reply and successor pairs `move x q`. Every question must be answerable and every successor must owe the same output. The output may be a tuple of decisions. Uncertainty about other participants belongs in the list. A producer must justify that its list covers the reachable cases.

The public depth fixes the grammar. A source tree either returns a value at depth zero or asks a question and continues with one smaller tree per reply. A compiled [table](../examples/SextantTable.lean) either reads the final value or reads a question and carry from the current row. The next row address is `carry * replyCount + reply`. Only that address reaches the next table.

A deterministic [response](../examples/SextantResponse.lean) gives the next reply as a function of the entire question prefix and the next question. It can distinguish repeated questions. A hidden state admits such a response if all branches can be followed by legal transitions. Every total game admits responses, and every specified transition and admitted continuation can be extended to one. For a Boolean controller, safety is equivalent to meeting the debt on every admitted response.

## Comparing implementations

[The universal test](../examples/SextantOrder.lean) uses a hidden state consisting of an immutable Boolean and a response. It handles any request by revealing just that reply and passing to the corresponding subtree. Assign each old program the Boolean it would return. A replacement can settle all these debts exactly when it agrees on every response. The same test compares entire menus without changing the question or reply alphabet.

For one issued question, record the continuation behavior for each reply. [Equality](../examples/SextantSignal.lean) requires those records to agree. It also requires identical questions whenever some two continuation observations disagree. The first part follows by feeding every question the same reply and continuation. For the second, two distinct questions can lead to independent futures. Even ignoring a reply can leave the question observable.

A public client may specialize the decoder after a common question and transfer. A [profile](../examples/SextantProfile.lean) lists one continuation record per client. A replacement may merge two carries exactly when their assigned profiles agree. Its question must agree at every input whose profile has a nonconstant client. In the menu theorem a replacement can depend on the old policy and its assigned profiles. It must serve every hidden case for that assignment.

For finite cardinalities `q` questions, `r > 0` replies and `i` clients, let `D(n)` count Boolean behaviors at depth at most `n`. [Normal forms](../examples/SextantNormal.lean) and [counting](../examples/SextantCount.lean) give

    D(0)   = 2
    D(n+1) = 2 + q · (D(n)^r − 2)
    C(n)   = (D(n)^r)^i − 2^i

There are two constant behaviors. Every other continuation record fixes its first question. A profile forces the question when at least one client is active. This removes exactly the `2^i` profiles made entirely of constant clients. The count measures how many distinct carries a joint test can force. An individual program may need fewer.

## Compilation and live changes

1. [Search](../examples/SextantSolve.lean) tries one common question per uncertainty set. A question succeeds if every reply yields a solvable successor set. The leaf requires a common output.
2. [Group reports](../examples/SextantImage.lean) by equality of complete behavior. At each send, group rows by equality of the functions remaining after each possible reply. The outgoing question has already been used. It is absent from this second key.
3. [Compare trees](../examples/SextantTree.lean) by matching replies at equal questions and testing independent replies and continuations at unequal questions. Number the [classes](../examples/SextantClasses.lean) using a first representative, then recurse on the representatives and replies.
4. [Translate](../examples/SextantChange.lean) an outstanding row by finding a target row agreeing on every reply and continuation. A chain of certified translations composes. When the target is selected before dispatch, materialize the translated row directly in the outgoing vector.
5. [Execute](../examples/SextantExecute.lean) with a new worker after every question. Each complete run has an admitted response witnessing its output. For an emitted image the output equals the original debt. There are exactly `n + 1` vector reads for `n` questions, including the final decision. Publishing the initial report costs a separate lookup. The proof counts neither transport nor installation nor the work of translating an already issued carry.

## When there is a least implementation

[Minimum](../examples/SextantMinimum.lean) compares any two tables at the same depth. If each old row has an equivalent new row, a new carry can represent each reachable old carry. Distinct residual functions force distinct new carries. Repeating with every reply shows simultaneous minimality at every boundary of the generated image. This first conclusion fixes the response behavior.

A source cell is **rich** if every response belongs to at least one private state in that cell. Any two correct programs then agree everywhere. The compiler's report and carry widths are consequently least among all correct implementations in this model. Coverage is sufficient. The theorem does not require a decision procedure for coverage.

[Trade](../examples/SextantTrade.lean) explains why dropping the premise is dangerous. Each district has two households. A shared sensor exposes a bit per district, and a household sensor exposes the desired bit at a common index. The source permits exactly the agreements needed by that household. A district report and district carry work. A household report and a singleton carry also work. With at least two districts every singleton carry forces a distinct report per household. No single design achieves both minima for any finite number of districts greater than one.

[Frontier](../examples/SextantFrontier.lean) recovers exact search for arbitrary cells given a finite cover of the output type. Enumerate valid tree families and compile each. For every valid competing image its own unfolded family is present, and recompiling that family is no more expensive at any boundary. This gives a complete test for any downward-closed constraint on widths. The list may contain duplicates and dominated candidates. This is an exhaustive specification algorithm.

## Verification boundary

[Main audit](../examples/sextant-check.lean) · [Partial information audit](../examples/sextant-partial.lean)

All results quantify over types or arbitrary sizes. The execution theorem assumes total answer-preserving moves, honest table reads and the specified transfer relation. It preserves output observations. Questions, side effects of rejected questions, timing, transport fairness, stale packets and ownership of external resources need separate contracts when observable. Variable-depth schedules, mutable debts and a refinement proof for an actual network are open.
