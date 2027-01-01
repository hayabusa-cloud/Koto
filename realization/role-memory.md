# Changing the scoreboard

A keeper can remember which way to dive and forget the score. In the [penalty series](roles.md), a goal makes the keeper switch sides. Two goals bring the keeper back to the same instruction. A spectator who opens a scoreboard can tell those histories apart.

Suppose the spectator can choose either of two views.

- **Score** shows the number of goals modulo four immediately.
- **Replay** opens after the next two kicks and shows both verdicts.

How long can the spectator change their mind? Until the first verdict arrives, the keeper can offer cancellation with one extra bit. Keeping the choice open for one more kick takes two.

[Lean proof](../examples/penalty-kick/series/Memory.lean) · [Executable comparison](../examples/penalty-kick/series/memory.mjs) · [Related work](../refs/role-memory.md)

## One bit or two

The keeper's side already gives the low bit of the score. One more bit completes it. Once the spectator commits to replay, the old score can be forgotten. The same bit can hold the first verdict until the second arrives.

If the spectator can still cancel after the first verdict, the high score bit and that verdict both matter. Request replay after the third kick and pause after the fourth. Write 1 for a goal and 0 for a save. All four rows leave the keeper at address 0, with one more verdict due.

| Verdicts | Cancel and ask for the score | Continue and see a save |
|---|---:|---|
| 0000 | 0 | 00 |
| 1111 | 0 | 10 |
| 1100 | 2 | 00 |
| 1001 | 2 | 10 |

Any two rows differ in at least one column. A local implementation must distinguish all four rows before it learns the spectator's decision. Two bits suffice by keeping the high bit and the latest verdict.

Close cancellation as the first new verdict commits and the two needs never overlap. The keeper can overwrite the high bit with that verdict in the very same step.

| Public phase | No cancellation | Cancel before the first verdict | Cancel before either verdict |
|---|---:|---:|---:|
| Before selection | 1 | 1 | 1 |
| Two verdicts left | 0 | 1 | 1 |
| One verdict left | 1 | 1 | 2 |
| Answer delivered | 0 | 0 | 0 |

These are bits of local information beyond the current keeper address and the request phase. A host must supply or store that phase. The count excludes the output itself, which is delivered on the final transition. It makes no claim about object size or allocation.

## Deriving a table

Fix a deterministic reference state $x$, a visible address $p(x)$ and a command alphabet. The address includes the phase. Its successor must be determined by the current address and command alone. A local table also reads one private tag. A command can commit an event, request a view, cancel, or report a pending poll. A new request during a pending selection is ignored. After delivery this observer stops.

Let $F_x(w,a)$ be the answer to command $a$ after command sequence $w$ starting in $x$, including the possibility of no answer. At each reachable address $p$, the exact number of tag values needed is

$$
N(p) = |\{F_x \mid x \text{ reachable},\ p(x)=p\}|.
$$

If two paths have the same address and tag, a deterministic table gives the same answers under every continuation. Conversely, choose one name per distinct function at that address. Looking up the empty continuation gives the immediate answer. Prefixing all continuations by the current command gives the successor function, so its name is well defined. The proof of `Model.exact_memory` allows different paths to the same state to use different tags. Even that freedom cannot improve the bound.

For finite machines the [driver](../examples/penalty-kick/series/memory.mjs) starts with one class at each public address. It splits classes whenever some command gives different answers or leads to different successor classes. At convergence it checks every reachable transition against the resulting table. The Lean theorem establishes the characterization. The JavaScript implementation is an independent finite calculation.

## How notice changes the answer

Write $Q_t(h)$ for the selected value on event history $h$ and $d_t$ for the number of additional commits promised before delivery. Compare two histories at the same public address.

| Phase | When the same tag suffices |
|---|---|
| Idle | For every target $t$ and every event suffix $w$ of length at least $d_t$, the two values $Q_t(h w)$ agree. |
| Waiting with cancellation closed | The values for the selected target agree after every suffix of length exactly the remaining number of commits. |
| Waiting with cancellation open | Both the preceding tests hold. |

The idle test includes longer suffixes because the request itself may come later. If equal target values always evolve equally on the same input, testing exactly the deadline suffices. A projection can fail this condition. In `Menu.later_request` two different hidden bits give the same next display and different displays one event later.

Each target locks its last $k$ commits. With $r$ commits left, a cancellation is accepted exactly when $r > k$. Once the window closes it stays closed. Canceling restores every option that was available before selection and leaves committed play intact. This explains why the idle test is necessary while the window is open. It also suffices for all later cancellations because agreement for every sufficiently long suffix persists after one more event. `Menu.exact_profile` covers any number of requests and cancellations. A poll that would block leaves the count unchanged.

## Choosing windows together

Add a third view. Like replay, it waits two kicks, but it shows only the final verdict. With one extra bit we can keep cancellation open for this view right up to delivery. The bit holds the score until the last verdict supplies the answer. Replay still needs its earlier cutoff.

This works for any menu with **one publicly identified request at a time**. Fix the events, views, delays and set of allowed tags at each address. If any policy fits, there is a single policy that allows every cancellation allowed by any fitting policy. In particular, the longest feasible window for each view can be offered simultaneously.

Three facts make this possible.

1. Changing the windows preserves reachability. To reach the same idle state after a cancellation, replay just the committed events. To reach a waiting state, also issue the last request at the same point.
2. At a waiting address only one question about the policy matters. Can this request be canceled now? The two rows of the waiting test above cover every policy. Idle and delivered addresses are independent of the windows.
3. Use the local names that fit each phase, then derive the transitions between them. This last step matters because different tables may assign the same name to different histories.

For a finite menu, compute widths twice, first with cancellation closed everywhere and then with it open everywhere. If the closed test exceeds the budget, no policy fits. Otherwise, for each view, lock the last $k$ commits where $k$ is the largest remaining count at any address where the open test exceeds the budget. Use zero if there is no such address. The closed test always requires at most as many tags as the open test because it drops the idle comparison.

`Menu.two_tests`, `Menu.combine` and `Menu.widest` prove the local criterion, composition and existence of the widest policy. The driver checks the finite calculation against all nine pairs of windows for replay and the final verdict. A hidden request, simultaneous views, or events disabled by a request would change the argument.

## A relay with more players

In a relay, the current holder and the next challenger can be any two players. The score view names the holder immediately. The panel waits for two challenges and shows the two challengers. A successful challenge changes the holder. An unsuccessful one leaves the holder in place.

Let player $a$ take the baton, request the panel, then let player $b$ challenge unsuccessfully. Cancellation can reveal $a$. A final challenge by a fixed player reveals $b$ on the panel. Every ordered pair is possible, including $a=b$ under this input contract. The address is constant within the phase. With $n$ possible names, the peak is $n^2$ tags if cancellation remains open after the first challenge. Closing it at or before that challenge needs $n$ tags. The implementation reuses the holder's slot for the first challenger. With eight players this is three bits instead of six. `Relay.capacity` gives the exact coding condition for any nonempty player alphabet.

## Replay and scope

From the repository root with the pinned Lean toolchain, Node.js and `koto` on the path, run

```sh
lake build Proof.Audit
lake env lean -DwarningAsError=true examples/penalty-kick/series/Memory.lean
node examples/penalty-kick/series/memory.mjs
```

The driver compiles the [keeper](../examples/penalty-kick/series/keeper.koto), [score keeper](../examples/penalty-kick/series/score.koto) and [referee](../examples/penalty-kick/series/referee.koto) to WebAssembly. It starts both keepers at kickoff and follows the [history table](roles.md#move-to-the-state-reached-by-this-match). At each of the eight reachable pairs of keeper address and tag, it tries both bit values on pending and committed polls. A pending poll leaves the address and tag unchanged. A committed send ignores the bit. Only a committed verdict can change the score.

The [check](../examples/penalty-kick/series/score.mjs) compares each of the 32 destinations with the address reached by the score keeper, even when play returns to a familiar position. Once the addresses agree, the same pair always has the same next choices. This covers matches of any length for these two machines.

The separate cancellation experiment supplies all 32 five-shot words to the referee. For each of the three policies, it tries to cancel before the first verdict, before the second, or never. These 288 runs include early returns when a score is requested. The relay calculation explores all reachable reference states for 2, 3, 4 and 8 players.

The score and panel in the cancellation experiment are host observations. The compiler derives exact address tracking for a fixed pair of roles. The driver derives the wider choice of views and cancellation policies. A host with a separate event log, a peer supplying answers, or a restricted striker has different information available. Neither the observer nor cancellation transfers a session, releases a buffer or establishes a consistent distributed cut.
