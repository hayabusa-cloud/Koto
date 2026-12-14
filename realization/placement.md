# One answer for two rooms

Two galleries can change their admission rules independently. Each owner needs to decide what can open now. If the plans change again, the owners may need to know exactly which departures their observers had seen. Can one later yes or no answer settle both histories?

Start with the [follow-up table](discovery.md#can-the-sender-keep-just-one-bit) for each gallery. A key names a report. Several reports may allow the same immediate decisions. A label names either one such report or a pair that the retained bit can distinguish. Where the observers run determines what they can send together.

## Use the checked tables

Run `koto link -followup -receipts N` with each discovery policy and rollout. Decode each checked result’s `applied.rollout.receipts` object into a [`receipt.Table`](../receipt/receipt.go). Keep the group order, plans and attempt identity with each table. The package checks the inverse lists. The linker establishes when the labels preserve permission to publish.

Here both rooms happen to use the same policy. In each room, label 1 means that exactly one of the two departures was reported. This [runnable example](../receipt/receipt_test.go) uses `code.hybscloud.com/koto/receipt`.

```go
t := receipt.Table{
    Labels:   []int{0, 1, 1, 2},
    Followup: [][2]int{{0, 0}, {1, 2}, {3, 3}},
}
p, err := receipt.Compose(t, t)
if err != nil {
    panic(err)
}
message, bit := p.Encode(1, 2)        // send 9 and keep false
fmt.Println(p.Project(message))      // 1 1
fmt.Println(p.Decode(message, bit))  // 1 2
```

**One observer sees both reports.** Send `message` and keep `bit` for this attempt. The owner projects the local labels immediately. Swapping the reports to (2, 1) sends the same 9 and changes the answer to true. The original decisions still agree. If either owner later needs the exact history, one answer recovers both keys.

**Each observer sees only its own report.** Call `east, west := p.Split()` before either report arrives. Give each site its own `Sender`. Each calls `Encode(key)` and sends its message. One passes the key through. The site selected by `Retains()` keeps the answer. Each owner can call `Project` immediately and `Decode` with the same answer later. These senders need no exchange between observers.

Compute keys from the original groups. Check incoming message ranges against `Size()` and match each message to its attempt before indexing. A recovered key describes an earlier observation. The host still checks the new plan and who holds the right to publish.

## Add another observer

Use `senders, err := receipt.Separate(tables...)` for any nonempty list of independent sites. It returns one sender per input table. Only one site can leave its first message ambiguous. The best choice depends on the fraction of labels per key. The host can choose it when installing the tables, before seeing a single departure.

In the [three-gallery example](../examples/gallery/testdata/placement_test.go) the fractions are 3/4, 20/32 and 22/32. The second gallery keeps the answer. The first messages have 4 × 20 × 32 = 2,560 possible combinations. Choosing the first or third gallery would require 3,072 or 2,816. The scan compares two fractions at a time, so the total number of combinations can exceed a machine word. Ties go to the last minimum in input order.

## What placement changes

For the example, two separate observers need 12 possible first messages between them. If both tried to use just their three labels, the first pair (1, 1) would leave four possible report pairs and only two answers. One observer must distinguish all four of its own keys. A shared observer needs just ten messages. The nine label pairs suffice except at (1, 1), where one extra message distinguishes opposite answers from equal ones.

This argument requires every pair of reports to be possible. If only (1, 1) and (2, 2) can occur, both observers can send label 1 and a single answer identifies the pair. A constraint on which reports can coexist changes the problem.

In the [gallery run](../examples/gallery/testdata/placement_test.go), each site can report any subset of five departures. One site can credit Lily’s departure in its snapshot. The resulting tables differ.

| First messages | Count | Fixed field | Including one of seven destinations |
| --- | ---: | ---: | ---: |
| Shared observer | 560 | 10 bits | 12 bits |
| Separate observers | 640 | 10 bits | 13 bits |

The last column assumes that the destination must be known immediately and that the destination and first message are packed together without gaps. Seven times 560 fits in 4,096 values. Seven times 640 does not. These counts exclude the follow-up, routing, session identity and transport framing. [Why these bounds are exact](../correspondence.md#linked-execution-and-kernel-judgments)

## When the follow-up can disappear

Suppose the receiving owner may see both keys immediately. Each publisher sees only its own label and later the requested report. If the exchange itself is private to the host, the owner can keep the keys in the same ten bits and answer locally. There is no bit to retain at the sender. The empty report pair requires a label of its own, so even allowing a later bit cannot make this field narrower.

```go
word := uint16(x)<<5 + uint16(y)     // each key is in [0, 32)
east, west := int(word>>5), int(word&31)
```

The [word proof](../examples/gallery/Placement.lean) recovers both keys and the same publisher labels. This choice needs permission to reveal the reports early. Keep the two stages when the timing or the messages are observable, when the owner lacks that permission, or when the protocol requires a separate exchange. Packing other fields together can also make the smaller alphabet worthwhile.

The Go implementation indexes the local tables once. It keeps no table of report pairs. Encoding, projection and recovery each use a constant number of word operations and lookups per site. For `Compose`, both chosen alphabet sizes must fit in an `int`. Run `sh examples/gallery/play.sh` from the repository root with the matching `koto` on `PATH` to compare all 1,024 pairs with [Lean](../examples/gallery/Placement.lean), replay the handoffs and check all 4,096 triples.
