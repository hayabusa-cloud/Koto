# Choosing return codes independently

A participant submits a private choice. An event occurs after submission. Each participant needs an individual result. Which groups can share a relay, what should they send, and what must a relay remember between passes?

Grove gives an exact answer for deterministic two-pass trees over independent inputs. The [Lean examples](../examples/grove-check.lean) use Koto alone.

## Source and target

The source is a family of [typed terms](../examples/GroveSource.lean), one per participant. Each field name denotes a world observation. Naming a field in a specification does not grant its owner or the requesting participant network access.

    i ∈ I        w ∈ I → V         q ∈ Q
    e ::= pure y | field i | event | bind e (λx. e′)
    result(q,w)(i) = eval q w (terms i)

Evaluation substitutes the value of a field or event, returns a constant or evaluates a continuation at the preceding result. The Lean embedding uses total functions for continuations. A layout is an isomorphism between the named fields and a nested product. Input and result layouts can differ. The compiler must reproduce the whole named result for every world and event. This fragment has pure answers and no observations of intermediate messages.

A [port](../examples/GrovePort.lean) has input X, result Y, upward alphabet U and return alphabet D. Its upward bid a maps X to U. Its body interprets a return command using local state. A leaf retains its own input. A fork retains the two child bids, combines them by a fixed function u before q is known and splits the later command into two child commands. Descendants retain their own local state. A plan chooses a body k and a return code e from U × Q to D.

    Can(p,g)   iff   ∃ k e. ∀ q x. play k x (e (a x) q) = g q x

Only the parent of the outermost port sees q directly. For a tree rooted at a fork, its synthetic boundary can use a singleton bid and q itself as the command. The compiler fuses this boundary away.

## Why the fork can be compiled separately

Fix children with bids a and c, and parent bid b(x,z) = u(a(x),c(z)). Write h(q,x,z) = (L(q,x,z),R(q,x,z)). The theorem `cut` characterizes feasibility by four conditions.

1. Some e fits the parent. For each actual input pair, equal commands at its bid must imply equal answers there.
2. Holding q and x fixed, L cannot distinguish equal right bids. Holding q and z fixed, R cannot distinguish equal left bids.
3. The left child can produce L using (q,z) as its ideal request.
4. The right child can produce R using (q,x) as its ideal request.

These are exact for arbitrary carriers with inhabited child command types. A working fork induces both child plans by inlining the parent computation. Conversely take **any** fitting e and **any** two working child plans. For each reachable fork address (a,c,d), choose a representative (q′,x′,z′) that gives the address. Ask the left decoder for its command at (q′,z′) and the right at (q′,x′). At the actual x the left answer is L(q′,x,z′). Condition 2 replaces z′ by z. Condition 1 replaces q′ by q **at the actual pair**. The right proof exchanges the coordinates. The generated fork uses the address alone. No sibling input is sent to either child.

The proof uses the mixed world (x,z′). For [correlated inputs](../examples/GrovePromise.lean), `completion` requires a single total extension satisfying all cut tests. Separate extensions can give a false positive. Let both leaves hold the same index x and submit constant bids. The left answer is q(x) for an arbitrary late function q. Its ideal sibling knows x, so one value suffices in the isolated test. At the actual fork the whole function must factor through one command. For an index type equal to the value type and a fixed-point-free operation, `diagonalGap` rules this out by diagonalization.

## Width and placement

At a fixed bid b, classify requests q by the vector of answers over all x with a(x) = b. Equal vectors can share a command. Different vectors have a distinguishing input. The [width theorem](../examples/GroveWidth.lean) proves necessity and sufficiency of at most n distinct vectors per bid for a positive n-symbol return alphabet. The canonical label indexes the distinct rows. Repeated entries in a finite cover are harmless. A bid-independent code for arbitrary table queries must encode the whole table, while a bid identifying x lets the reply carry q(x) alone.

The upward question has two constraints. An external result r forces a bid to determine the function q ↦ r(q,x). Each bid class must also admit a common return code for all of its inputs. Theorem `blocks` is exact for a leaf. When the partition by exterior answers already fits the return alphabet, `least` proves that every other working bid recovers this one. Otherwise splitting a class may be essential.

## When upward functions follow from the source

The [solver](../examples/GroveSynthesis.lean) builds a certified solver for a leaf or for any two certified children. It tests capacity and cross-branch dependence recursively. It builds representative tables only for the selected deployment. A finite menu can vary upward functions, grouping, sites and costs. `cheapest` gives an optimum among allowed entries or rules all of them out. The caller must relate each entry to the same source. `localResult` gives the layout law. The finite implementation can still spend exponential time enumerating upward functions and tabulating input products.

For unrestricted upward alphabets there is a more direct construction. Give each cut a local class test consisting of the exterior and common-code obligations above. For a child the exterior includes the sibling's answer and any outside responses. Each use of an input in a parent transports equality of messages. In a tree include both maps x ↦ (x,z) and z ↦ (x,z) for every fixed sibling. The two implications guarantee a well-defined binary merger. The [assembly theorem](../examples/GrovePrincipal.lean) links the resulting parent bid and working children.

A report scheme is a family of equivalences closed under these uses, with every equivalence class passing the cut's test. Order schemes by inclusion of merged pairs. Greater means less information. The [principal calculation](../examples/GrovePrincipal.lean) finds the greatest scheme exactly when it exists.

1. To test merging x and y at a cut, force the pair, close under reflexivity, symmetry, transitivity and all uses at all cuts.
2. Test every class of that closure. A failed class persists in every scheme merging the pair because class validity passes to subsets. A passing closure is itself a witness.
3. Collect all pairs that passed. Check this union for closure and test all of its classes again. On success its rows are the canonical reports. Failure rules out a greatest scheme. Other incomparable implementations may exist.

[Finite saturation](../examples/GroveClosure.lean) adds one missing pair per iteration and needs at most the length of a cover of the tagged pairs. [Inference](../examples/GroveInfer.lean) uses the width test on masked rows. The finite result is a list of pairs. Two inputs produce the same membership vector exactly when some legal scheme can merge them, provided the final check passes. A vector is a representation of an equivalence class. Further encoding is required for narrow physical links. The theorem does not solve optimal selection among incomparable schemes.

## A global optimum from binary coarsening

Two legal reporting schemes admit a common coarsening if one legal scheme preserves every merge made by either of them, at every cut. With finite command alphabets and unrestricted upward alphabets, there is a greatest scheme **if and only if there is at least one legal scheme and every two legal schemes admit a common coarsening**. This holds on infinite input types, infinite request families and infinitely many cuts.

The [proof](../examples/GroveDirected.lean) separates the logical and operational issues. A failed exterior test has two witnesses. For a return code, checking a pair of requests at one input inspects two entries of the code. If every finite input subset fits, every finite collection of such tests has a common code. [Compactness](../examples/LoomCompact.lean) supplies one code on all requests because each entry has a finite menu. Thus every cut test has finite character.

Now collect every individually possible merge. Binary coarsening supplies transitivity and puts any finite subset of one proposed class inside a single legal class. Finite character makes the whole proposed class legal. The converse uses the greatest scheme as the common coarsening. The same argument works for any hereditary tests of finite character.

A failure need not be a missing pair. For three independent coordinates of a late Boolean vector, let the input select a coordinate and allow four reply symbols. Every pair of coordinates fits. All three together need eight symbols. The union is an equivalence but its single class fails. This illustrates why the last class check is essential.

The earlier Mast development already proves the return criterion, the representative argument and the common-completion law. Grove makes the finite tests and construction executable, studies universal adapters, and computes the greatest joint partition for a system of declared uses and hereditary class tests.

## Replacement after publication

[Open substitution](../examples/GroveReplace.lean) quantifies over all exterior results and all interior requests. With a nonempty old body type and an inhabited old command type, `full` reduces this quantification to two tests.

- Recover the old bid from the replacement bid.
- For each old body, supply one replacement body and a command adapter indexed by the new bid that handles every old command.

Necessity uses the old bid as exterior observation and an arbitrary old command as the late event. Sufficiency composes the adapter with each requesting context. The adapters compose transitively and can be installed inside a fork. For a coordinator that has retired, the new bid must additionally be computable from its retained record. If that record is the old bid, equality of old and new bids must induce the same partition. Descendant states remain available. This condition does not transfer lost leaf state.

## Cost contract

The [table compiler](../examples/GroveTables.lean) emits finite vectors addressed by mixed-radix indices. Each non-root vertex performs one upward and one return read. The fused root reads one cell containing both commands. For N non-root vertices the resulting answer and read count are exactly (g(q,w), 2N + 1). This matches direct tables on that tree with paired commands in one addressable word. There is no search on the execution path. The model charges neither addressing nor message delivery and gives no lower bound against different trees, larger words or specialized arithmetic.

The result covers this embedded fragment. It leaves source parsing, effectful continuations, discovery of unrestricted architectures and a verified machine backend open. The bounded-message study in Loom treats other network shapes.
