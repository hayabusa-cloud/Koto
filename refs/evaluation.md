# Evaluation and Control

- Paul Blain Levy separates values from computations and describes how a stack represents pending computation. Koto uses these distinctions for returned values, sequencing and machine control states. [A Tutorial on Call-by-Push-Value, September 5, 2016, “Call-by-push-value” and “Stacks”](https://pblevy.github.io/papers/cbpvefftt.pdf)
- Jesse A. Tov and Riccardo Pucella relate delimited control to answer types and resource use. Koto fixes the answer type and tracks the affine use of a captured continuation. [A Theory of Substructural Types and Control, August 5, 2011, §6](https://users.cs.northwestern.edu/~jesse/pubs/substructural-control/CtlURAL-long.pdf)

These connections use the existing `Γ`, `Δ` and `Θ` planes and the boundary between source terms and their realization. Koto defines its own rules for the fragment. Preservation, adequacy and target correctness each require a proof for those rules. [Delimited control](../typing.md#ii6--delimited-control)

## Sequencing

Section 3.1 (p. 6) of Bauer and Pretnar reduces sequencing a returned value by substituting it in the open computation. Koto uses that step with the continuation’s own resource row. Its preservation witness for Boolean parameters is in the [local bind model](../Proof/BindCut.lean). [An Effect System for Algebraic Effects and Handlers](https://arxiv.org/pdf/1306.6316)

## One-shot effect handlers

Plotkin and Pretnar give exception raising the empty answer type in
Example 2.1. Figure 4 of Xia et al. relates the continuations of a
visible event for each possible answer. Koto also exposes the right to
dispose of saved frames, which its runner checks independently of the
answer type. [Handling Algebraic Effects](https://homepages.inf.ed.ac.uk/gdp/publications/handling-algebraic-effects.pdf) · [Interaction Trees](https://www.cis.upenn.edu/~stevez/papers/XZHH%2B20.pdf) · [Koto example](../examples/suspension.lean)

Hillerström and Lindley distinguish the deep continuation, which reinstalls the handler, from its shallow counterpart. Tang, Hillerström, Lindley and Morris relate the permitted use of a continuation to the resources captured by it. Maillard and colleagues relate effectful computations to specification monads, including predicate transformers. Koto's operation-tree model uses these distinctions to check which source obligations survive when a handler removes a question from an endpoint. [Shallow Effect Handlers](https://dhil.net/research/papers/shallow_effect_handlers-extended-aplas2018.pdf) · [Soundly Handling Linearity](https://arxiv.org/abs/2307.09383) · [Dijkstra Monads for All](https://arxiv.org/abs/1903.01237) · [Koto correspondence](../correspondence.md)

Hillerström, Lindley and Atkey give a stack semantics for deep and shallow handlers and relate it to generalised continuations. Koto uses the same delimiter distinction when deriving a saved context under a fresh formal answer. The empty-answer separation and the admission criterion are proved in the local frame model. [Effect Handlers via Generalised Continuations](https://www.dhil.net/research/papers/generalised_continuations-jfp2020.pdf) · [Open-frame model](../Proof/OpenHandler.lean)

Plotkin and Pretnar interpret a computation by giving meanings to its operations and return. In Koto an enclosing handler can act at each unanswered operation in a saved computation. Projecting to peer actions afterwards preserves the order visible at that operation. The local session theorem characterizes when this projection can be computed as a suffix. [Handling Algebraic Effects](https://lmcs.episciences.org/705) · [Protocol criterion](../Proof/ProtocolOrbit.lean)

Ghilezan, Pantović, Prokić, Scalas and Yoshida study message reordering under asynchronous multiparty subtyping. Their refinement can move a selection to one peer ahead of selections to other peers under the conditions in §3.1. Koto's handler theorem asks for equality of the entire observed action sequence and final state at one deterministic protocol. This observation determines which rearrangements qualify. [Precise Subtyping for Asynchronous Multiparty Sessions, POPL 2021](https://doi.org/10.1145/3434297)

## Recursion in call-by-value languages

Devesas Campos and Levy present recursively defined thunks in a calculus that separates values from computations. Forcing one starts its body with the thunk available for recursive use. Section 4 explains the connection to combining recursion and lambda in a call-by-value language. [A Syntactic View of Computational Adequacy, FoSSaCS 2018](https://link.springer.com/chapter/10.1007/978-3-319-89366-2_4)

Bauer and Pretnar give a closer effectful comparison. The operational rule for Core Eff's recursive binding substitutes a function for the recursive name. Its body is a computation whose effects are observed on application. [An Effect System for Algebraic Effects and Handlers, §2](https://arxiv.org/pdf/1306.6316)

Reynaud, Scherer and Yallop study the additional initialization problem posed by recursive data in strict languages. Their mode analysis and its implementation correspondence answer a different requirement from recursively calling a function. Koto's source contract needs recursive services and partial computations at this boundary. Its recursive function and existing Unit thunk express both. [A Practical Mode System for Recursive Definitions, POPL 2021](https://arxiv.org/pdf/1811.08134)

Lee, Crary and Harper distinguish the safety of a mechanized internal language from correctness of elaboration into it. The same distinction matters for Koto's proof over terms with erased type annotations. [Towards a Mechanized Metatheory of Standard ML, POPL 2007](https://www.cs.cmu.edu/~dklee/papers/tslf-popl.pdf)

## Polymorphism, resource usage and cost

Wadler derives uniform behavior from polymorphic types. Seidel and Voigtländer extend parametricity to statements about evaluation cost. Koto's identity result uses a concrete call-by-value reduction relation, a finite run on a symbolic argument and the number of ordinary and recursive calls. [Theorems for Free!, FPCA 1989](https://www.research.ed.ac.uk/en/publications/theorems-for-free/) · [Improvements for Free, QAPL 2011](https://arxiv.org/abs/1107.1203)

Atkey gives a quantitative account of usage in typing and substitution. Morris treats polymorphism across linear and unrestricted types in a qualified type system. Koto uses a finite usage calculation on its own operational syntax to check reusable closures, open substitutions and pure utility specialization. [The Syntax and Semantics of Quantitative Type Theory, LICS 2018](https://bentnib.org/quantitative-type-theory.html) · [The Best of Both Worlds, ICFP 2016](https://jgbm.github.io/pubs/morris-icfp2016-linearity-extended.pdf)

Bauer, Hofmann and Karbyshev characterize monadically parametric second-order functionals by question-and-answer strategies, including multiple functional arguments. Xia et al. model external events, silent execution and return in interaction trees. Koto derives the next event and ordered requests directly from its owned open terms and charges each concrete function call. [On Monadic Parametricity of Second-Order Functionals](https://www.cs.ox.ac.uk/files/5260/CS-RR-12-06.pdf) · [Interaction Trees, POPL 2020](https://popl20.sigplan.org/details/POPL-2020-Research-Papers/14/Interaction-Trees-Representing-Recursive-and-Impure-Programs-in-Coq)

## Unary calls in WebAssembly

The utility decoder reads length-delimited sections and width-bounded
unsigned LEB128 fields, including padded encodings. A custom section
has a UTF-8 name and opaque contents. It can appear at any section
boundary. Omitting the import section denotes an empty import list.
An explicit empty list encodes the vector count zero. The exported
function gets its argument from local zero and calls imported functions
by index. The checked fragment
uses a single `externref → externref` signature. [Binary values](https://webassembly.github.io/spec/core/binary/values.html)
· [Module layout](https://webassembly.github.io/spec/core/binary/modules.html)
· [Instruction encodings](https://webassembly.github.io/spec/core/binary/instructions.html)

Instantiation assigns the supplied functions to the module's imports.
A direct call resolves its function index in that instance. Two imports
can receive the same host function. [Module instantiation](https://webassembly.github.io/spec/core/exec/modules.html#instantiation)
· [Execution of instructions](https://webassembly.github.io/spec/core/exec/instructions.html)
