# Design Rationale

The [kernel](../kernel.md) separates permission to request an operation, authority over a resource, and ambient observation. Combining these would let an effect declaration or contextual observation imply ownership. Runner evidence records a concrete observation without acquiring source authority.

The [notation ledger](../notation.md) complements the grammar: syntax determines what can be formed; notation identifies each symbol's sort, level, scope, and permitted abbreviation. This keeps source terms, proof obligations, and target witnesses distinct.

[Cont/Expr separation](../rules/workflow/two-world.md) keeps higher-order composition available for reasoning while making execution state explicit. Reification still requires correspondence and allocation evidence. Ordered [middleware](../realization/middleware.md) corresponds to source shallow handlers only in its admitted affine fragment.
