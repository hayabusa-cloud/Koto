# Design Rationale

The [kernel](../kernel.md) separates permission to request an operation, authority over a resource, and ambient observation. Combining these would let an effect declaration or contextual observation imply ownership. Runner evidence records a concrete observation without acquiring source authority.

Consider the [echo trace](../intake.md#follow-a-buffer-through-an-exchange). Closing the session ends communication. The final completion ends the runtime’s loan. At that point the endpoint can release the buffer, and it still owns the buffer until the release commits.

The grammar determines which expressions can be formed. The [notation ledger](../notation.md) gives each symbol its sort, level, scope and permitted abbreviations. Together they distinguish source terms, proof obligations and target witnesses.

[Cont/Expr separation](../rules/workflow/two-world.md) keeps higher-order composition available for reasoning while making execution state explicit. Reification still requires correspondence and allocation evidence. Ordered [middleware](../realization/middleware.md) corresponds to source shallow handlers only in its admitted affine fragment.

A [local report](../realization/retained-reports.md) can omit a distinction only in relation to a specified set of future uses. Keeping the answer for every revision of a fixed room can still lose the ability to move one region independently. Declare which changes of partner must remain possible before choosing what to retain.
