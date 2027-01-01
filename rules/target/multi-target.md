# Multi-Target Canon

The same endpoint can drive a Go service and clients written in several languages. Give each target a mapping from the same Koto contract.

## Rules

1. **Start from Koto.** Describe the behavior and obligations in Koto before choosing a target representation.
2. **Keep reusable guidance.** Record a rule, procedure, note, reference or example when it will help with another mapping.
3. **Use one contract.** Derive the Go, C#, C++, TypeScript and WebAssembly representations from the same model.
4. **Account for cost.** Preserve the model’s meaning and state what each target operation costs, including work the host performs.
5. **Separate design from delivery.** Keep the mapping guidance reusable during development. Record release claims and implementation plans separately.

## Active Surface

The finite endpoint compiler generates all five targets from one checked table. Lean establishes the offered action and the next position. The host supplies the physical operations.

| Input | How the host advances it |
| --- | --- |
| [Finite instruction graph](../../realization/endpoint-ir.md#project-to-a-host-driven-target) | Read `KotoOffer(pc)`, perform the action and pass the result to `KotoNext`. |
| [Linked protocol role](../../realization/ports.md#bind-a-custom-transport) | Match a delivery to its peer and exchange with `KotoCommitExchange`. |
| [Go endpoint with bound methods](../../compiler.md#concrete-host-contract) | Call `Step` to invoke the concrete operation on the host. |

Follow the [workflow](../../intake.md) or browse the [rules](../INDEX.md), [skills](../../skills/INDEX.md) and [design notes](../../notes/INDEX.md).

## Formal Reference

- [Kernel](../../kernel.md)
- [Reasoning workflow](../workflow/reasoning.md)
- [Source and target reasoning](../workflow/two-world.md)
