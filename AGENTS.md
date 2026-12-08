# Koto Contributor Guide

## Bootstrap

Read these files before changing the project:

1. [README.md](README.md)
2. [KOTO.md](KOTO.md)
3. [INDEX.md](INDEX.md)
4. [authority.md](authority.md)
5. [intake.md](intake.md)
6. [kernel.md](kernel.md)
7. [notation.md](notation.md)
8. [metatheory/properties.md](metatheory/properties.md)
9. [rules/workflow/reasoning.md](rules/workflow/reasoning.md)
10. [rules/workflow/operational-support.md](rules/workflow/operational-support.md)
11. [rules/workflow/two-world.md](rules/workflow/two-world.md)
12. [rules/runtime/packages.md](rules/runtime/packages.md)
13. [rules/INDEX.md](rules/INDEX.md)
14. [skills/INDEX.md](skills/INDEX.md)
15. [examples/INDEX.md](examples/INDEX.md)
16. [notes/INDEX.md](notes/INDEX.md)
17. [refs/INDEX.md](refs/INDEX.md)
18. [rules/workflow/proofs.md](rules/workflow/proofs.md)

## Editing

- Preserve the declared calculus, assumptions, and source-to-target correspondence. Keep mathematical statements precise and navigation concise.
- Use mathematical notation for syntax, judgments, rules and equations. Explain what a rule means, when it applies and how to check it in ordinary English.
- Keep product documentation self-contained, with local references in this repository and source provenance in `refs/`.
- Keep Koto's Lean sources, project configuration, correspondence, and audit self-contained under the [proof policy](rules/workflow/proofs.md).
- Update affected indexes and links. Distinguish declared obligations from checked theorems.
- Describe behavior, proof assumptions, and checks readers can reproduce. Keep development logs, review dates, and local benchmark reports out of distributed files. Use publication dates and source versions to identify references.
- Preserve the license unless license changes are explicitly requested.
- Verify the complete distribution before claiming publication completeness; untracked files are absent from a Git snapshot.
