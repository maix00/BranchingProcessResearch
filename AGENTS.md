# Working in Research

Read the pinned Core [CONTRIBUTING](.lake/packages/BranchingProcess/CONTRIBUTING.md),
[abstraction review](.lake/packages/BranchingProcess/docs/development/ABSTRACTION_REVIEW.md),
[module conventions](.lake/packages/BranchingProcess/docs/development/MODULE_CONVENTIONS.md)
and [verification guide](.lake/packages/BranchingProcess/docs/development/VERIFICATION.md).
Those principles remain authoritative; this file is the short working entry.

1. Read the precise reference version, statement and proof; distinguish it from a strengthening.
2. Search pinned Mathlib, Core and existing Research proofs. Compare actual hypotheses and conclusions.
3. Put reusable definitions, new proofs and necessary generalizations in Core. Research keeps
   independent source statements, comparisons and recovered reference routes; Core never imports Research.
4. Reuse the general Core result without compatibility aliases or parallel production interfaces.
   A countable-index theorem covers natural indices; an order-dual bound need not be reproved.
5. Use semantic names and owners. Keep original source claims distinct from new research results,
   explicit assumptions and genuine gaps; update the existing status index concisely.
6. Pin a complete public Core SHA. Check actual builds, independent comparators, source routes
   and the existing axiom validator before reporting success. Do not create a second check framework.

Follow the [provenance rules](README.md) for source authorship, human and AI
contributions, actual review status and bidirectional metadata correspondence.

Organize source comparisons under their bibliography subtree using the existing
Challenge/Solution/Comparator pattern. Do not infer novelty, consent or registry acceptance.
Do not add long process audits, modify the frozen thesis/PDFs or register externally.
