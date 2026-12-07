# BranchingProcessResearch

Literature proof reproductions, source audits and independent verification of
results proved in [BranchingProcess](https://github.com/maix00/BranchingProcess).
Production mathematics and both main N-BRW theorems live in Core. The status
index distinguishes preserved source arguments, Core extensions and remaining normalization issues. This repository requires Core at a complete immutable public
Git SHA and maintains no copy of `BranchProc/`.

```sh
lake build
python3 scripts/check.py --output-dir .lake/research-checks
python3 scripts/check-result-interface.py
python3 scripts/check-literature-interfaces.py
```

The Mallein stable-spine reproduction proves marked moving-corridor rates
for all 0<α≤2, the actual-BRW two-sided barrier bounds corresponding to
Theorem 3.1, and the two-sided selected-speed limit at the original increment
clock. Under the original extreme-child square moment (1.10) and weighted
tail assumptions, the minimum-selected endpoint speed u_N satisfies
κ_X(log N)u_N→K>0. The source maximum-selected actual velocity is v_N=-u_N,
so κ_X(log N)v_N→-K. Mallein's ν_N is the positive comparison scale, not
that actual velocity. Fixed N and every deterministic full-capacity initial
population have a.s./L¹ convergence of the selected minimum divided by time.
Both sides share the derived clock/escape certificate K=-b C 2^α.
The [independent speed comparison](LiteratureProofTest/Mallein2018Stable/Speed/Challenge.lean)
now verifies the complete two-sided Core result under only the leftmost positive
first moment, for arbitrary countable original offspring slots. The original
square-moment proof remains in the same bibliography subtree.

The literal all-positive exact-root normalizer (1.7) fails even for every centered Gaussian of positive variance: its root infima tend to zero. The independent normalization target verifies this obstruction, including ordinary self-attraction and the sign condition. The speed comparison instead derives a diverging unit original-increment-clock normalizer, its consistently rescaled stable reference law and the actual closed-corridor escape constant. This corrected statement is not asserted equivalent to the printed normalizer. Exact assumptions, source-number correspondence and
remaining article obligations are in the [status index](FORMALIZATION_CHECKLIST.md)
and [source audit](docs/architecture/MALLEIN_STABLE_SPINE_AUDIT.md).

The N-BRW leftmost-position L¹ limit and speed asymptotic share one independent
Challenge/Solution/Comparator interface in `Results/NBranchingRandomWalk/`.
Its ordinary nested project contains two intentional Challenge placeholders;
its definitions, Solution and model-identification proofs have none. Challenge
is excluded from ordinary production and literature regression targets. Source
reproduction, kernel verification and mathematical source review are distinct.

The [literature comparison index](LiteratureProofTest/README.md) groups six
references by their principal results. Twenty independently stated targets
have checked Core specializations and explicit source scopes. Their Challenges
have no placeholders. Original proof routes remain in the same bibliography
subtrees, with printed-clock and production-migration gaps recorded separately.

The original mathematical source is WANG Yiyang’s March 2026 thesis, Theorems
1.1 and 1.2, with subsequent proof review. Élie Aïdékon provided substantial
guidance on the thesis as a whole; mathematical discussions with Aïdékon and
Paul WANG occurred between March and May. Later formalization may use material
arising from those discussions; precise attribution of particular later ideas
and agreement to subsequent uses remain unresolved. See ACKNOWLEDGEMENTS.md
and the result’s RESTART_PROVENANCE.md for AI proof-generation contributions,
source chronology and the limits of available provenance evidence.

For each independent result group, `formalization.yaml` identifies the original
mathematical source and exact result when applicable, the nature of the
contribution (reproduction, specialization, correction or extension), the human
formalization contribution, AI tools and their evidenced roles, and actual
human review status. Distinguish these from mathematical source authorship;
unknown provenance stays explicit. The metadata and comparator identify the
same fixed public Core SHA and owner declarations. Core's corresponding module
cites the result group's relative metadata path as documentation, while
remaining self-contained with its mathematical source reference. Literature
proof routes remain in `LiteratureProofTest`; independent interfaces to new
results or genuine extensions belong in `Results`, without duplicating Core
proofs. A literature comparison may verify the original statement using a
stronger Core theorem, but must not present the extension as the original
statement.

No novelty, priority, coauthorship, consent or endorsement is inferred.
This Research result will not be registered with Palomar. Local comparator
checks do not claim official registry acceptance. The canonical project website
remains https://maix00.github.io/BranchingProcess/; simulations are maintained in
[BranchingProcessSim](https://github.com/maix00/BranchingProcessSim).
