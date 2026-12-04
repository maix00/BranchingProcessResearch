# BranchingProcessResearch

Literature proof reproductions, source audits and independent verification of
results proved in [BranchingProcess](https://github.com/maix00/BranchingProcess).
The complete reusable mathematical development and both main N-BRW theorems
remain in Core. This repository requires Core at a complete immutable public
Git SHA and maintains no copy of `BranchProc/`.

```sh
lake build
python3 scripts/check.py --output-dir .lake/research-checks
python3 scripts/check-result-interface.py
```

The Mallein stable-spine reproduction includes marked moving-corridor rates
for all 0<α≤2 and the actual-BRW two-sided barrier bounds corresponding to
Theorem 3.1 at the explicit original increment clock. The positive entrance
box, exact floor prefix, global mark cutoff, actual moments and Remark 3.2
large-time actual-BRW probability bounds are proved, including exact
capacity-clock polynomial bounds. Critical-scale existence is derived.
The actual fixed-N a.s./L¹ speeds and the raw-clock upper-speed direction
(right selection), with explicit clock/escape constant, are proved for all
0<α≤2 under the weighted tail and leftmost first moment. A bounded
supercritical growth subfamily and its strict deadline budget are
also proved, together with the actual ordinary survival/fresh-growth product
and the absorbed population terminal non-overflow bound exp(-N*p*rho_m)
from N independent original roots.
Core's existing coupled trajectory now supports a strict full-slice comparison
through first overflow for finite causal auxiliary populations. The actual all-time no-crossing bound exp(-N^delta) is proved for every
sufficiently large fixed deadline multiplier at the raw stable clock. The
original restart now gives an actual finite-N speed budget under the source
extreme-child square moment, with exact failure-law transfer and joint cycle
IID. Its stable-scale error now vanishes and the original-square-moment
lower-speed direction is proved for actual field endpoints at the certified
raw clock. Common-certificate full-limit assembly and printed-clock
calibration remain distinct remaining tasks; see [the status index](FORMALIZATION_CHECKLIST.md) and
[source audit](docs/architecture/MALLEIN_STABLE_SPINE_AUDIT.md).

The N-BRW leftmost-position L¹ limit and speed asymptotic share one independent
Challenge/Solution/Comparator interface in `Results/NBranchingRandomWalk/`.
Its ordinary nested project contains two intentional Challenge placeholders;
its definitions, Solution and model-identification proofs have none. Challenge
is excluded from ordinary production and literature regression targets. Source
reproduction, kernel verification and mathematical source review are distinct.

The original mathematical source is WANG Yiyang’s March 2026 thesis, Theorems
1.1 and 1.2, with subsequent proof review. Élie Aïdékon provided substantial
guidance on the thesis as a whole; mathematical discussions with Aïdékon and
Paul WANG occurred between March and May. Later formalization may use material
arising from those discussions; precise attribution of particular later ideas
and agreement to subsequent uses remain unresolved. See ACKNOWLEDGEMENTS.md
and the result’s RESTART_PROVENANCE.md for AI proof-generation contributions,
source chronology and the limits of available provenance evidence.

No novelty, priority, coauthorship, consent or endorsement is inferred.
This Research result will not be registered with Palomar. Local comparator
checks do not claim official registry acceptance. The canonical project website
remains https://maix00.github.io/BranchingProcess/; simulations are maintained in
[BranchingProcessSim](https://github.com/maix00/BranchingProcessSim).
