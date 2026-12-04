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

The Mallein stable-spine reproduction proves marked moving-corridor rates
for all 0<α≤2, the actual-BRW two-sided barrier bounds corresponding to
Theorem 3.1, and the two-sided selected-speed limit at the original increment
clock. Under the original extreme-child square moment (1.10) and weighted
tail assumptions, the actual speeds satisfy κ_X(log N)v_N→K>0 for minimum
selection; the source maximum-selection velocity ν_N=-v_N satisfies
κ_X(log N)ν_N→-K. The same actual endpoint speeds have fixed-N a.s./L¹
convergence from every deterministic full-capacity initial population.
Both sides share the derived clock/escape certificate K=-b C 2^α.
The upper-speed direction alone is proved under the leftmost first moment.

Printed limiting-law clock calibration and a first-moment version of the
full limit remain open. Exact assumptions, source-number correspondence and
remaining article obligations are in the [status index](FORMALIZATION_CHECKLIST.md)
and [source audit](docs/architecture/MALLEIN_STABLE_SPINE_AUDIT.md).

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
