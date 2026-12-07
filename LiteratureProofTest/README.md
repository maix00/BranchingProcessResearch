# Source statements and retained proof routes

Each result group below has an explicit `Challenge.lean`, a `Solution.lean`
using Core, `Comparator.lean`, `comparator.json` and `formalization.yaml`.
Every target spells out its assumptions and conclusion independently; none is
an alias to the type of a completed theorem. The fixed public Core revision is
checked against both the manifest and the actual dependency checkout.

| Reference | Result group | Independently checked scope |
|---|---|---|
| Biggins–Kyprianou (2004) | [LineMass](BigginsKyprianou2004/LineMass/Challenge.lean) | Expected harmonic line mass/spine entrance and the frozen-mass martingale, with generation observability explicit. |
| Feller (1971), II, XVII.5 | [GaussianTruncation](Feller1971/GaussianTruncation/Challenge.lean) | Gaussian-domain truncation consequence of Theorem 2; this does not certify the entire attraction criterion. Core needs only eventual scale positivity. |
| Mallein, arXiv:1503.03762v2 | [SurvivalLower](Mallein2018Stable/SurvivalLower/Challenge.lean) | Lemma 3.4 at the original increment clock, reflected to minimum selection; finite positive moments are derived. |
| Mogul'skii (1974) | [SmallDeviations](Mogulskii1974/SmallDeviations/Challenge.lean) | Theorem 3's finite-variance continuous corridor and Theorem 4's relative M-class inner/outer rates; terminal-left and index-one assumptions are explicit. |
| Shi (2015), Chapter 4 | [SpinalDecomposition](Shi2015/SpinalDecomposition/Challenge.lean) | Selected-child support, conditional address formula (4.9), full state-path law (4.10), ordinary tree law and joint independent ordinary descendant trees. |
| Wang (2026), unpublished dissertation | [TrajectoryAndSpeed](Wang2026AsymptoticSpeed/TrajectoryAndSpeed/Challenge.lean) | Theorems 1.1 and 1.2 in their original stronger moment range, obtained from production results with weaker assumptions. |

Run `python3 scripts/check-literature-interfaces.py`. It builds all six groups,
freshly checks the thirteen Solution declarations, and reuses Core's reviewed
axiom validator. This is local mathematical comparison, without external
registration, official sandbox or renewed NanoDa certification.

The existing 61 manifest entries preserve recovered arguments and necessary
source-specific support. They are advisory proof-route checks, rather than
61 additional public results or duplicate production interfaces. Source
versions, recovery commits and correspondence limits remain in those manifests.
The former materialized finite-variance fixture is now the ordinary typed
Mogul'skii comparison; its old templates and receipt are recoverable at revision
`567071f956cc86e03832021995fdb50ea4cfca03`.

Mallein's §4 actual selected-cycle construction, cycle law and raw-clock speed
combination still require production migration. In particular, the source
entries `SelectedCycles.selectedPopulationRankPosition_le_cycleState`,
`SelectedCycleLaw`'s IID mark construction,
`SelectedCycleFirstMoment.event_integral_abs_displacement_le` and
`SelectedLimit.exists_speeds_with_rawClock_limit` are not presented as Core
public theorems here. The original square-moment raw-clock source proof is
checked; a uniform vanishing first-moment failure cost and identification of
the printed limiting-law clock remain separate unresolved claims.

`Results/NBranchingRandomWalk` contains the independent research interface and
its model adapters. Known literature results belong to the bibliography tree
above. Mathematical source authorship, formalization contributions and actual
human review are recorded separately in the existing provenance documents.
