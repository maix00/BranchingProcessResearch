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
| Mallein, arXiv:1503.03762v2 §4.4 | [RestartCycles](Mallein2018Stable/RestartCycles/Challenge.lean) | Actual joint stopped-cycle IID law and the first-moment event-cost specialization, including an exponential one-sided remainder; this group checks the finite-cycle estimates. |
| Mallein, arXiv:1503.03762v2 (1.6)–(1.7) | [Normalization](Mallein2018Stable/Normalization/Challenge.lean) | For every positive Gaussian variance, ordinary self-attraction and the nontrivial sign condition hold, but the literal all-positive exact-root normalizer tends to zero and cannot yield the stated attraction. |
| Mallein, arXiv:1503.03762v2 Theorem 1.1 | [Speed](Mallein2018Stable/Speed/Challenge.lean) | Both original-increment-clock speed limits and fixed-N endpoint L¹ convergence under a one-sided first moment; the minimum-endpoint supremum formula, derived unit-clock stable reference and actual closed-corridor escape constant are certified; this is a corrected convention, and does not identify all ranks of the same population. |
| Mallein, arXiv:1503.03762v2, Lemma 4.4 | [CommonSpeed](Mallein2018Stable/CommonSpeed/Challenge.lean) | Fixed-size population common endpoint speed in the original square-moment range. |
| Mallein, arXiv:1503.03762v2, Lemma 4.3 | [PopulationDiameter](Mallein2018Stable/PopulationDiameter/Challenge.lean) | Sublinear diameter in the original square-moment range. |
| Mallein, arXiv:1502.07390v3 Theorem 1.1 | [Endpoint](Mallein2019CriticalRate/Endpoint/Challenge.lean) | Original-sign almost-sure critical-rate endpoint limits from one root, with eventual terminal capacity filling derived. |
| Mallein, arXiv:1502.07390v3 Theorem 4.2 | [Profile](Mallein2019CriticalRate/Profile/Challenge.lean) | Repaired varying-capacity endpoint limits with a one-sided terminal cubic little-o condition; arbitrary positive continuous profiles are not asserted. |
| Mogul'skii (1974) | [SmallDeviations](Mogulskii1974/SmallDeviations/Challenge.lean) | Theorem 3's finite-variance continuous corridor and Theorem 4's relative M-class inner/outer rates; terminal-left and index-one assumptions are explicit. |
| Shi (2015), Chapter 4 | [SpinalDecomposition](Shi2015/SpinalDecomposition/Challenge.lean) | Selected-child support, conditional address formula (4.9), full state-path law (4.10), ordinary tree law and joint independent ordinary descendant trees. |
| Wang (2026), unpublished dissertation | [TrajectoryAndSpeed](Wang2026AsymptoticSpeed/TrajectoryAndSpeed/Challenge.lean) | Theorems 1.1 and 1.2 in their original stronger moment range, obtained from production results with weaker assumptions. |

Run `python3 scripts/check-literature-interfaces.py`. It builds all thirteen result groups,
freshly checks the twenty-four Solution declarations, and reuses Core's reviewed
axiom validator. This is local mathematical comparison, without external
registration, official sandbox or renewed NanoDa certification.

The recovered proof-route manifest entries preserve arguments and necessary
source-specific support. They are advisory proof-route checks, rather than
additional public results or duplicate production interfaces. Source
versions, recovery commits and correspondence limits remain in those manifests.
The former materialized finite-variance fixture is now the ordinary typed
Mogul'skii comparison; its old templates and receipt are recoverable at revision
`567071f956cc86e03832021995fdb50ea4cfca03`.

Mallein's §4 actual selected-cycle construction, joint stopped mark law and
finite-horizon first-moment event cost and mean-speed comparison now have production owners under Core's
`NSelection.Restart`. The comparison allows arbitrary dominated initial clouds;
the environment and cost results need only almost-sure finite family weight,
rather than normalized mean weight. The recovered `SelectedCycles` and `SelectedCycleLaw` files retain the source
routes. `SelectedCycleFirstMoment` specializes Core rather than repeating its
proof; these first-moment estimates strengthen the intermediate source argument
and are not quoted as additional assertions of the article.
The `Mallein2018Stable/Speed` group independently checks the complete raw-clock
first-moment Core speed theorem. The source square-moment route in `SelectedLimit`
is preserved. The vanishing first-moment failure cost is proved; the derived unit original-clock reference law identifies the closed-corridor physical-time constant. The literal root-infimum assertion is refuted separately, rather than assumed equivalent.

`Results/NBranchingRandomWalk` contains the independent research interface and
its model adapters. Known literature results belong to the bibliography tree
above. Mathematical source authorship, formalization contributions and actual
human review are recorded separately in the existing provenance documents.
