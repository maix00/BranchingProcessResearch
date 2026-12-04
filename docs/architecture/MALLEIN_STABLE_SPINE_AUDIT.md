# Mallein stable-spine article: source map and proof obligations

## Source and conventions

The reference for this implementation is Bastien Mallein, *N-branching random
walk with α-stable spine*, **arXiv:1503.03762v2**, 20 pages.
Pinned PDF SHA256:
`d0f7242047e72f440db418d63e5b8fd69e68c27a5ef008900f8e3c4afc1b35a8`.
The paper was published in *Teoriya Veroyatnostei i ee Primeneniya* 62(2)
(2017), 365–392, DOI 10.4213/tvp5117; the English translation is in
*Theory of Probability and Its Applications* 62(2) (2018), 295–318,
DOI 10.1137/S0040585X97T988611. The official Mathnet journal text was checked for (1.6), Theorem 2.1 and
Lemma 2.2 (pp.367,372–374): the marked result is **Lemma 2.2**, its (2.5)
uses the strict tail P(ξ>n), and its positivity condition uses P(Y>0).
The byte-pinned reference remains v2, whose corresponding tail is P(ξ≥n).
The complete journal PDF has not been byte-pinned or visually collated;
the separate SIAM translation has not been collated. Numbers below remain
**v2 numbers**. Primary publication record/text:
https://www.mathnet.ru/eng/tvp5117 .
The independent interoperability audit at revision `5b0946ea5` is additional
source evidence, not a theorem dependency or an imported proof.

Mallein retains the **rightmost** particles and weights offspring by `exp(ℓ)`.
For comparison with the library's left-selection specialization, reflect
positions: `x=−ℓ`, weight `exp(−x)`. Thus source negative speeds correspond
to positive library speeds. Scale constants must be transported as well.

### Normalization and the proved coefficient

V2 and the official journal text of (1.6) print
`L*(x)=x^(α−2) E[Y² 1{|Y|≤x}]` with limiting Y; (1.7) builds bₙ
from that function. The library's truncated-moment clock instead uses the
original increment law. The two must not be identified without a scaling
proof. In particular, the previous Gaussian variance-4/variance-1 example
in this audit was **not** a counterexample satisfying all source premises:
the asserted convergence at the printed norming fails for that pair. That
example has been withdrawn; no false-theorem claim follows from it.

The actual proved rate uses scalar attraction Sₙ/Bₙ ⇒ μ, derives
κ_X(Bₙ)/n→d>0, and gives d C 2^α ∫(g−f)^(-α), where C is the
unit-halfwidth escape rate for that same μ. The native reindexing theorem
produces a unit-clock norming and rescales μ by d^(1/α); its escape rate
is d C. Thus the canonical positive constant is −2^α d C. These scaling
facts are proved, rather than assuming d=1. An exact identification with
the literal printed limiting-Y norming convention remains a separate
source-interpretation obligation; the continuous raw-clock result does
not assert it. No silent change of original law or limiting constant is
made. The complete actual-speed raw-clock analogue is now proved in
SelectedLimit; exact reproduction of the printed normalization remains open.

## Numbered inventory

“Reusable dependencies” is not a claim of an exact source-level theorem or
of an independent literature regression. Complete article coverage remains
open. Each exact source statement needs its own reviewed regression as its
mathematical bridge is completed.

| V2 result | Role | Current evidence / remaining obligation |
| --- | --- | --- |
| Proposition 2.1 | Biased tree and spine | General `BranchingProcess/Spine/LocalBias` and homogeneous specializations exist. Exact source notation/assumption regression pending. |
| Lemma 2.2 | Many-to-one | General observed-generation/path formulas exist; reflect positions and identify source tilt in the article regression. |
| Theorems 2.3–2.4 | Stable small deviations and functional limit | Actual scalar attraction constructs the full discrete path limit at its original norming for all 0<α≤2, including general index-one drift and Gaussian domains of infinite increment variance, with no sine or untruncated-moment premise. Finite truncation-bias bounds, Gaussian path tightness and strictness are derived; FunctionalAttraction checks the actual source assumptions. The raw Gaussian clock and horizontal marked rate include infinite-variance attraction domains. The printed normalization/escape-constant comparison remains open. |
| Corollary 2.5 | Upper bound uniform over initial positions | The full all-initial-position supremum rate is now proved with the raw increment clock. UniformStart independently retains the finite-cover/enlargement proof; starts outside the initial section have zero probability. Literal printed norming identification remains separate. |
| Lemma 2.6 | Small deviations with correlated rare marks | Raw scalar attraction supplies the path limit, stable escape constant and strict local window masses for every 0<α≤2, without sine centering. Full horizontal raw-clock rates cover 0<α≤2. The actual floor-clock ratio and source-clock smallness are derived, and the joint marks/global cutoff are preserved. Horizontal general initial/terminal windows have matching rates and positivity at the true terminal generation; independent Research assembly is checked. The all-n terminal completion is now proved with its original joint final-observation law and zero logarithmic cost. The actual moving-marked finite product is now identified, including the initial grid point and final mark. Continuous-boundary cell/core selection, exact floor partition, energy assembly and the enlarged unmarked upper comparison are now proved with the identified raw-clock coefficient; MovingRate independently reassembles them. The literal printed C* norming comparison remains separately audited. |
| Theorem 3.1, Remark 3.2 | Near-critical branching survival bounds and regular-variation scaling | Stable branching-barrier assembly open; finite-variance specializations are not the full result. |
| Lemma 3.3 | Upper branching-barrier estimate | The actual first-crossing prefix reduction and finite many-to-one sum are now proved without stable or moment assumptions, with independent BarrierSteps reassembly. Prefix horizons, the shrinking terminal corridor, Riemann/max optimization and the asymptotic rate remain open. |
| Lemma 3.4 | Lower branching-barrier estimate | Actual relative-mark count/state-tree law, full-spine measurability, original normal-subtree conditional law, exact sibling cutoff and source (1.9) to non-strict (3.7) tail transfer are proved. The actual marked-count finite MRCA-integral second-moment bound and Cauchy–Schwarz ratio are now independently reassembled, with the density budget derived from endpoints. The actual descendant count is dominated by its suffix tube count and has the integrated original-law normal-subtree bound. Summing those normal-root bounds with exact sibling budgets and uniform tube rates, and the marked floor entrance with terminal window, remain open. No finite cross moment or original variance is imposed. |
| Remark 3.5 | Conditional ODE formulation | Not claimed as an unconditional theorem; source itself conditions this observation on an ODE solution. |
| Lemma 4.1, Corollary 4.2 | Offspring/population/capacity coupling | General selection and actual process-law couplings exist; exact comparison of different reproduction laws needs a source regression. |
| Lemmas 4.3–4.4, Remark 4.5 | Diameter, all-rank common speed, variational expectations | Existing first-moment left-endpoint speed is not automatically the full source diameter/all-rank/inf-sup assertion. Audit each output and source (1.10). |
| Lemma 4.6 | Deterministic path good-time argument | Exact deterministic inequality and regression pending. |
| Lemmas 4.7–4.8 | Selection estimates used for speed bounds | Depend on the stable branching barrier; not proved by the finite-variance endpoint theorem. |
| Theorem 1.1 | Full stable-spine selected speed asymptotic | **Raw-clock analogue proved** in SelectedLimit under original (1.10), with a common derived K and actual fixed-N a.s./L1 velocities. Exact printed limiting-Y L* calibration remains open; complete article coverage and first-moment weakening are not claimed. |

## Completed local step: rare observations, retained transitions and returns

Owners and exact public entries:

- `Probability/Sequence/Maximal/RareEvents.lean`:
  `measureReal_exists_mem_finset_le_of_hasLaw` and
  `measureReal_sub_sum_le_inter_all_of_hasLaw` use finite prescribed marginals
  and the native finite-union inequality. Independence and identical laws
  are unnecessary here. The retained-event bound needs a finite ambient
  measure; the event itself need not be assumed measurable.
- `Probability/Kernel/Step/Noise/Retention.lean`:
  `pow_apply_restrictNoise_ge_sub_error` proves
  `K^m(x,A).toReal−mν(acceptedᶜ)≤K_restricted^m(x,A).toReal`.
  `eventually_pow_restrictNoise_ge_sub` makes the error smaller than any
  positive ε, uniformly in `m≤lengthₙ`, x and measurable A, from
  `lengthₙν(acceptedₙᶜ)→0`.
- `Probability/Kernel/Survival/Return/NoiseRestriction.lean`:
  `eventually_pow_le_survival_restrictNoise_of_error_tendsto` combines that
  local bound with the **existing** return-kernel iteration. If positive
  block lengths have unmarked return mass at least p uniformly on the
  measurable return set, the marked full-horizon survival mass is at least
  `(p/2)^(⌊H/lengthₙ⌋+1)` for every H and every return state, eventually.
  No finite-variance scale or tail exponent is input. The IID noise may
  determine both the update and its rejection; no mark/update independence
  is required. The noise law is not renormalized after rejection.
- `MeasureTheory/Measure/Tails/Quadratic.lean`:
  `HasVanishingQuadraticTail.tendsto_nat_mul_tail` owns the purely
  measure-theoretic quadratic count×tail specialization. Existing maximal,
  kernel-transition and return-block quadratic theorems now derive from
  these general cores. No parallel production proof is retained.

The state space of the step/prefix-law interfaces now requires only a
measurable space: their six former measurable-singleton premises were unused
or avoidable by the native measurable-target Dirac identity. The endpoint and
survival law identifications keep their actual measurable-target conditions.
This is a genuine interface weakening, not an assumption that every target
set is measurable.

The independent entry
`LiteratureProofTest/Mallein2018Stable/MarkedBlocks.lean` preserves both old
quadratic direct proofs from root `158f67cade0a5f92723c7d5ad772e964f5f5b811`
and proves the source block implication
`κₙν{ξ≥n}→0 ⇒ ⌊Aκₙ⌋ν{ξ>n}→0` for fixed A≥0.
The recovered proofs originally cite the companion arXiv:1510.00602v2,
§2.2; they implement the same local exclusion/return mechanism, not the
complete stable rate of 1503.03762v2 Lemma 2.6.

## Functional block transfer to actual marked returns

`SmallDeviation/Marked/PathLawLower.lean` now connects the existing
`HorizontalTube/EndpointWindow/PathLawTransfer.lean` Portmanteau result to
the new rare-noise interfaces. No new binning, path law, killing mechanism
or Markov framework is introduced.

For joint IID observations of law ν on displacement×mark, assume the
normalized **actual block path**, including its terminal step, converges in
law to Z. Suppose its seven open limiting corridor/window events each have
mass strictly greater than p>0. If block lengths are eventually positive,
spatial scales eventually positive and `bₙν{mark>thresholdₙ}→0`, then:

- `eventually_returnBlockProbability_ge_of_pathLawLimit` gives marked return
  mass at least p/2 from every `x∈[−3εaₙ,3εaₙ]`, with the actual terminal
  position in this same interval. Corridor walls are `lower*aₙ,upper*aₙ`;
  the limiting open corridor is narrowed by `4ε` at each side.
- `eventually_corridorProbability_ge_pow_of_pathLawLimit` gives the marked
  survival bound `(p/2)^(⌊H/bₙ⌋+1)` for every H and every such x, with one
  common eventual index. Thresholdₙ remains the same across all blocks.

The native noise pushforward identifies the unmarked joint-observation
kernel with the scalar displaced walk. Portmanteau and the existing
seven-window geometry supply its uniform return rows; the already-proved
retention and return-product results supply the two marked conclusions.
The unmarked-row adapter is private, used only by these two statements.

These reusable probability statements belong outside `Lemmas/`. There are
four direct files in `SmallDeviation/Marked/`, all peer interfaces. The
existing finite-variance theorem is not replaced by a weaker coarse bound:
it additionally handles drift, different entry/terminal centers, all block
lengths in a fixed multiple interval, and the sharp long-horizon exponent.
Its proof and these results already share the native return/noise machinery;
forcing it through the new fixed-core functional interface would lose that
information or require a new derivation of its input, not remove a duplicate.

The generic `PathLawLower` entry deliberately retains its functional-limit
and limiting-mass inputs. The new original-law specialization below derives
those inputs, rather than assuming the target analytic conclusions. The
required regression of the generic operation remains
`RandomWalk/Blocks/MarkedPathLimit.lean`.

## Scalar attraction to stable marked blocks

`FunctionalLimit/NormalizedStep/BlockLimit.lean` owns the general variable-block
operation: if the normalized full path laws converge to P, `bₙ→∞` and
`B_(bₙ)/aₙ→r` with eventual positive normalizers, then the actual normalized
block paths converge to `(scalePath r)_*P`. Stable laws, moments and a separate
tightness premise are not part of this operation. Its single proof is the
previous native product-with-Dirac/continuous-mapping argument.
`Stable/PathLimit/Block.lean` now only derives its stable base-limit input and
calls this operation; there are no parallel Slutsky proofs in production.
The old direct implementation from root `56ef749e` is preserved independently
in `LiteratureProofTest/Mallein2018Stable/BlockPathLimit.lean`.

`FunctionalLimit/Stable/PathLaw/FromIncrementLaw.lean` owns two further entries:

- `isTightMeasureSet_range_normalizedStepPathLaw_of_stableDomain` derives
  regular varying tails and, above index one, integrability and zero mean
  from scalar attraction. The applicable existing tightness regime then
  applies. The source-specific private Mogul'skii raw-input proof in
  `FromIncrementLaw/Stable/Domain.lean` now calls this same core instead of
  repeating its three-regime dispatch.
- `exists_stableClockProcessLaw_of_stableDomain` constructs P and the full
  functional limit at the **original** normalization B and stable law μ.
  Inputs are uncentered scalar attraction to a general stable μ, α<2, and
  `α≠1 ∨ IsMogulskiiIndexOneCentered ν B`. Strict stability is derived by
  the shared zero-centering theorem below. No path law, full-time process,
  tightness, canonical time constant or extra source moment is supplied.
  Reindexing yields B' and the limit `(q·)_*μ`; the proof scales its path
  law by q⁻¹, explicitly proves that the increment law returns to μ, and
  uses `B'ₙ/Bₙ→q⁻¹`. It never assumes that q=1.

`SmallDeviation/Marked/StableBlocks.lean` closes the corresponding analytic
inputs of the horizontal marked-block argument. From the actual joint IID
observation law and the scalar attraction of its displacement marginal,
with two-sided stable mass, it constructs the original μ path law P and
its native negative escape constant C. For every δ>0 there is r₀>0 such
that every fixed r>r₀ and every block family with `B_(bₙ)/aₙ→r` satisfy

`(exp((C/R^α−δ)r^α)/2)^(⌊H/bₙ⌋+1) ≤ Pν(marked corridor through H)`

eventually, uniformly over H and every initial point of the central return
core. Here `R=(upper−lower−8ε)/2`, `bₙ→∞`, scales are eventually positive,
and `bₙν{mark>thresholdₙ}→0`. The functional limit, the stable process and
the seven strict open-window masses are **derived**, not extra inputs.
There is no independence assumption within the displacement/mark pair.
The fixed amplitude r precedes n→∞; it is not an unproved growing diagonal.
This does not yet identify the sharp all-horizon logarithmic rate.

The source-clock entry `exists_corridorClockBlockLowerBound_of_stableDomain`
also derives `d=lim κν(Bₙ)/n>0`, slow variation, and
`B_(⌊Aκν(aₙ)⌋)/aₙ→(dA)^(1/α)` from the same raw scalar attraction. Its
return product therefore has base `exp((C/R^α−δ)dA)/2`. Neither a canonical
clock, a normalization ratio, nor a local error estimate is supplied.
The caller only supplies a diverging spatial scale and the original cutoff
tail `κν(aₙ)ν{mark>thresholdₙ}→0`. The floor-length error is bounded by A
times this tail, with no displacement/mark independence.

`FunctionalBlocks.lean` now uses this source-clock entry. It checks source
(2.5)'s non-strict tail and keeps the global n-cutoff on every shorter block.
The actual increment-based κ is used; this does not certify the printed
limiting-law-based norming (1.6)–(1.7), whose discrepancy remains above.
`FunctionalAttraction.lean` checks v2 Theorem 2.4's α<2, α≠1 subrange
without supplied strictness, tightness or process data; these are
source-assumption regressions, not separate independent proofs of Prokhorov's theorem.
The recovered older direct arguments remain separately manifested.

The index-one sine condition is not asserted to follow from Mallein's
uncentered attraction convention. The unrestricted α=1 drift and discrete
Gaussian-domain endpoint remain open source-coverage obligations. Continuous
Lévy functional-limit results at α=2 are not silently substituted for the
discrete IID path limit. All these probability operations are reusable
interfaces outside `Lemmas/`; only the single-file row adapter is private.

## Remaining local-to-stable bridges and source issues

1. In Lemma 2.6, (2.5) uses the **global** n-cutoff and blocks have length
   `rₙ=⌊Aκₙ⌋`. V2 writes `E_(rₙ)` inside its block display, but then subtracts
   `rₙ P(ξ₁≥n)`. The local retained-step API keeps `acceptedₙ` fixed for every
   shorter time m, matching that loss estimate; it never changes the cutoff
   to m. This source notational discrepancy is recorded, not hidden.
2. Theorem 2.3 explicitly assumes `aₙ→∞`. Lemma 2.6 repeats only
   `aₙ/bₙ→0`. Its proof uses a diverging-width functional limit. Before a
   full sharp-rate declaration, retain the diverging-width condition and
   identify whether it is inherited notation or a missing source premise.
   The scale-free local result needs neither scale condition. For a concrete
   check of the missing premise, take symmetric ±1 increments, zero marks,
   `aₙ=1/4`, a standard Gaussian stable limit and `bₙ∼√n`. Then
   `aₙ/bₙ→0` and (2.5) hold, but the normalized walk from zero leaves
   `[-1,1]` at the first step. The survival probability is zero, not a
   probability with the asserted finite logarithmic rate. This mathematical
   counterexample is recorded here, not claimed as a new Lean regression.
3. The stable discrete entry uses a terminal-left path (endpoint at n−1);
   the v2 event includes all `j≤n`. A genuine last-step/endpoint bridge is
   required. Subtracting o(1) from an exponentially small probability is
   not a valid lower-bound argument.
4. Current raw-source functional-limit entries retain Mogul'skii's index-one
   sine-centering condition. V2 states uncentered attraction to a stable Y.
   Analyze whether a deterministic Cauchy drift is part of Y and transport
   it correctly; do not append sine centering to the paper without proof.
   For a shifted Cauchy law with characteristic function
   `exp(−|t|+i b t)` and Bₙ=n, uncentered sums Sₙ/n already have that
   same strictly 1-stable law, whereas
   `n∫sin(x/n)ν(dx)=n exp(−1/n)sin(b/n)→b`. Thus zero sine centering is
   genuinely extra when b≠0; raw attraction cannot supply it. This is a
   mathematical diagnosis, not a claimed new Lean counterexample.
   A prospective proof route (not yet implemented) is to combine tightness
   of normalized scalar sums with a rare-large-increment union bound and
   Chebyshev for centered truncated sums. Their positive-probability
   intersection would force bounded normalized truncated means. That bound,
   instead of convergence to zero, is sufficient in principle for the
   existing short-block estimates and would also address normal-domain
   increments without finite variance. It must be derived, not added to the
   final source theorem as a new hypothesis.
5. The fixed-amplitude horizontal block bound is now obtained from raw
   attraction in the stated index range. Its deterministic clock ratio for
   the actual increment-based κ is now proved as well. Next identify the
   normalized logarithmic cost as the amplitude grows, handle general entry/terminal windows and
   moving boundaries by finite partitions, then apply the result to branching
   barriers. Retain the raw/canonical time factor; the norming issue above
   makes setting it equal to one unjustified.
6. C in `StableBlocks` uses the native **negative half-width-one range**
   convention. Its relation to source (1.8)'s **positive width-one centered**
   constant needs the matching radius/sign/strict-versus-closed comparison.
   Do not identify C with −C* without that calculation.

## Strict stability is derived, not an extra source assumption

`Probability/Distributions/Stable/Attraction/Strictness.lean` proves
`IsInDomainOfAttractionAlong.isStrictlyAlphaStable_of_zeroCenter` for every
stable index, including 1 and 2. Its hypotheses are the original uncentered
attraction `Sₙ/Bₙ⇒μ` and `IsAlphaStable α μ`. No moment, functional
convergence, tightness or sine-centering condition is input.

For each a,b>0, split the IID sum into consecutive independent blocks of
lengths `⌊n a^α⌋` and `⌊n b^α⌋`. The existing norming-ratio theorem and
finite independent-block convergence give the limiting law of `aX+bY` for
independent X,Y of law μ. The combined length gives the limiting law of
`(a^α+b^α)^(1/α)X`. Native uniqueness of distributional limits and the
native `finTwoArrow` measure-preserving equivalence identify these laws:
`(μ⊗μ).map(weightedSum a b)=μ.map(alphaStableScale α a b ·)`.
Thus no translation remains. The public law theorem lives with attraction,
using the existing random-walk finite-block realization only as a private
proof dependency; it exports no new process or second block framework.

The actual-law functional limit, marked stable blocks and their source
regressions now accept a **general stable** limit and invoke this one core.
The non-Gaussian Mogul'skii raw-scale data/path/realization entries and the
normal-domain source data and continuous-boundary entries are weakened in
place as well. The normal-domain source derives strictness before choosing
its centered Gaussian representation. Strong-law definitions of stable
clock processes remain unchanged: without a zero-centered attraction
hypothesis there is no reason to weaken those definitions mechanically.

The required `StableAttractionFunctionalLimit` regression explicitly checks
that the index-one strictness bridge needs no sine condition. Strict
1-stability still permits a shifted Cauchy law with nonzero deterministic
drift; it does **not** resolve the separate sine-centering gap in the
functional tightness argument. The remaining source issues above are not
claimed complete by this bridge.

## Restart scope

V2's speed lower-bound proof already uses bounded stopping cycles and resets
an entire N-population to its leftmost position. This is distinct from the
selected-path growth trials used in Wang's finite-variance argument. It is
not an unproved novel construction to be attributed to this formalization.
The general rare-noise return result supplies one stable-compatible local
ingredient, **not** the stable selected-population restart theorem.
The original finite-variance endpoint/speed entries remain proved; their
logarithmic-square correction cannot simply be relabeled as the stable
`L*(log N)/(log N)^α` correction. Source (1.9), the reflected one-child
moment, stable norming and cycle-error expectations must all be checked in
an actual stable extension before claiming any weakened moment theorem.

## Verification boundary

`BranchingProcessTest/Probability/Kernel/RareNoise.lean` checks the general
marginal, measurable-state, correlated-noise and zero-horizon interfaces and
records exact axiom reports. The independent manifested literature entry
records the old route and the global-cutoff block calculation. Required and
literature checks run serially, with actual results retained in
`.lake/mallein-rare-noise-required` and `.lake/mallein-rare-noise-literature`.
No thesis source, PDF, dependency pin or split-repository path is changed.

### Initial rare-noise checkpoint: executed checks

On the pinned Lean/Mathlib workspace, required scope exited 0 in 400.02 s:
12,465 production build jobs (162.31 s), 195 required regression entries
including exact axiom reports (201.59 s), 83 tooling tests, static pages and
components, visualizer manifest, import boundaries, and style on 2,007
production modules. The separate literature scope exited 0 in 109.39 s:
18 independent entries, including the three reports in `MarkedBlocks`.
These are measured warm-workspace wall times, not CI or cache-hit claims.
The reports identify the precommit baseline `158f67ca` with dirty sources.
After required checks, only two production module docstrings/spacing and this
audit were updated; the final literature run and a final style check covered
that prose. No theorem statement or proof changed after the full required run.
Dependency revisions are unchanged. Remote CI has not been claimed as passed.

### Functional marked-block checkpoint: executed checks

The complete required scope exited 0 in 241.04 s: 12,467 build jobs
(6.88 s in the warm workspace), all 196 required regressions and their
reviewed axiom inventories (195.34 s), 83 tooling tests, static pages and
components, visualizers, import boundaries and style on 2,008 modules.
The separate literature scope exited 0 with all 19 entries, including the
new global-cutoff functional-block parameter regression. Production statements
and proofs were frozen throughout both runs. Reports are retained under
`.lake/mallein-pathlimit-required` and `.lake/mallein-pathlimit-literature`;
they identify root baseline `57102dd7` with dirty sources. No remote CI or
new cache-hit claim is made. No thesis/PDF, dependency pin or main change.

### Raw functional-attraction checkpoint: executed checks

Full required checks exited 0: 12,473 production build jobs (69.16 s),
197 required regressions and exact axiom inventories (207.37 s), 83 tooling
tests, static pages/components, visualizers, import boundaries, and style on
2,011 production modules. The separate literature scope exited 0 with all
21 entries. The additional entries distinguish recovered direct arguments
from partial source-assumption regressions; passing checks do not certify
uncovered parts of the article. Production statements/proofs stayed frozen
throughout these runs. Reports are in `.lake/mallein-raw-attraction-required`
and `.lake/mallein-raw-attraction-literature`, based on dirty root `56ef749e`.
These are warm-workspace local measurements, not remote CI/cache-hit claims.
Dependency pins, thesis/PDF, main and split-repository paths are unchanged.

### General-stable source checkpoint: executed checks

The new zero-centered-attraction strictness theorem and migrated raw-source
interfaces passed the full production build (12,475 jobs). The final full
required scope exited 0 in 240.57 s: all 197 required regressions with exact
reviewed axiom inventories (198.48 s), tooling, static pages/components,
visualizers, import boundaries and style on 2,012 production modules.
The separate literature scope exited 0 in 125.33 s with all 21 entries.
Reports are retained under `.lake/mallein-strictness-required` and
`.lake/mallein-strictness-literature`, based on dirty root `ecf5c693`.
Production statements and proofs were frozen throughout both runs; only
documentation was updated afterward. These are local warm-workspace checks,
not a remote-CI claim. Dependency pins, frozen thesis/PDF files, main and
split-repository paths remain unchanged. The theorem closes the strictness
input gap; the separate remaining article obligations above remain open.

## Raw clock and inverse-norming ownership

`Distributions/Stable/Attraction/Norming/Asymptotics/Inverse.lean` now owns
one inverse proof with an arbitrary positive raw clock d. Its sequential
form covers any integer blocks `mₙ/κν(aₙ)→A>0`; its floor form specializes
to `mₙ=⌊Aκν(aₙ)⌋`. Both give `(dA)^(1/α)`. The prior unit-clock entries
are derived specializations of this proof, retaining their existing
canonical-model role; no second inverse argument remains in production.
The assumptions are divergence, slow variation, `0<α≤2` and the two clock
limits. No attraction, finite variance, moment, global prefix positivity
or stable reference process is needed for this deterministic theorem.
A required regression at α=2 and d=4 checks the non-unit factor `(4A)^(1/2)`.

This checkpoint closes the raw clock assumption in the marked return
product. It does not yet convert that product to the sharp long-horizon
logarithmic rate or solve the separate index-one/Gaussian path-limit gaps.

### Raw-clock checkpoint: executed checks

Full required scope exited 0 in 265.78 s: 12,475 production build jobs,
all 197 required regression entries and exact axiom inventories (223.62 s),
tooling, static pages/components, visualizers, import boundaries and style
on 2,012 production modules. The separate literature scope exited 0 in
99.56 s with all 21 entries. Focused compilation also checked the non-unit
Gaussian-index inverse and the source-global-cutoff clock regression.
Reports are retained under `.lake/mallein-clock-required` and
`.lake/mallein-clock-literature`, based on dirty root `f9ca5c2f`.
Production statements and proofs stayed frozen throughout final validation;
only documentation was updated afterward. No remote-CI, extra cache or
full-article completion claim is made. Frozen thesis/PDF files, dependency
pins, main and split-repository paths remain unchanged.

## Split-repository horizontal lower-rate checkpoint

Work resumed on Core main `dc8224f36d4ed966818c53e05560c6422b1f6dff` and
Research main `7e4377805bb7ad1803ec78c26dd5dee23898e6c4`, in isolated
`codex/mallein-stable-rate` branches. Core main already includes the verified
raw-clock checkpoint `497cf64de`. No old preflight or website-relay branch
is a destination of the new mathematical work. Core owns reusable mathematics;
Research owns this audit, the checklist and reference reassemblies.

Core `Marked/StableLower.lean` proves
`exists_corridorLowerRate_of_stableDomain`. From the same uncentered scalar
attraction, α<2, explicit index-one centering and two-sided CDF mass, it
constructs one d>0, the original stable path law P and its C<0. For every
lower<0<upper and D<dC/((upper−lower)/2)^α, every diverging scale aₙ,
positive integer horizon Hₙ, κν(aₙ)/Hₙ→0 and
κν(aₙ)ν{mark>thresholdₙ}→0 give eventually

`exp(D Hₙ/κν(aₙ)) ≤ Pν(marked horizontal corridor through Hₙ from 0)`.

This removes both the fixed per-block loss and the interior-width loss of
the earlier product estimate. It retains the true terminal generation,
correlation of displacement and mark, the original stable law and its
non-unit raw clock. The proof fixes a positive margin, then a fixed A,
before taking n→∞. Quotient-count asymptotics give the normalized cost
`d(C/R_margin^α−δ)−log(2)/A`. Margin continuity and large fixed A give each
strict target D. Path-law uniqueness and uniqueness of the clock/escape
limits identify d and C across all margin choices; changing constants
with the corridor is not silently assumed harmless.

Research `HorizontalLower.lean` reproduces this fixed-block/margin argument
without importing or calling Core `StableLower`. It uses the shared Core
local return blocks, functional limit and inverse scale. Its additional
`horizontalLower_of_sourceScale` derives κν(aₙ)/n→0 from the original
small-deviation scale by the existing canonical reindexing and Potter-bound
estimate; it also converts source (2.5)'s non-strict tail to the strict
cutoff loss and specializes Hₙ=n. It is an independent reassembly of these
steps, not an independent proof of the shared analytic prerequisites.

**Remaining:** this is the sharp horizontal zero-start survival **lower**
exponent, not a complete logarithmic limit or all of Lemma 2.6. General
starting intervals, prescribed terminal windows, moving boundaries and
matching upper bounds still require assembly. Unrestricted index-one drift,
the discrete Gaussian functional endpoint, the source norming discrepancy,
the C versus C* convention, stable branching barriers and selection speed
remain open. No new moment or atomlessness assumption is added, and the
printed limiting-law-based clock is not certified by the increment-based
statement. Frozen thesis/PDF and the four-repository ownership remain intact.

### Split horizontal-lower checkpoint: executed checks

Core `b27c44203ce6630250e58e3b06389ff5df57f0c1` is publicly available on
`codex/mallein-stable-rate`. Full Core checks exited 0 in 214.51 s:
12,477 production build jobs, all 197 required regressions with reviewed
axiom inventories (177.92 s), tooling, import boundaries and style on
2,013 production modules. Reports identify dirty main baseline `dc8224f3`
and are retained in the isolated Core worktree under
`.lake/mallein-sharp-required`.

Research pins that full public Core SHA in Lake and its generated manifest;
all inherited dependency revisions are unchanged. Its complete default
build passed (11,086 jobs), all 22 manifested literature entries passed
including both new horizontal-lower declarations, and the existing native
N-BRW Solution/ModelBridge check passed (10,467 build jobs; 2 and 15 reviewed
axiom reports). The four research-runner tooling tests passed after fixing
an existing overbroad workflow assertion: only optional dependency-cache
retrieval may ignore a download failure, whereas both proof-check commands
remain failure-reporting steps. No workflow was edited.

Research evidence is retained under `.lake/mallein-sharp-literature`,
`.lake/mallein-sharp-research-build.log` and
`.lake/mallein-sharp-native-interface.log`. Final proof sources were frozen
throughout these checks; subsequent edits only record this evidence. These
are local verification results, not a remote-CI or complete-article claim.
Neither main/preflight nor Web/Sim/frozen thesis/PDF was modified, and no
external registration or mathematical novelty claim is made.

## Matching horizontal upper bound and full logarithmic rate

Core `HorizontalTube/StableUpper.lean` now derives the raw-clock bound
`P(lower aₙ≤x+Sⱼ≤upper aₙ,0≤j≤Hₙ)≤exp(DHₙ/κν(aₙ))`, eventually
uniformly over every real initial x, for each
`dC/((upper−lower)/2)^α<D`. It needs no mark law or tail condition. The
stable law is intrinsic in the reference escape-rate data rather than
repeated as an extra hypothesis. Its functional limit is derived from
actual scalar attraction, and uniqueness identifies its law with the
reference. The actual clock limit and positive clock value are shared
normalization data, not assumed path convergence or tightness.

The proof directly reuses the existing Mogul'skii arbitrary-block upper
estimate: slight range widening gives a strict stable probability base by
closed-set Portmanteau, complete blocks yield its power, and quotient-count
asymptotics remove the fixed parameter. It does not duplicate the native
independent-block or path comparison arguments. This unfolds the
Mogul'skii upper argument cited in Mallein's Theorem 2.3/Corollary 2.5 and
Lemma 2.6; the benefit over the earlier canonical-clock wrapper is an
actual-law bound for arbitrary Hₙ with κν(aₙ)/Hₙ→0, without Hₙ/n→τ.
No boundary-zero assumption, extra increment moment or varying diagonal
is introduced.

Core `Marked/StableRate.lean` combines this upper bound with the existing
sharp marked lower bound. The coordinatewise projection of the joint IID
field has exactly the canonical IID displacement law, proved by
`iidSequenceLaw_map_coordinatewise`; no replacement noise model or
independence within a displacement/mark pair is used. The lower bound first
proves pₙ>0 eventually, so real logarithms never exploit log(0)=0. The
conclusion is

`κν(aₙ) log pₙ/Hₙ → dC/((upper−lower)/2)^α`

for lower<0<upper, aₙ→∞, Hₙ>0, κν(aₙ)/Hₙ→0 and
κν(aₙ)ν{mark>thresholdₙ}→0. P is the original stable path law and d is
the actual increment-based clock. This is a complete horizontal zero-start
survival rate in the covered index range, not just a liminf.

Research `HorizontalRate.lean` independently reassembles the retained
Research lower proof with the shared Core Mogul'skii upper result; it never
imports or calls Core `Marked.StableRate`. Its source-scale corollary
derives clock smallness from aₙ→∞ and aₙ/Bₙ→0 and retains source (2.5)'s
non-strict tail and the same global n cutoff at Hₙ=n. It does not separately
reprove the shared Mogul'skii upper machinery or scalar functional limit.

**Still open:** general starting intervals and terminal windows in Lemma
2.6, moving boundaries, unrestricted index-one drift, the discrete
Gaussian functional endpoint, the printed source norming and C*
identification, and the article's stable branching barriers/selection
speed. The current α<2 and index-one sine restriction remain explicit.
No full-article completion or stable restart extension is asserted.

### Primary-source checks for subsequent barrier work

The [author's publication page](https://www.math.univ-toulouse.fr/~bmallein/en/publications/brwalphaspine.html)
explicitly labels its PDF a submitted version. The SIAM DOI page offers
access options, and the MathNet full-text route redirected to the article
page during this check. This does not establish collation of the published
full text. The already pinned arXiv v2 remains the version authority.

In the submitted text, (1.9) controls a relative family weight under the
selected-child bias: `log(W/exp(ell_selected))`. Lemma 3.4 uses the relative
sibling mark `xi=log(sum_siblings exp(V(v)−V(u)))`, with tail (3.7).
The new Core theorem accepts arbitrary correlated displacement/mark laws
and arbitrary global cutoff sequences, so it can use this actual mark and
cutoff δaₙ. Do not substitute the whole-family log-weight mark from the
finite-variance equivalence argument without proving the transfer in the
stable regime. In particular, a stable spine need not have the second
moment used by that equivalence. Relative family weight is `1+siblingSum`;
this gives the strict-tail domination needed for (3.7). A real log-positive
sibling mark handles zero siblings at positive cutoffs without inventing
a new extended-mark process. The bias-law identification, tail rescaling
and actual branching moment estimates are still proof obligations.

### Horizontal logarithmic-rate checkpoint: executed checks

Core `9b96e6732d42f9c9b06727458e7a97fdb7151eef` passed full checks in
210.52 s: 12,481 production build jobs, all 197 required regressions
with reviewed axioms (174.68 s), tooling, import boundaries and style
on 2,015 production modules. Evidence is in the isolated Core worktree
under `.lake/mallein-horizontal-rate-required`; the report records dirty
base `b27c4420`. Production statements/proofs were frozen throughout.

Research pins that immutable public SHA; all inherited dependency pins
are unchanged. Its complete default build passed (11,090 jobs). The first
literature pass correctly failed on the new cross-file reassembly: stale
pre-split `LiteratureProofTest` artifacts in the dependency Core cache
shadowed Research's own namespace during fresh entry compilation. Only
unowned ignored cache directories in the two isolated worktrees were
removed; no source or dependency revision was changed. Core production
and required tests have no Research imports. The fresh entry then passed,
and a complete clean literature pass validated all 23 entries and their
axiom inventories. Evidence and the failed diagnostic are both retained
under `.lake/mallein-horizontal-rate-literature-clean` and
`.lake/mallein-horizontal-rate-literature`. This also prevents treating
replayed old monorepo literature artifacts as independent Research evidence.

The native existing N-BRW Solution/ModelBridge checks passed (10,467 jobs,
2 and 15 reviewed axiom reports), and all four research-runner tooling tests
passed. The dependency checkout's Git connectivity and clean pinned source
were verified. Sources stayed frozen during final checks; only audit and
manifest descriptions were subsequently updated. These are local results,
not a remote-CI or complete-article claim. No main/preflight/Pages or frozen
thesis/PDF source was modified, and no external registration was made.


## Distinct initial and terminal core checkpoint

The finite-window step of arXiv v2 Lemma 2.6, pp. 6–7, (2.8) now
allows different core centers s and t. For scale a_n, the initial core is
[(s−3ε)a_n,(s+3ε)a_n], the terminal core is
[(t−3ε)a_n,(t+3ε)a_n], and the physical corridor is [la_n,ua_n].
The Portmanteau input is the same seven open windows for the path started
at zero, with inset corridor (l−s+4ε,u−s−4ε) and endpoint windows
(t−s+(i−1)ε,t−s+(i+1)ε), −3≤i≤3. Choosing the original finite window
according to the initial offset gives an event inclusion, not a random
change of the joint law. The same uniform rare-noise bound handles marks,
without independence between displacement and mark. The old central-return
transfer is derived by s=t=0; its repeated kernel/retention proof was removed.

The stable endpoint-band adapter now has a translated endpoint center;
the previous centered adapter is its specialization. In
`Marked.StableBlocks.exists_transitionBlockLowerBound_of_stableDomain`,
actual scalar attraction supplies the stable path law and those masses.
For every fixed sufficiently large r, B_(b_n)/a_n→r and vanishing local
mark loss yield the uniform transition lower bound
exp((C/((u−l−8ε)/2)^α−δ)r^α)/2. No target path law, tightness or
window probability is supplied as an assumption. The same α<2 and
explicit index-one centering restriction remain; this checkpoint does
not remove them. Research's FunctionalBlocks checks the global cutoff n
using the source's non-strict tail; it is a parameter regression sharing
Core's analytic results, not an independently repeated functional-limit proof.

Remaining work is mathematical assembly: the first/last transitions must
be concatenated with interior returns at the actual horizon, including its
remainder, then made uniform over a compact initial interval. A single
fixed-block transition is not the full general-window logarithmic rate.
The unrestricted index-one drift and Gaussian functional endpoints remain
separate obligations, as do moving boundaries, branching barriers and speed.
No new proof route, moment condition or boundary-nullity assumption was used.


### Distinct-core checkpoint: executed verification

Core `bc4b7e47ce28f2abd1615fb22dfab4d1322eb69d` passed full checks
in 222.65 s: 12,481 production build jobs, all 197 required regressions
with reviewed axioms (175.76 s), tooling (19.57 s), import boundaries
(4.22 s) and Mathlib style (4.35 s). The two new transition entries have
explicit reviewed axiom inventories. Evidence is retained in the isolated
Core worktree under `.lake/mallein-transition-required`; the report records
base `9b96e673` with the frozen proof patch. The public branch SHA was
verified after push; its working tree is clean.

Research pins that exact public Core SHA. The remaining inherited dependency
records are unchanged, and the dependency checkout is clean with verified
Git connectivity. Its complete build passed (11,090 jobs); all 23 literature
entries, including both FunctionalBlocks declarations, passed fresh source
and axiom checks. The native N-BRW Solution/ModelBridge regression passed
(10,467 jobs, 2 and 15 reviewed declarations), and all four runner tooling
tests passed. Logs are retained under `.lake/mallein-transition-build.log`,
`.lake/mallein-transition-literature`, `.lake/mallein-transition-native.log`
and `.lake/mallein-transition-tooling.log`. Source proofs stayed frozen
during final checks; this verification record was added afterward. These
are local checks, not a claim of remote CI completion or a full-article
proof. Frozen thesis/PDF, main, old preflight and Pages were not modified.


## Horizontal general-window full-horizon checkpoint

Core `Marked.StableEndpointLower.exists_endpointLowerRate_of_stableDomain`
now proves, for l<a≤b<u, t∈(l,u), ρ>0 and every
D<dC/((u−l)/2)^α, an eventual lower bound exp(Dn/κ_n), uniformly over
initial physical positions in [aa_n,ba_n], for the original marked path to
stay in [la_n,ua_n] and finish in [(t−ρ)a_n,(t+ρ)a_n] at generation n.
The assumptions are a_n→∞, κ_n/n→0 and κ_nν(mark>threshold_n)→0,
with the existing scalar-attraction, two-sided stable mass, α<2 and
explicit index-one sine restrictions. The target window is permitted to
extend beyond the corridor as long as its center is interior.

The first and last blocks each have the fixed reference length floor(Aκ_n).
The remaining n−2floor(Aκ_n) generations are covered exactly by the native
balanced partition, whose two possible integer lengths are asymptotic to
the reference. Each of those two sequences therefore uses the already
proved local stable transition at the same limiting amplitude. The native
finite-return sequence inequality connects these blocks without deleting
or extending the actual endpoint. The quotient count and its two entrance/
terminal factors have the same normalized limit 1/A. This is the original
finite-block product route with the remainder distributed among middle
blocks, avoiding an additional assumed uniform theorem for all last-block
lengths in [b_n,2b_n]. It keeps the same global threshold and joint law.
A finite open cover of [a,b] promotes local initial-core bounds to one
common eventual threshold for the entire compact interval.

`Marked.StableRate.exists_endpointLogRate_of_stableDomain` matches this
lower bound with the existing upper bound, dropping the marks and terminal
constraint and evaluating the infimum at a. Its conclusion is

κ_n/n log inf_{x∈[a,b]} Pν(marked corridor and terminal window, start xa_n)
→ dC/((u−l)/2)^α.

The infimum is taken in ENNReal; finiteness and positivity are proved
before using its real logarithm. A reusable analytic exponential-squeeze
lemma has replaced the old survival theorem's duplicated log-conversion
argument. Three-block kernel concatenation has one general proof, reused
by the old equal-length return theorem and the variable-length sequence
version. No new Markov normalization is needed by the three-block
inequality itself; sub-Markov hypotheses are retained precisely where a
constrained return sequence is compared with the ambient kernel.

Research `EndpointWindows.lean` independently reassembles the lower/product/
compact-cover argument and its matching infimum rate from local Core
transitions, the shared unmarked upper bound, and generic kernel/analysis
tools. It does not import or call Core's full endpoint lower/rate entries.
This is independent assembly, not an independent proof of the shared scalar
functional-limit or stable-process escape-rate prerequisites.

The horizontal general-window case is closed in this covered index range;
continuous moving boundaries, the unrestricted α=1 functional theorem and
the Gaussian functional endpoint remain open. In particular no sine
centering has been added to the source's assumptions. The next α=1
obligation is an actual truncation-mean bound from scalar-law tightness,
not an assumption of that bound: at a sufficiently large fixed cutoff,
combine tightness of the normalized sum, a controlled discarded
increment probability and the existing centered-truncation second-moment
bound; then compare fixed cutoffs. Only a finite bound on normalized bias
is needed for short blocks, not convergence of the sine integral to zero.
This paragraph records the remaining proof plan, not a completed theorem.


The `EndpointWindows.endpointLogRate_of_sourceScale` corollary uses
`IsSmallDeviationScale` (a_n→∞ and a_n/B_n→0), source (2.5)'s non-strict
tail, and the global cutoff n. The smaller-scale clock limit is a conclusion
of existing Core normalization/slow-variation theorems, not an extra source
hypothesis. Its shared source-parameter adaptation now lives in Research's
`Mallein2018Stable/Lemmas/Clock.lean`; the two earlier horizontal source-scale
corollaries were migrated to that same support, removing their repeated
clock/tail proofs. No second production probability law was introduced.
The original printed (2.7) does not separately display a remainder-factor
argument for the terminal window; exact middle balancing supplies that
step within the same finite-block product strategy. This is not a claim
that terminal-window probability is monotone in block duration.


### Index-one bias: precise next finite-cutoff reduction (not yet Lean)

At the canonical α=1 norming B, existing Core limits give
nν(|X|>KB_n)→1/K and nM₂(KB_n)/B_n²→K. Fix K>8. Scalar weak
convergence gives an eventual bound P(|S_n|>RB_n)<1/8 for some finite R;
choose D with K/D²<1/8. The existing centered-truncation second-moment
inequality and the finite IID union bound then make the union of the three
bad events have probability below one. On their complement, the original
and truncated sums agree, |S_n|≤RB_n, and the centered truncated sum is
bounded by DB_n, hence n|m_(KB_n)|/B_n≤R+D.
For any fixed r>0, the deterministic bound

|m_(rB_n)−m_(KB_n)| ≤ max(r,K)B_n ν(|X|>min(r,K)B_n)

and the same tail limit give a finite bound for n|m_(rB_n)|/B_n.
This is enough to supply the existing short-block bias margins after making
the block fraction small. It does not require a zero sine limit, a first
absolute moment or a global second moment. The outstanding formal work is
the reverse-concentration event inclusion/mean bound and its actual scalar-
law tightness specialization, followed by migration of the tightness callers.
These are identified dependencies, not assumed hypotheses or completed
formal declarations. The source Prokhorov Theorem 2.4 itself has no extra
index-one centering condition.


### General-window checkpoint: executed verification

Core `82edcec979c007e329f23200b4caffbe62212d4c` passed full checks
in 269.62 s: 12,485 production build jobs (60.06 s), all 197 required
regressions and reviewed axiom inventories (180.89 s), tooling (19.76 s),
import boundaries (4.35 s), and Mathlib style (4.39 s). The five new
kernel/analysis/endpoint declarations have explicit expected axiom entries.
Evidence is in the isolated Core worktree under
`.lake/mallein-endpoint-required`; the report records the frozen patch on
base `bc4b7e47`. The public Core commit was pushed and the worktree is clean.

Research pins that exact public Core SHA, with all other inherited dependency
records unchanged. The complete build passed (11,096 jobs). All 24 literature
entries passed fresh source/axiom checks, including the three independently
assembled general-window statements and both migrated horizontal source-
scale entries. The native Solution/ModelBridge check passed (10,467 jobs,
2 and 15 reviewed declarations), and all four runner tooling tests passed.
The shared Clock support also passed a final direct Lean check after its
source-citation comment was completed. Mathematical statements and proofs
were frozen for final checks. Logs are retained under
`.lake/mallein-endpoint-build.log`, `.lake/mallein-endpoint-literature`,
`.lake/mallein-endpoint-native.log`, `.lake/mallein-endpoint-tooling.log`,
and `.lake/mallein-endpoint-clock-final.log`. These are local checks,
not a remote CI or full-article completion claim. Frozen thesis/PDF,
main, old preflight and Pages were not modified; no external registration
was made. The unrestricted index-one step remains explicitly open above.


## Scalar-attraction truncation bias and unrestricted index one

The remaining scalar-to-path index-one gap is now closed in Core for the
full 0<α<2 range. `Centering/Attraction.lean` proves
`exists_eventually_truncationBias_bound_of_stable_attraction`: under a
canonical stable norming, the regularly varying two-sided tail and the
original uncentered scalar convergence, every fixed r>0 has a finite
constant C_r with n|m_(rB_n)|/B_n≤C_r eventually. The limiting scalar law
only needs to be a probability measure in this auxiliary theorem; no sine
limit, first absolute moment or global variance is assumed.

The proof is uniform in the stable index. Choose a fixed K>0 with
((2−α)/α)K^(−α)<1/8. Native norming limits bound the discarded-increment
cost by 1/4 and nM₂(KB_n)/B_n² by M=K^(2−α)+1 eventually. Set
D=4(M+1), so M/D²≤1/4. Scalar convergence and open-set Portmanteau put
at least 3/4 of the original sums in [−RB_n,RB_n], for a finite R>0.
If the truncated bias exceeded (R+D)B_n, that event would be contained in
the union of a discarded increment and a centered-truncation fluctuation.
The existing IID union bound and second-moment maximal inequality bound
this union by 1/4+1/4=1/2, a contradiction. The deterministic cutoff
comparison then gives the bound for every r:

|m_(rB_n)−m_(KB_n)| ≤ max(r,K)B_n ν(|X|>min(r,K)B_n).

The normalized tail factor has a finite limit. The finite-sample estimate
is owned by `Path/Truncation/Concentration.lean`; the general finite-measure
cutoff comparison is in `Path/Truncation/Moment.lean`. Helpers used by only
this argument are private in the attraction module. No new process or law
was defined.

`Tightness.Result.isTightMeasureSet_range_normalizedStepPathLaw_of_boundedTruncationBias`
feeds these finite bounds to the existing compact-range and oscillation-
partition criteria. A block of length at most δn pays at most δC_r bias,
so sufficiently short blocks meet the existing thresholds. The old
below-one, sine-centered one, and integrable centered above-one tightness
entries now derive from that same criterion; their separate quantitative
bias estimates remain useful under their original alternative hypotheses.
The actual scalar-domain entry has no case split or additional centering
input: it derives both the tail and the bias from the original scalar law.
The canonical reindexing and final inverse spatial scaling are unchanged,
so the final path law still has the original limit μ and raw normalization.

Accordingly, the existing public functional-limit, marked block/lower/rate,
and raw discrete continuous-boundary/path-class entries have had the extra
index-one argument removed, and their calls were migrated in place.
There is no compatibility alias or parallel path-law implementation.
The source assumption remains S_n/B_n⇒μ, without subtracting an additional
deterministic center; this allows nonzero index-one location/drift. The
previous shifted-Cauchy example still disproves the implication to zero
sine centering, but is no longer an obstruction: the proof never invokes
that implication. Original sine-based results for other source interfaces,
including the continuous-process version of Mogul'skii's own convention,
were not mechanically erased.

Research `FunctionalAttraction` now states the full non-Gaussian range and
explicitly exercises α=1 without zero sine or zero location. The former
`exists_stablePathLimit_of_index_ne_one` name was removed, not aliased.
Mallein's local/global-cutoff and horizontal-window assemblies have the
same weaker assumptions. This updates the shared prerequisite behind the
source Prokhorov Theorem 2.4, p.5; it does not replace Mallein's block,
branching or selection arguments with a different strategy. The entry is
still a source-assumption regression using Core, not an independent
transcription of Prokhorov's original paper.

Current remaining scope is α=2 without a global finite-variance premise,
moving marked corridors, the stable branching-barrier and selection-speed
assemblies, the exact printed v2 normalization/escape-constant comparison,
and any justified stable-spine extension of the restart argument. No
complete-article or novel-result claim is made. Earlier checkpoint sections
record the historical gaps at their revisions; this section supersedes
their index-one-open status.

Validation for this checkpoint pins public Core
`e37dca977cc561a61b7001ffa42f8288367a2c7f`. Core full verification
(`.lake/mallein-index-one-required`) exited 0: 12,489 build jobs,
197 required regressions and the tooling, axiom, import-boundary and style
checks passed. Research `lake build` exited 0 with 11,100 jobs;
`.lake/mallein-index-one-literature.log` records all 24 literature entries
passing. The native result interface build exited 0 (10,471 jobs), with
2 solution and 15 model-bridge declarations using only the reviewed axiom
allowlist. All four literature-runner tooling tests passed. The thesis,
PDFs, main and website repositories were not changed.


### Gaussian functional endpoint (2026-12-03)

Core `4bb441b669e05991139e55de1b08709625cb4a90` removes the `α<2`
premise from the existing scalar-domain functional-limit and canonical
source-tightness entries. This is the same interface, with callers migrated
in place; no Gaussian parallel public path-law construction is added.
For α=2, zero-center scalar attraction first supplies strict stability;
the limit μ is Gaussian with variance v>0. Standardizing the raw norming to
sqrt(v) B_n gives attraction to N(0,1). The existing Normal.Tightness theorem
applies even when the original increment variance is infinite. Continuous
path scaling by sqrt(v) restores the exact original path laws, at every n,
including any zero normalizers in the finite prefix. Thus native compactness
and the existing stable finite-dimensional identification give the original
μ and B_n functional limit. Neither an additional first moment nor a
finite second moment is input.

The marked arbitrary-block transition and return lower bounds inherit all
0<α≤2 coverage; their unused α<2 premises were removed. The full raw-clock
entries retain α<2 for now: their compatibility formula
(2−α)J(α)/c cannot be evaluated at two. In particular the present change does
not claim the full Gaussian marked-corridor rate. `FunctionalAttraction`
now checks the complete stable-index parameter range of source Theorem 2.4,
with separate index-one and index-two examples and the same public theorem
name. It remains a production-using source-assumption regression, not an
independent reconstruction of Prokhorov's original proof.

The next compatibility bridge is precise: standard Gaussian attraction
makes L*_ν slowly varying and κ_ν(sqrt(v)B_n)/n→1. Regular variation then gives
κ_ν(B_n)/n→1/v. Only eventual positive norming is needed; a measurable issue
is absent because these are deterministic sequences, and a finite prefix
may be changed before applying the existing norming theorem. This has been
checked in an ignored Core scratch proof (`.lake/GaussianClock.lean`) but is
not yet a public theorem or a completed full-horizon assembly. Once promoted
under the existing norming owner, the non-Gaussian explicit constant and this
Gaussian constant can supply one general raw-clock interface. Moving marked
boundaries, branching barriers, selection speed and the printed source
normalization comparison remain uncompleted.

Validation: Core `.lake/mallein-gaussian-required/report.json` records exit 0
for all full-check stages (215.47 seconds): 12,489 build jobs, 197 required
regressions, tooling, reviewed axioms, import boundaries and style. Research
pins public Core `4bb441b669e05991139e55de1b08709625cb4a90`, with all other
Lake dependency records unchanged. Its full build exited 0 (11,100 jobs),
all 24 literature regressions exited 0, and the native result build exited 0
(10,473 jobs), with 2 solution and 15 bridge axioms audited. Four runner
unit tests also passed. Log prefixes are `.lake/mallein-gaussian-*`. No
thesis, PDF, main, old preflight or website source was changed.


### Raw Gaussian clock and all-index horizontal rates (2026-12-03)

The existing norming-compatibility owner now proves the exact identification
κ_ν(B_n)/n→1/v from S_n/B_n⇒N(0,v), v>0. Increments need not have a finite
second moment. The proof standardizes the limiting Gaussian by sqrt(v),
patches only the finitely many nonpositive normalization values, uses the
existing normal-domain canonical-norming theorem, and compares the two
scales by regular variation. The finite prefix patch is discharged by
eventual equality rather than an extra all-n premise.

One common `exists_pos_tendsto_stableScaleTime_div_of_zeroCenter` now derives
a positive finite d for every stable index. The existing explicit cosine
constant below index two is retained as its proof dependency; it is not
mis-evaluated at α=2. Existing slow variation for strictly stable attraction
is reused, with strictness itself derived from zero-center scalar attraction.
The marked source-clock blocks, sharp lower bound, uniform upper bound,
compact-initial/terminal-window lower bound and their logarithmic rates
are weakened in place to all 0<α≤2. Their block products, remainder handling,
joint increment/mark law and original global cutoff are unchanged.
Research keeps its independent whole-horizon reassembly and now calls the
same general clock and slow-variation prerequisites, rather than adding a
Gaussian copy of the proof.

The existing reindexing theorem is generalized to a positive finite clock
input at any stable index and arbitrary centering. This is its actual
mathematical input; zero-center public callers derive it from the original
scalar domain. Thus nonzero-centering applications are not removed and no
parallel reindexing interface is introduced. Its generated normalization,
rescaled limit and original centering are preserved. The raw-source finite
corridor-union, general relative path-class, continuous-boundary and IID
realization entries now inherit Gaussian coverage from this same chain.
Their inner/outer probability, terminal-left convention and continuous
reciprocal-width energy are unchanged. They do not introduce finite increment
variance, atomlessness, or a diagonal block-limit assumption.

Source numbering matters: v2 Theorem 2.4 (p.5) is the functional limit;
Theorem 2.3 is the unmarked continuous-boundary rate, and Lemma 2.6 (pp.6–7)
is the correlated-mark analogue. The present horizontal marked result is not
the complete moving-boundary Lemma 2.6. That remaining lower bound must still
concatenate different corridor kernels along a finite partition, retaining
the global mark threshold; its upper bound can discard marks and reuse the
unmarked result. Furthermore the native terminal-left relative corridor
and ordinary closed discrete [f,g] conventions must be identified by the
appropriate inner/outer squeeze before claiming a verbatim Theorem 2.3
source statement. The printed limiting-Y versus raw-ν norming caveat and
width-one versus half-width-one escape constants remain explicitly open;
d is not silently set to one. The new Gaussian facts alone do not establish
branching barriers, selection speed or any stable restart extension.

For that last representation bridge, the terminal-left path omits the actual
nth increment, so equality with the source event must not be asserted. A
precise intended squeeze is available without a new moment assumption:
for fixed ε>0, the native event in (f+ε,g−ε), intersected with
|X_n|≤εa_n, implies the source closed-grid event through n. The prefix event
and the final increment are independent, and the latter has probability at
least 1/2 eventually since a_n→infinity. Thus its factor costs at most log(2),
which vanishes after multiplication by κ(a_n)/n. Conversely, uniform
continuity of f and g makes the closed-grid event a subset of the native
corridor enlarged by 2ε eventually, with ε clearance. First let n→infinity,
then ε→0 in the reciprocal-width energy. This plan still needs a Lean
identification of the prefix sigma-algebra and the deterministic grid/path
inclusions; it is not counted as a proved source statement. For marked
paths the nth joint observation must obey both constraints, retaining its
joint law rather than asserting within-pair independence.

A further ignored Core scratch check (`.lake/TerminalLeftPrefix.lean`) proves
that for n>0 the terminal-left normalized path depends only on increment
indices j<n−1: equal prefixes give equal CadlagPath values. It is not yet a
public theorem. This confirms the exact off-by-one sigma-algebra required
for the final-increment factorization; the next implementation should promote
that equality under the existing terminal-left path owner and use
`sequencePrefixFiltration_eq_comap_blockCoordinates` with
`iidSequenceLaw_measure_prefix_inter_block_eq_mul`, rather than creating a
second independence or path framework.

Validation for this checkpoint: public Core
`d03017674ee4e127740c72c927b4f6525f8a3dc0` passed the complete measured check
in 209.24 seconds (12,489 build jobs; 197 required tests; tooling, reviewed
axioms, import boundaries and style all exit 0). Both focused weak-assumption
regression files also compiled, including the exact Gaussian variance
constant and the all-index raw continuous-boundary signatures. Research pins
that public SHA and retains every other Lake dependency record. Its full
build passed 11,100 jobs; all 24 literature checks passed; native solution and
model-bridge checks passed 10,475 build jobs and their 2+15 named axiom
inventories; all four runner tooling tests passed. Logs use the
`.lake/mallein-gaussian-clock-*` prefix. Frozen thesis/PDF, main, old preflight
and website sources were not changed. This remains a partial whole-article
formalization, with the exact remaining source obligations above.


### Actual final joint observation, prefix information and zero log cost (2026-12-03)

The earlier ignored prefix/grid scratch work is now promoted under its real
mathematical owners. Sequence.Filtration recognizes an ordinarily measurable
prefix-invariant event as prefix-measurable, for arbitrary coordinate spaces,
including empty spaces. It reuses the existing measurable finite-block
extension. The terminal-left path owner proves equality for increments that
agree at indices j<n−1, and transfers measurable observed-path events to
that exact prefix. An arbitrary measurable observation map is not needed as
an extra premise when the actual event preimage is already measurable. The
new IID event factorization reuses the existing coordinate-prefix independence
and native Mathlib independent-event multiplication. It is valid for a whole
joint observation: no independence of its components is assumed.

The deterministic Grid result appends the final displacement to a path lying
between f+ε and g−ε. The terminal-left endpoint is S_(n−1)/a_n, and
S_n=S_(n−1)+X_n. If |X_n|≤εa_n, the resulting path satisfies the closed
positive-grid inequalities through n. Boundaries in this comparison can be
arbitrary functions; no continuity, moment, or probability premise is needed.
The spatial scale is positive, n>0, and the last-increment condition already
implies ε≥0. These are lower-event inclusions, not asserted event equalities.

Marked.TerminalStep combines these results. If P_n is the margin-protected
terminal-left event with marks ≤b_n at all indices j<n−1, then

  P(P_n) ν{|X|≤εa_n, ξ≤b_n}
    ≤ P(closed-grid corridor through n, ξ_j≤b_n for all j<n).

The factor is the original joint ν mass. Its proof explicitly verifies the
prefix mark event's sigma-algebra, uses its independence from index n−1,
and splits every mark index j<n into j<n−1 or j=n−1. This is the actual last
observation, rather than a fresh coordinate or an unproved random-time law.
For any finite joint ν and radii and thresholds tending to infinity, that
mass tends to ν(univ), by the existing finite-measure event-limit theorem.
No Markov assumption or increment/mark moment is imposed.

Research TerminalStep specializes b_n=n, everywhere, in the finite
comparison. It derives prefix-event measurability from boundary continuity
only on [0,1], using the existing terminal-left continuous-corridor result;
there is no additional source measurability hypothesis. Under the original
scalar stable attraction and divergent small-deviation scale, it proves

  κ_ν(a_n)/n · log ν{|X|≤εa_n, ξ≤n} → 0,  ε>0.

The acceptance mass tends to one; its logarithm therefore tends to zero.
The source clock conversion is extracted once in internal Lemmas.Clock and
reused by the existing non-strict-tail conversion and the new log-cost proof.
Tail (2.5), κ_ν(a_n)P(ξ≥n)→0, remains unchanged in all whole-prefix rate
statements. It is unnecessary for just one final observation, and is not
silently removed from the main lemma. No small unconditional error is
subtracted from an exponentially small corridor probability. There is no
new fixed rate constant or within-pair independence premise.

This completes the lower endpoint bookkeeping needed to use a terminal-left
estimate for the actual all-n event. The reverse comparison with an enlarged
native corridor still needs the uniform-continuity/grid inclusion before a
verbatim source Theorem 2.3 claim. Whole moving-marked Lemma 2.6 is also not
claimed: the finite partition must still compose the changing corridor
kernels with uniform initial/terminal windows. In particular the current
full endpoint-window theorem is indexed by its actual horizon n. Partition
cells have floor((j+1)n/m)−floor(jn/m) steps; the direct next step is to
weaken that existing theorem in place to a varying positive horizon H_n
with κ_ν(a_n)/H_n→0, preserving the cutoff n as a separate parameter.
Its already balanced remainder proof should be reused, not an inverse-index
selection or a second endpoint interface. Then the finite kernel product
and continuous reciprocal-width energy squeeze can follow the source proof.
The terminal tool remains useful for the native path-class representation;
it is not a replacement for Mallein's actual all-step block-product argument.

Validation: Core public commit `a6205fa6c3678c09f8e4c2face37b6fc44d83bce`
passed the full measured check in 220.24 seconds: 12,495 build tasks,
197 required regressions, tooling, all named axiom inventories, import
boundaries and style exited 0. The existing path regression was extended
with seven new axiom entries and the n=1 empty-prefix example. Research
pins that exact public SHA; all other Lake dependency records are unchanged.
Its full build exited 0 (11,110 jobs); all 25 literature entries passed,
including TerminalStep's two source declarations. Native solution/bridge
checks exited 0 (10,475 build jobs, 2+15 named axiom checks); all four runner
tooling tests passed. Log prefixes are `.lake/mallein-terminal-step-*`.
Both repositories' source worktrees are kept isolated from main, old
preflight, website, frozen thesis and PDF; no such source was modified.
No complete moving-marked rate or complete-article claim is made.


### Arbitrary actual horizons and the finite transition product (2026-12-03)

The existing uniform endpoint-window lower rate and its matching logarithmic
rate now accept a separate horizon H_n: eventual positivity and
κ_ν(a_n)/H_n→0 suffice. No H_n/n limit, regular variation of H, monotonicity,
or comparability to the source index is assumed. All probability events end
at the actual H_n, while the mark threshold remains threshold_n on every
step. The raw scalar-attraction clock κ_ν(B_n)/n→d is unchanged and must not
have n replaced by H_n. It identifies the same original stable law and d.

The two steering blocks have length b_n=floor(Aκ_ν(a_n)); the residual
horizon is H_n−2b_n. Since b_n/H_n→0, it is eventually positive and its
ratio to H_n tends to one. The existing balanced-partition theorem is
weakened in place to reference_length/total_length→0 and eventual positive
total length, rather than densities relative to the unrelated sequence
index. Its existing short/long-reference ratio lemmas are reused.
The old positive-horizon-density quotient-count lemma is replaced by
`tendsto_nat_div_atTop_of_zero_blockRatio`; its two native callers are
migrated and no old-name alias remains. The remaining count-cost estimate
uses the already general covering-quotient theorem, with the residual
horizon as denominator. The two extra steering-block costs vanish after
normalization. Thus no inverse-index selection or second endpoint proof
framework is introduced.

Research EndpointWindows reassembles the widened whole-horizon lower bound
and rate through the same scalar/window, kernel and deterministic-partition
tools. It still does not import or call Core StableEndpointLower or
StableRate. Its source-scale corollary specializes H_n=n, derives clock
smallness and retains the non-strict original (2.5), κ_ν(a_n)P(ξ≥n)→0.
Neither (1.9) nor (1.10) has been removed from the article's branching/speed
milestone or replaced by the separate finite-variance weak-moment theorem;
these random-walk prerequisites do not themselves use those branching
hypotheses.

Composition.Bounds proves the common measurable-entrance composition
inequality for three arbitrary state spaces, and the finite changing-core
product for native List.prod kernel composition. It needs neither Markov
normalization nor s-finiteness. Native kernel composition and integration
are reused. The older same-kernel power and variable-return-block lower
bounds now derive their integral step from this common inequality, removing
the repeated analytic proof. Research FunctionalBlocks independently
reassembles the source deterministic-partition product for powers of one
kernel and changing cores, sharing only that one-composition inequality;
it does not call Core's finite-list result.

This product theorem is a conditional Markov calculation whose local
uniform bounds are supplied by the window theorems. It is not a proof of
an actual moving-marked path probability and is not being substituted for
one. The next exact obligations are to identify the actual moving killed
walk transitions, transfer the constant-cell window bounds, and use the
existing continuous-corridor finite-partition geometry and energy squeeze.
A minimal original-route realization can adjoin the deterministic time
counter to the existing partial-step state for the proof, keeping one
kernel at each outer n and the same joint law/cutoff n throughout. The
physical walk definition is unchanged. Interval containment in a partition
cell then gives a forward simulation from the constant-cell partial step
to the moving one. An ignored scratch proof `.lake/StepSimulation.lean`
checks the generic finite successful-execution implication for time-indexed
state maps f_k, using the existing runPartialSteps iterator; it is not yet a
public theorem. This avoids defining a parallel inhomogeneous iterator or
assuming a random-time Markov property. The fixed deterministic cut times
and the native product bound then give the all-n lower event. The enlarged-
native upper comparison and continuous reciprocal-width energy squeeze
still require implementation, so whole moving-marked Lemma 2.6 and the
article's branch-survival/speed theorems remain open.

Validation: this checkpoint pins public Core
`914bed4e22eb0e01e2f32ee4172d15602da1d3d8`. Core's frozen production
proofs passed `.lake/mallein-varying-product-required/report.json`: every
stage exited 0 in 227.15 seconds, with 12,497 build jobs, all 197 required
regressions, tooling, reviewed axiom inventories, import boundaries and
style checks. Research's full build exited 0 (11,112 jobs); all 25
literature entries passed in
`.lake/mallein-varying-product-literature/report.json`. The native-result
interface check exited 0 (10,477 jobs, the two and fifteen named declaration
axiom inventories), and all four literature-tooling tests passed. The
external dependency pins remain unchanged. Production proofs stayed frozen
during these final checks; this factual validation record was appended
afterward. No thesis source/PDF, main branch, website or former preflight
branch was changed.

## Actual moving-event finite partition (2026-12-03)

The finite-product identification left open at 914bed4e is now implemented.
Core's RandomWalk Kernel/Killed/Moving realizes an arbitrary sequence of
measurable safe sets A_k by the existing killed additive step on ℕ×E,
using increment (1,z). It requires only a measurable additive commutative
monoid E with measurable addition, not a norm, topology, independence
assumption or moment. Measurability follows from the countable union of
{k}×A_k. The endpoint theorem identifies the exact clock start+H and
positions x+S_j∈A_(start+j) for all 1≤j≤H. No new iterator, probability
law or random-time Markov property is introduced.

Marked/Moving/Basic projects the displacement from the original joint
observation and uses the existing restrictNoise for its mark. Its power
identity is an equality with iidSequenceLaw ν of the actual positive-grid
path/endpoint event. This includes the last joint observation and retains
possible displacement/mark dependence. A constant cell corridor contained
in all moving sections visited by that cell gives the local kernel bound
by ordinary event inclusion. Marked/Moving/Partition applies the shared
finite product through measurable clock-position cores. Cell lengths can
vary or vanish; their sum is the actual total time. Its uniform local
window bounds remain explicit rather than assumed source asymptotics.

Research MovingPartition independently uses FunctionalBlocks' previously
reassembled power-product argument, the Core single-cell comparison and
canonical endpoint identity. It does not import/call Core's finished
moving-partition theorem. The source entry fixes the common cutoff to n
and writes the full source grid 0≤j≤n in its conclusion. Since the killed
step checks new positions, the initial point is handled explicitly by
core₀⊆A₀, precisely the role of f(0)<x<y<g(0) in Lemma 2.6. This is not
a hidden shift of the generation convention. All n marks are included,
and no block replaces the global cutoff by its local length.

The physical walk is unchanged: the deterministic clock only realizes
its time-dependent killing rule for the proof. The new generic power-sum
product specializes the existing finite-list kernel result; it does not
repeat the integral induction. Actual event identification is therefore
closed, while the continuous-boundary selection of contained cells/cores,
their exponential costs and reciprocal-width integral squeeze still need
to be connected. The all-n closed-grid/enlarged-native upper comparison
also remains open. Neither whole curved marked Lemma 2.6 nor the complete
branching/speed article is claimed proved. The original v2 functional
limit is Theorem 2.4; the marked small-deviation result here is Lemma 2.6.
Conditions (1.9) and (1.10), the printed normalization/publication audit,
and the unproved stable restart extension retain their earlier status.

For the next continuous-boundary step, v2 p.7 chooses J₀=[x,y],
J_j=[h(j/m)−ε,h(j/m)+ε] for j≥1, and cell intervals
I_j=[f(j/m)+ε,g(j/m)−ε]. In addition to the displayed 6ε margin around h,
choose ε<min(x−f(0),g(0)−y) from the already strict source initial
inequalities. This makes the entire initial core lie inside I₀, as the
uniform horizontal window estimate requires; the margin around h(0)
alone does not ensure that endpoint condition. This is a further choice
of a freely small parameter, not an extra hypothesis or a different
proof strategy. With floors t_j=⌊jn/m⌋, the next tasks are to obtain
H_j/n→1/m and uniform cell containment from the existing finite-partition
geometry, apply the proved arbitrary-H window rates simultaneously for
finitely many j, and identify their normalized log sum with the width
energy. Keep the outer mark cutoff n in every factor. As already recorded
for the horizontal block displays, v2's local E-index notation must not
be read as silently replacing that threshold by H_j.

Validation: public Core `aae54e3704c198b890014adf89ea80d20398f3ae`
passed `.lake/mallein-moving-required/report.json` with every stage exit 0
in 277.71 seconds: 12,503 production build jobs, 197 required regressions
with all registered axiom inventories, tooling, import boundaries and
style checks. Research pins that exact public commit and keeps every
external dependency record unchanged. Its full build exited 0 (11,118
jobs). All 26 literature entries passed in
`.lake/mallein-moving-literature/report.json`, including the fresh independent
MovingPartition compilation/axiom audit. The native-result interface check
exited 0 (10,477 jobs and both the two- and fifteen-declaration reviewed
axiom inventories); all four literature-tooling tests passed. Production
proofs were frozen during final verification; this factual record was
appended after the reports finalized. No frozen thesis/PDF, main, old
preflight, website or other repository was changed.

## Continuous marked corridors: completed raw-clock assembly

Production `Marked/Moving/StableRate` proves eventual positive probability
and the sharp continuous-corridor logarithmic limit, uniformly over a
nonempty compact initial interval. Only continuous separated boundaries,
the original scalar stable attraction and source small spatial scale are
used, with a vanishing joint mark tail. All 0<α≤2 are included; no
finite increment variance, sine centering, boundary atomlessness or
independence inside an increment/mark pair is supplied.

The finite cell proof keeps the common outer threshold in every factor.
The same-clock unmarked upper theorem now retains the constructed clock
and stable-path witnesses and identifies them by uniqueness of limits
and spatial scaling; the former weaker duplicate wrapper is removed.
`MovingRate` independently assembles the local Research endpoint lower
bounds and finite kernel product, then uses shared deterministic cell
geometry, native floor cuts and the integral/Riemann limit. Its upper
argument uses full-grid inclusion in an arbitrarily enlarged marginal
terminal-left corridor. It does not call the complete production marked
partition or continuous-rate theorems. The source global cutoff is n and
v2's non-strict tail is retained.

Remaining article work begins with the exact branching-barrier first and
second moments in §3 and the selection/diameter/speed chain in §4.
The literal printed norming convention above and the stable restart
extension remain distinct obligations. No frozen thesis or PDF is edited.

Validation for this checkpoint: public Core
`2d5051b210e847681ba0178c38f1292e6ddb44c7` passed
`.lake/mallein-continuous-verified-required/report.json`: every stage exit 0,
205.43 seconds, 12,517 build jobs, all 197 required Lean regressions with
named axiom audits, 68 tooling tests, import boundaries and Mathlib style.
Two earlier check runs stopped on root-import placement and a missing
explicit test import; both were corrected before the final successful run.
Research pins exactly that public Core SHA and preserves every external
package record. `.lake/mallein-continuous-source-verified/report.json`
records all four final steps exiting 0: full build (11,132 jobs), all 27
literature entries with fresh compilation and named axiom audits, the native
result interface (10,477 jobs and the two-/fifteen-declaration inventories),
and all four literature-tooling tests. Production and Research proof files
were unchanged during their respective final validations. This factual
record was appended after all reports finalized. No frozen thesis/PDF,
main, old preflight, Pages or other repository was modified.

## Uniform initial positions and finite branching-barrier steps

V2 Corollary 2.5, p.5 is a supremum over every real initial position;
its journal counterpart is Corollary 2.1, p.372. It is not the infimum
over an interior compact initial interval in Lemma 2.6. `Path/Uniform`
now retains the source finite-cover proof: starts outside [f(0),g(0)]
give an empty event; finitely many intervals around starts cover that
compact interval; each event is contained in a widened continuous corridor.
Energy continuity removes the width margin. The same original raw clock
and escape witness are used in every cover element. The ordinary one-start
lower bound comes from zero marks in the general lower theorem, not from
the uniform-start upper theorem, so the proof dependency is acyclic.
Research `UniformStart` independently reassembles that source upper proof
and log squeeze. Neither extra increment moments nor a uniform-initial
conclusion assumed as input is used.

The code constant C is the negative small-radius escape exponent for the
range-diameter tube of width 2r. The existing
`IsStableLevyProcess.exists_jointCorridorEscapeRate` identifies its constant
with the centered corridor (-r,r) under the same stable path law. Spatial
self-similarity and the arbitrarily narrower/wider corridor comparison give
the source width-one convention C_*=-2^α C for that **same** stable law.
The raw walk limit remains d C 2^α E(f,g), with κ_X(B_n)/n→d; the unit-clock
reindexed reference is spatially scaled by d^(1/α), with constant d C.
Therefore its canonical width-one constant is -2^α d C. These two reference
laws must not be silently identified. For any separately specified source
clock κ_s, conversion of the raw logarithmic limit requires proving
κ_s(a_n)/κ_X(a_n)→r, giving coefficient r d C 2^α; the literal source
coefficient for the unscaled stable Y requires r d=1. The printed
L*(x)=x^(α−2)E[Y²1{|Y|≤x}] remains in both v2 and the official journal text.
An exact proof of this source-clock conversion along its printed norming
has not been supplied. This is the precise remaining normalization bridge,
not a demonstrated counterexample or permission to replace Y by X.

`Spine/Path/Crossing` proves the actual source Lemma 3.3 finite sum,
reflected to the library's left-selection convention. The deterministic
ancestral inclusion uses the first crossing of l before u_N≤l_N, retains
surviving prefixes, and then the existing many-to-one/first-moment bound gives
P(survival below u)≤Σ_(k=1)^N exp(l_k−initial) P(l_j<S_j≤u_j,j<k).
It does not yet prove the shrinking-curve asymptotic in Lemma 3.3.

Lemma 3.4 uses ξ(u)=log(Σ_(v sibling of u)e^(V(v)−V(u))), which may be
minus infinity in a one-child family. Condition (1.9) instead directly
controls log(W/w_i), including the distinguished child's weight. Using
that nonnegative mark keeps a subset of the source-counted paths and gives
Σ_(j≠i)w_j≤W≤exp(T)w_i under its cutoff. This preserves the source
truncation/first-moment/spinal-MRCA argument. It does **not** assert the
finite-variance equivalence with a total-family-weight tail in the general
stable setting. `siblingContinuationMean_le_of_weight_bound` proves the
conditional mean estimate under the weaker, exact sibling-weight budget;
`...of_relative_log_le` derives the source-(1.9) sufficient condition.
Finite W at a realized surviving child is a pointwise domain condition;
original normalization makes it a.s. valid and supplies no new moment.
The independently reassembled BarrierSteps entry checks this precise sum.
No completed asymptotic first/second moment or full spine MRCA conditional
factorization is claimed yet; (1.9) and (1.10) are unchanged and not silently
discharged by finite-variance results.

## Finite-time comparison with Mallein's critical-rate selection article

The distinct reference is Bastien Mallein, *Branching random walk with
selection at critical rate*, arXiv:1502.07390v3, Theorem 4.2 and Remark 4.3;
Bernoulli 23(3) (2017), 1784–1821, DOI 10.3150/15-BEJ796. Theorem 4.2
assumes its own (1.1)–(1.3), with positive continuous h, and gives both
extremal endpoints divided by n^(1/3), almost surely. Remark 4.3 explicitly
specializes constant h to fixed capacity on scale (log N)^3/h^3. This
already supplies an a=1, same-scale almost-sure endpoint comparison; it is
not merely a fixed-N speed theorem, and must be included in novelty comparisons.
It does not assert the general initial exponent a or L¹ convergence.
The rightmost endpoint corresponds after reflection to the library's
left frontier. Constant h=t^(-1/3) gives the reflected full-capacity
coefficient -1+(π²σ²/2)t. Its displayed statements concern the article's
specified triangular capacities, so an exact arbitrary-N reindexing must
be checked before claiming a literal equivalence of every public statement.

The stable finite-horizon scale relevant to a future extension is
T_N=(log N)^(α+1)/L*(log N). The stable selected-speed formula alone
cannot give its endpoint L¹ limit: fixed-N time convergence supplies no
uniform error at these N-dependent times, nor uniform integrability.
No general stable finite-horizon L¹ or restart extension is asserted here.
Primary texts: https://arxiv.org/html/1503.03762v2 ,
https://www.mathnet.ru/eng/tvp5117 ,
https://arxiv.org/html/1502.07390v3 .

### Separate issue in the literal global inverse (1.7)

A visual check of v2 p.2 confirms that (1.7) takes the infimum over all
x>0 with equality κ_Y(x)=n; no large-x restriction is printed. This has
a small-branch problem independently of the X/Y scaling distinction.
For standard normal Y with density φ, put
H(x)=E[Y²1{|Y|≤x}]=2∫₀ˣ t²φ(t)dt. Continuity and φ(0)>0 give
H(x)~(2φ(0)/3)x³ as x↓0 and hence κ_Y(x)=x²/H(x)~3/(2φ(0)x)→∞.
For each ε>0 and every integer n>κ_Y(ε), continuity gives a solution
0<x<ε of κ_Y(x)=n. For each fixed n the divergence at zero also keeps its nonempty level set
a positive distance from zero. Thus 0<b_n≤ε eventually, and **the literal
b_n tends to zero**, rather than infinity.
Taking X=Y standard normal satisfies ordinary attraction to that Y along
√n. But S_n/b_n then has Gaussian variance n/b_n²→∞ and is not tight,
so this is a counterexample to the standalone claimed attraction/norming
“if and only if” after (1.7). It is not claimed as a counterexample to
the full selected-speed theorem under all its branching assumptions.
Unlike the withdrawn variance-mismatch example, this argument specifies
exactly the premise (ordinary Gaussian attraction) and conclusion that fail.

This calculus/source review is **not** a new Lean proof of the Gaussian
small-branch assertion. It is retained as an explicit mathematical audit;
no literature entry claims the literal inverse has been verified. A bounded
modification or a generalized inverse on a sufficiently large-x domain is
the usual way to select the asymptotic branch; neither is silently written
into the source. The production interfaces require the actual stable
attraction and divergent norming and are unaffected by the printed inverse.
The raw-clock/source-clock scaling distinction still needs its own proof,
even after this inverse convention is repaired. The frozen exposition is
unchanged.

Validation for uniform starting positions and finite barrier steps: Core
`ebc1456c2247a10f5ec88950ff92d6ae0dab8377` passed the final
`.lake/mallein-uniform-crossing-final-required/report.json`, every stage
exit 0 in 207.53 seconds: 12,527 build jobs, all 197 required Lean tests
with named axiom audits, 68 tooling tests, import boundaries and Mathlib
style. A preceding full run also passed; the final run followed the
weakening that removes the unnecessary zero-in-initial-section premise
from the public supremum theorem. The source-specific Corollary 2.5
reassembly retains its displayed source hypotheses.

Research pins that exact public Core SHA, preserves every external package
record, and keeps the dependency checkout clean. Final evidence is
`.lake/mallein-uniform-barrier-source-verified/report.json`: full build
11,150 jobs, all 29 literature entries freshly compiled and axiom-audited,
the native result interface (10,479 jobs; two and fifteen declarations),
and four literature-tooling tests all exited 0. The BarrierSteps focus
build initially lacked an explicit namespace open; it was corrected before
this final fresh validation. All successful final axiom reports use only
propext, Classical.choice and Quot.sound. Neither proof source was changed
during its final verification; this record was appended after completion.
The Gaussian inverse-definition diagnosis is the mathematical review above,
not a new Lean theorem hidden behind those test counts. No frozen thesis,
PDF, main, old preflight or website was changed.

### Variable horizons needed for §3 (current checkpoint)

The old full-grid uniform-start upper proof handled a fixed index n; it could
not be substituted directly at `H_n=floor(τ n)` while retaining `a_n` and
boundaries at `j/n`. The missing small-deviation step is now proved, rather
than assumed as a target rate or hidden in a time-change premise. Core extracts
the already proved translation-invariant range estimate once, combines
independent finite cells with variable lengths, and approximates continuous
limiting boundaries by uniform outer cells. It needs only `a_n→∞`, eventual
`H_n>0`, `κ_X(a_n)/H_n→0`, raw scalar attraction and the already identified
reference escape law/clock. Arbitrary triangular boundary functions need only
one-sided uniform outer approximation. There is no new mark, moment, derivative,
zero-boundary-mass, or fixed horizon-ratio assumption.

The finite-grid event itself now accepts arbitrary deterministic boundary
functions: finite observations are measurable without boundary continuity.
The previous horizontal upper and fixed-grid uniform upper are special cases
of the shared range/partition proof, not parallel implementations. The fixed
uniform upper also no longer takes redundant explicit stable-law and cdf
hypotheses already supplied by its escape-law argument. Research UniformStart
preserves the original finite-cover proof from the preceding checkpoint.

The new independent `BarrierPrefix` source assembly explicitly proves uniform
convergence of the time-restricted curves using compact uniform continuity and
exactly identifies `((H_n/n)*(j/H_n))=j/n`. Separation is only on the restricted
interval. This is directly applicable to each fixed `τ<1` of Lemma 3.3 even
when the full source corridor collapses at time 1. It keeps the actual spatial
scale at n; no same-old-address or changed random process is involved.

The full Lemmas 3.3–3.4 are still open. For 3.3 the remaining mathematical
steps are the shrinking-width energy calculation, finite crossing-mesh sum
and mesh/parameter optimization. For 3.4 they include the boundary-start
marked entrance and the conditional expectation of actual off-spine counts.
The existing `LocalBias.Tree.Immigration.condLExp_normalSubtree` gives the
normal-subtree law with the full stopped information and no moments; it must
be instantiated and identified with the raw BRW complete-family observations,
then summed with the proved relative-sibling bound. A total-density immigration
bound alone does not identify the unweighted, path-and-family-restricted count.
No extra finite cross moment or global UI is an acceptable replacement.
Theorem 3.1, Remark 3.2 and §4 remain downstream of these precise obligations.
The independent printed norming/inverse review does not block these raw-clock
proofs and is not silently resolved by them.

Checkpoint verification: Core `d052cd8b11f3d061929ad3cbaa10544f5977812b`
passed `.lake/mallein-variable-prefix-required/report.json` with every step
exit 0 (210.36 s): 12,533 build jobs, 197 registered required regressions
and named axiom audits, 68 tooling tests, import boundaries and Mathlib style.
Research pins that exact public commit, preserves all other manifest package
records and keeps its Core checkout clean.

The final `.lake/mallein-variable-prefix-research-verified/report.json` records
exit 0 for the full Research build, all 30 freshly compiled literature entries
with named axiom audits, the native result build/interface audits and four
tooling tests. The successful new prefix proof uses only propext,
Classical.choice and Quot.sound; failed exploratory elaborations were corrected
before this complete fresh check. Proof sources were not edited during final
validation. This record is appended after the reports completed. No frozen
thesis source/PDF, main, old preflight, website or external registry changed.

### Shrinking energy and finite probability optimization

`BarrierUpper.lean` now computes the exact restricted energy for a corridor
with width `w(1−t)^(1/(α+1))`. The two native substitutions and Mathlib
`integral_rpow` give
`∫₀^τ (1−s)^(−α/(α+1))ds = (α+1)(1−(1−τ)^(1/(α+1)))`.
The retained original-clock prefix exponent is
`d C 2^α w^(−α)(α+1)/τ * (1−(1−τ)^(1/(α+1)))`.
All boundary constraints remain at `j/n`, including the prefix endpoint.
No auxiliary probability model or moment assumption is introduced.

The critical balance `a_n κ_X(a_n)/n→1` now derives the required
`κ_X(a_n)/n→0` and converts the estimate to exponent `a_n(E(τ)+ε)`.
In particular the clock-smallness conclusion is not an extra input in this
source-scale entry, and convergence at a fixed n is not evaluated illegally
at a varying horizon.

The source critical equation
`θ=K w^(−α)−w/(α+1)` and native real-exponent Bernoulli give
`θt−w(1−t)^(1/(α+1))−K w^(−α)(α+1)(1−(1−t)^(1/(α+1)))≤−w`.
The finite weighted crossing sum consequently has bound
`card(ι) exp(a(−w+ε))` whenever the displayed prefix and endpoint comparison
inputs hold. The actual raw offspring-field survival event is then bounded
by `N exp(a(−w+ε))`, using Research's independently reassembled first-moment
crossing result. The four new named checks retain only the reviewed axioms.

**Exact remaining boundary:** this is not the complete asymptotic Lemma 3.3.
Its last finite-tree bound explicitly takes prefix probability estimates for
the chosen mesh map and endpoint-curve error. These must still be instantiated
simultaneously from the fixed finite time mesh, with one common n threshold;
the growing cardinality factor needs its critical-scale logarithmic estimate.
No such target conclusion is silently assumed by a completion claim. The
actual biased-tree marked second moment and Lemma 3.4 remain open. No finite
cross moment or variance replaces the original relative-sibling tail.
The raw increment clock and printed limiting-law clock remain distinguished.

Next cardinality step (mathematical route, **not yet a Lean theorem**):
no new regular-variation premise is needed. Critical balance and divergent
a_n give a cutoff R with `c=Vν(R)>0`; monotonicity gives Vν(a_n)≥c
eventually. Since κ_X(a_n)=a_n²/Vν(a_n), critical balance yields
`n≤(2/c)a_n³` eventually. Taking logarithms and using log(a_n)/a_n→0
gives log(n)/a_n→0. The remaining finite-mesh and common-threshold argument
still needs to be formalized; this observation is not counted as completion.

Verification for this source-only checkpoint: Core remains pinned at public
`d052cd8b11f3d061929ad3cbaa10544f5977812b`; its source tree and all dependency
records are unchanged. `.lake/mallein-shrinking-energy-crossing-verified/report.json`
records exit 0 for full Research build (11,160 jobs), all 31 freshly compiled
reference entries with their named axiom audits, the native result build and
2/15-declaration axiom audits, and four tooling tests. All four new declaration
reports use only propext, Classical.choice and Quot.sound. Failed focus
elaborations were corrected before this complete verification. Sources stayed
frozen during the final run; this evidence was appended after completion.
No frozen thesis/PDF, main, old preflight or website files changed.

### Complete raw-clock upper: common mesh and logarithmic prefactor

The earlier open mesh and n-factor obligations for the raw-clock upper are
now closed. Core `Norming/Asymptotics/Critical.lean` proves the stronger
scale theorem under only local finiteness, a_n→∞ and an eventual positive
lower bound for `a_n κ_X(a_n)/n`: n≤K a_n³ eventually and log(n)/a_n→0.
No stable-domain, regular-variation, normalization, parameter-sign or global
moment premise is present in this generic result. A positive fixed truncated
second moment is derived from the lower balance, not supplied separately.
The pure κ=u²/V identity was moved, without changing its name or adding an
alias, from the inverse-scale proof into Norming/Basic.

Core `FloorPartition.exists_prefix_cut` explicitly retains a cut no later
than the last observation before crossing, at normalized endpoint distance
at most 1/m+1/n. Compact uniform continuity chooses one fixed finite mesh.
A finite intersection of eventual prefix bounds supplies the common n
threshold; the zero-time mesh point uses probability one. No growing mesh
is substituted into a fixed-mesh eventual statement.

The complete entry is
`ProbabilityTheory.BranchingRandomWalk.Spine.Barrier.eventually_measure_survival_le_exp_of_critical_scale`
in `Spine/Barrier/StableUpper.lean`. Under the original normalized raw law,
spinal scalar attraction and its escape/clock, critical balance, θ≥0 and w>0
with `θ=K w^(−α)−w/(α+1)`, K=−d C 2^α, it derives
`P(∃|u|=n: V(u_j)≤θ a_n j/n)≤exp(a_n(−w+ε))` eventually for every ε>0.
The actual probability bound has no supplied prefix probability, mesh-error,
UI, cross-moment, finite-variance, finite-family or nonextinction hypothesis.
It also handles zero survival probability without treating Real.log(0) as
negative infinity. This is the implicit-root, reflected original-clock
quantitative form of Mallein v2 Lemma 3.3; the printed clock calibration and
inverse notation remain the separate source audit above.

The reusable original-time random-walk prefix comparison has one production
owner, `FromIncrementLaw/Path/Prefix.lean`. Research BarrierPrefix retains
its independent uniform-continuity/exact-grid proof. Research BarrierUpper
now separates prefix exponent error η and endpoint-curve error ε in its
finite estimate. Research BarrierSurvival independently reassembles the
complete source upper, using those existing reference proofs and shared
Core floor/logarithmic primitives; it never calls or imports the finished
Core survival-upper module. The shrinking profile and finite-assembly
helpers stay private in the single Core branching-barrier entry.

### Immediate Lemma 3.4 boundary

The lower and second-moment argument is still open. The normal-subtree
conditional law already proved for general state kernels is applicable,
but the source's actual count retains a mark depending on the entire family
and selected slot. The raw complete-family observations must be identified
with that conditional-law interface; bounding only a total-density immigration
observable would not establish the required unweighted marked count. A pure
family-record lift, if needed, must preserve the existing law rather than
introduce a second branching process. The original relative tail (1.9),
not a finite untruncated cross moment, supplies the sibling budget.

A concrete rounding point for the entrance step: v2 p.10 chooses
p=floor(εa_n) and forces increments in [x,y]. The actual endpoint interval
is [xp,yp], not exactly the displayed [xεa_n,yεa_n]. The normalized endpoints
converge to xε,yε; a slightly enlarged compact interior interval repairs this
within the original forcing/marked-corridor method. The terminal-window
restriction from the preceding first-moment display must also be retained
when applying the marked lower bound. This is a source-proof audit for the
next implementation, not a newly proved lower estimate or a modification of
the frozen exposition. Theorem 3.1, Remark 3.2 and §4 remain downstream.

A simpler adapter for Lemma 3.4 is available in the existing additive state
kernel, so a new family-record interface should not be built first. For a
present child, if y_j=x+φ(e_j), the required score is
`log(∑_j exp(−(y_j−x)))+(y_i−x)`. It is recoverable from the parent position
and the whole indexed offspring-state family; other raw mark information is
not used by this cutoff. `Spine/Additive/StateKernel.map_stateTree_law`
already transports the complete raw-field position tree to the ordinary
state-tree law. The generic normal-subtree law can therefore be instantiated
with these existing observations. The measurability, count identification
and finite-generation biased-density calculation must still be proved; this
paragraph records the minimal route, not a completed second-moment theorem.

Final verification: Core `caafa7548b0d83b8f42d20f32de475761ba0013a`
passed `.lake/mallein-stable-survival-upper-final-required/report.json`,
every stage exit 0 in 205.73 s: 12,539 build jobs, all 197 required
regressions with named axiom audits, 68 tooling tests, import layering and
Mathlib style. Earlier focus elaborations were repaired before this full run.
Research pins that exact public Core commit and preserves all other package
records; its Core dependency checkout stays clean.

`.lake/mallein-complete-survival-upper-verified/report.json` records exit 0
for full Research build (11,164 jobs), all 32 freshly compiled literature
entries and their named axiom inventories, the native result build and
2/15-declaration audits, and four tooling tests. The new actual-tree upper
uses only propext, Classical.choice and Quot.sound. Proof sources stayed
unchanged during final verification; this evidence is appended after all
reports completed. Core and Research keep their separate proof routes, with
no aliases, new axioms, source-normalization substitution or frozen thesis
and PDF edits. Main, old preflight and website repositories were untouched.

## Relative marked count: state-law identification

The next minimal bridge is proved without a family-record lift or a second
branching process. `State.markedPathCount` observes ancestral states and an
arbitrary fixed-slot measurable offspring-family mark in generation `n`
information. Its deterministic raw-field representation and complete law
transport reuse `stateTree` and `State.treeKernel` for an arbitrary measurable
update. No reproductive moment, finite child count or measurable index-space
instance is required by this generic observation.

For the additive update `y_i=x+φ(e_i)`, the existing relative score satisfies
`log(Σ exp(−y_i))+y_j=log(Σ exp(−φ(e_i)))+φ(e_j)` on present finite-weight
families. The common shift cancels. Finiteness matters because `ENNReal.toReal`
at infinity is totalized; it is not omitted from the deterministic identity.
Core's `Additive.map_relativeMarkedPathCount_law` assumes only a.e. finite
weight under the original offspring law. Coordinate marginals and countable
addresses give simultaneous finiteness; the original expectation-one condition
implies this a.e. premise. Neither finite untruncated cross weight nor a
finite-variance tail equivalence enters this proof.

Research `MarkedCountLaw.relative_count_observation` reassembles this actual
count identity from the source normalized law, without importing or calling
Core's completed additive count-law module. Its `relative_count_law` reconstructs
the distributional equality from the complete state-tree law and that identity,
rather than calling the new Core transport.
`MarkedCountLaw.immigration_count_condLExp` then uses the existing single
normal-subtree conditional-law interface. The integrand is a nonnegative
stopped-information coefficient times any measurable nonnegative function of
the marked count. In particular it allows the count and its square, without UI
or integrability assumptions. This establishes that the conditional subtree
observable is the required actual count, not merely a total-density immigration
observable. The source's particular full-spine good event and its
stopped-information measurability still have to be instantiated, together with
the actual finite-generation spine MRCA sum. The conditional identity above
does **not** itself bound that sum.

The relative score and its existing affine/nonnegativity proofs have one owner,
`Spine/Tilted/RelativeWeight.lean`; quadratic-tail predicates import them.
The common generation-coordinate measurability proof is also reused by
ancestral histories. No aliases or duplicate production proofs remain for
these moved declarations. Independent source verification stays in Research.

Remaining Lemma 3.4 obligations are the actual spine MRCA aggregate, marked
entrance with the floor error and retained terminal window, the source prefix
and suffix estimates, and the probability ratio. Theorem 3.1, Remark 3.2 and
§4 speed assembly remain unproved; no frozen exposition or PDF was edited.

### Verified count-law checkpoint

Core `7c48e60770911fdceb5e3386042f5fffd552eddb` passed
`.lake/mallein-relative-count-verified/report.json`: every stage returned 0,
322.88 seconds total, full 12,547-job build, all 197 required regressions
and their named axiom inventories, 68 tooling tests, import boundaries and
Mathlib style. Proof sources were fixed throughout this final successful run;
prior focus runs were superseded by it. The additive transport calls the
single generic state-count distribution theorem.

Research pins that exact public Core SHA; all external dependency records
remain unchanged and the dependency checkout is clean.
`.lake/mallein-relative-count-verified/report.json` records return code 0 for
all four final Research stages: the 11,248-job build, all 33 freshly elaborated
literature entries with their named axiom audits, native public-result and
model-bridge checks, and four tooling tests. All three new source reassembly
declarations use only propext, Classical.choice and Quot.sound. No proof source
changed during final Research verification; this evidence was appended only
after the four completed reports. No new axiom, sorry, compatibility alias,
finite cross-moment premise or alternate family process was introduced.
The frozen thesis/PDF, main, old preflight and website repositories were untouched.

## Entire spinal event and ordinary count conditioning

The previously open full-spine event measurability is now proved in the native
first-normal-line information. For a fixed address, the endpoint's inherited
state and the complete offspring families of its strict ancestors lie in its
birth information. Restricting to every prefix being distinguished excludes
any earlier normal entrance. The existing
`IsOptionalLine.measurable_censored_no_strict_ancestor` therefore applies;
no alternative stopped-information object or new optional-line definition is
introduced. Countable union over depth-n addresses gives the whole spinal
event without assuming a measurable chosen address or generation-observable
line. The information results need neither local admissibility nor moments.

Core `State.measurable_ancestralObservations` exposes this joint observation.
`LocalBias/Tree/Immigration/Observation.lean` owns its fixed-address and
whole-generation spinal event specializations. Research `SpinalEvent.lean`
instantiates them with scalar corridor bounds and the relative family mark at
**every** chosen ancestral child, including the terminal edge. It proves that,
when distinguished nodes are exactly the realized ray, its existential event
is precisely the stated scalar and full-family constraints on that ray.
At this checkpoint the cutoff was the stronger log W+X≤R, giving a subset
of the original count. The later exact-cutoff checkpoint below replaces that
threshold in the same event by log(1+exp R), proving its pointwise equivalence
to the original siblings-only logarithmic cutoff on present finite-weight
families. The full-spine indicator still enters the existing normal-subtree
conditional identity without an assumed coefficient-measurability premise.

The count split is also proved deterministically. General line reindexing in
`Combinatorics/UlamHarris/Line/Sum.lean` retains a separate unexited payoff;
coverage of infinite rays is not assumed. The finite-depth mass support now
uses its covering version instead of a duplicate append-map argument.
`Spine/Tree/Observation/Immigration.lean` isolates the actual spinal endpoint
and first-normal descendant contributions for any present generation-n
payoff. Only payoff support and the exact distinguished-ray identification
are required; no additional prefix-presence assumption, finite offspring or
integrability enters. Research reconstructs the count split using the general
cut sum and role cases rather than calling Core's completed split theorem.

For ordinary subtree means, `Additive.markedPathCount_statePayoff` identifies
state-only payoffs with the existing raw-field `pathGeneration`.
`Additive.lintegral_markedPathCount_le_pathGeneration` drops dominated family
restrictions before averaging. This comparison uses the canonical complete-tree
law, not a second process. It needs neither boundary normalization nor a.e.
finite exponential family weight; even measurability of the smaller payoff
is unnecessary for the nonnegative integral inequality. Research retains the
source cutoff-removal proof with a private helper and does not call the
completed production integral comparison. Its conditional upper bound has the
actual full-spine indicator and the **original raw offspring law** on the right.

Remaining obligations are substantive: identify/dominate the source's whole-
ancestry Γ(u) by its ordinary suffix count, connect the finite-generation biased
density and sum the actual sibling contributions using the relative budget,
insert the stable prefix/suffix rates, and prove the marked entrance with
`floor(ε a_n)` and the final endpoint restriction. The source interval at the
end of forced entrance is `[xp,yp]`; its enlargement and terminal window are
not silently omitted. The lower probability bound of Lemma 3.4, Theorem 3.1,
Remark 3.2 and §4 are still open. No result here is advertised as closing them.

### Source reconstruction and final verification

Recovery baseline: Core `7c48e60770911fdceb5e3386042f5fffd552eddb` /
Research `f8412c61b54f05eb454bc3c50645852536f6b5b5`, before the full-spinal
conditioning additions. The original count partition and cutoff-removal
steps are reconstructed directly from Mallein arXiv:1503.03762v2 Lemma 3.4,
p.11. Production entries are
`Spine/Tree/Observation/Immigration.tsum_present_eq_normalSubtrees_add_spine`
and `Spine/Additive/MarkedPaths.lintegral_markedPathCount_le_pathGeneration`.
Research calls neither completed theorem: it independently uses general cut
reindexing, role cases, the complete-tree law and the unmarked-count identity.
The concrete event's measurability is an explicit specialization of the
existing optional-line censoring result through Core's joint ancestral
observation theorem. This is not an assumed measurable coefficient.

Core `b5628f417e46bdddbfe2cb527bb556691ccf8b2f` passed
`.lake/mallein-spinal-conditioning-verified/report.json`, all stages exit 0,
207.80 seconds total: full 12,553-job build, all 197 required fresh regressions
and named axiom audits, 68 tooling tests, import boundaries and Mathlib style.
The proof sources were fixed throughout this final successful run; earlier
focus elaborations were repaired before it. The Core worktree is clean and
that exact commit is publicly pinned by Research, with all external package
records unchanged and a clean dependency checkout.

Research `.lake/mallein-spinal-conditioning-verified/report.json` records exit
0 for every completed stage: full 11,256-job build, all 34 fresh independent
literature entries with named axiom audits, native public-result/model-bridge
checks and four tooling tests. The seven new named source declarations use
only propext, Classical.choice and Quot.sound. This validation text was added
after the final four reports completed; no Lean proof source changed during
the run. Frozen thesis/PDF, main, old preflight and website repositories were
not modified. No new axiom, sorry, compatibility alias, extra reproductive
moment or second process/law interface was introduced.


## Exact original sibling cutoff and one-family integral

This checkpoint supersedes the stronger B≤R source-event choice in the preceding
conditioning checkpoint. For w_i=exp(−X_i), W=Σ_j w_j and present i with W finite,
S=Σ_(j≠i)w_j/w_i and B=log W+X_i satisfy 1+S=exp B. Consequently
log S≤R iff S≤exp R iff B≤log(1+exp R). The first logarithm is the native extended
logarithm: it equals −∞ when there are no siblings. The all-family real score is
not identified with that logarithm. `SpinalEvent.spinalCorridorCondition` is
updated in place to the calibrated threshold, with its pointwise equivalence
proved under present/finite realized families; all its existing stopped-event
measurability and normal-subtree conditional formulas recompile unchanged.

For the source (1.9) weighted integral, the one-generation marked compensation
formula gives exactly the joint-law B tail. The S-log tail is bounded by that
strict B tail at the same R: log S≥R implies S≥exp R and exp B=1+S>S.
`ReproductiveTail.sibling_tail_of_weighted_family_tail`
therefore proves c(R) Qhat(log S≥R)→0 whenever the raw weighted B tail times
c(R) tends to zero and c is eventually nonnegative. This includes the source
prefactor, without importing a finite-variance equivalence or assuming equality
of the two tail events. Raw a.e. finite W and probability of Qhat follow from
E W=1. The structural transfer helper in Core works even without normalization.

For each actual family, S≤K gives Σ_(j≠i)w_j≤K w_i without a finite-W premise.
Original-law continuation means are bounded childwise by exp(U−x)q w_j;
summing and using the selected child's absolute position x+X_i≥L gives
Σ_(j≠i)E Z_j≤exp(U−x)q K exp(x−L). Integrating on a measurable family/child
event A retains its actual Qhat(A) factor. No independence of A and the family
is asserted or needed. Core exposes arbitrary nonnegative K, including infinity;
Research independently reconstructs the source K=exp R integration from the
child estimate and nonnegative integral monotonicity, without calling Core's
completed integrated sibling theorem. The stronger all-family Core cutoff
specialization is now derived from this single exact-budget implementation.

### Remaining mathematical boundary

This is a one-family integral, not the complete finite-generation MRCA bound.
The remaining chain is actual source Λ(u) suffix-count domination, the full spinal
conditioning and sum over generations with uniform prefix/suffix bounds,
followed by the marked forced entrance with p=floor(ε a_n), interval [xp,yp]
and retained terminal constraint. The entrance rounding must not be replaced
by [xε a_n,yε a_n] pointwise. Lemma 3.4, Theorem 3.1, Remark 3.2 and §4 are not
claimed closed. The printed/source normalization issue is not changed here.

The source p.11 denotes the descendant count by Λ(u); references to Γ(u) in
older audit entries refer to this same still-unassembled descendant count,
not a separate source random variable. The full record many-to-one theorem
`Spine.familyPathManyToOne` already retains all ancestral families and slots,
and `Spine.markedPathManyToOne` supplies their joint increment/mark IID
projection. The entrance first moment can use these established identities;
there is no need to postulate an additional actual-spine mark independence law.
The original p.10 display drops its final window and uses the unrounded
[xεa_n,yεa_n]; the already recorded repair must retain the final window and
actual [xp,yp] before a limiting interior enlargement.


### Exact-cutoff checkpoint verification

Core `7cd94d8226dad6a4c0f840ca194492f61f5b8e2b` completed the final full check
with proof sources fixed throughout: all five stages exited 0, 12,553 build
jobs, 197 fresh required Lean regressions with registered axiom verification,
68 tooling tests, import boundaries and Mathlib style. The final report is
Core `.lake/mallein-sibling-source-exact-verified/report.json` (236.86 seconds).
This final run followed the strengthening to the source's non-strict (3.7)
sibling tail; the earlier in-progress run is not the final evidence.

Research pins that exact public Core SHA; every other manifest package record
is unchanged. Research `.lake/mallein-sibling-source-exact-verified/report.json`
records four actual exit-0 stages (152.95 seconds): the 11,258-job build,
35 fresh literature Lean/axiom checks, the native 2/15-declaration interface
checks, and 4 tooling tests. Source proofs were fixed throughout those checks.
Registered declarations use only propext, Classical.choice and Quot.sound;
no new axiom, sorry, or additional reproductive moment is introduced.
These checks certify the exact tail/calibration and one-family integral
checkpoint above, not the still-open complete Lemma 3.4 MRCA/entrance bound.
Frozen thesis sources/PDF, main and old preflight were not modified.


## Actual finite MRCA square bound and original marked-count probability ratio

The former one-family integral checkpoint is now followed by actual finite
MRCA integration. The deterministic ray-boundary partition groups generation-n
payoffs as the ray endpoint and the finite k<n sum over siblings born at
k+1 and all their descendant suffixes. No positive payoff is lost, and absent
branches have zero source payoff. Infinite families are not replaced by finite
families, and the sums are nonnegative extended sums.

For general admissible local bias, let R_u be its existing address density
and C(T)=Σ_u g(u,T). The original-law a.e. density budget 1≤D R_u on g>0
implies C²≤D Σ_(|u|=n)R_u g(u,T)C(T). Fixed-generation many-to-one applies
to the full generation-measurable product gC, preserving all family marks.
On the unique realized ray, the deterministic finite partition and g≤1 give
E C²≤D(E_hat A+Σ_(k<n)E_hat[A Σ_siblings Λ(u)]), where A=g(w_n,T),
Λ(u)=Σ_v g(uv,T). These are actual counts on the original biased complete
tree; no conditional expectation, immigration bound or future independence
is assumed as input. No finite second moment is assumed.

The additive specialization does not request this density budget from the
caller: on raw field realizations, presence of a counted endpoint supplies
presence of every ancestor. The existing harmonic address-weight telescope
then gives R_u=exp(−endpoint), with root zero. Endpoint≤U yields 1≤exp(U)R_u.
The existing complete raw-field/state-tree law transports the resulting a.e.
budget to the original canonical tree. Only raw probability and EΣexp(−φ)=1
are used. In particular no spine mean/variance or reproductive tail is needed
for this algebraic finite-generation step.

Research `SpinalSecondMoment.lean` independently reproduces these steps and
specializes its address payoff to the actual summand of existing
State.markedPathCount with its relative-family mark. The fixed-source F may
contain the exact calibrated reproductive cutoff; F and its correlated state
and mark records are not replaced by independent marginal observations.
The private list/tuple reindexing proves equality with markedPathCount, not
merely a comparison with another count. Its probability-ratio corollary uses
the actual mean and the displayed actual MRCA expression, via the existing
nonnegative Cauchy–Schwarz theorem. A finite positive displayed expression is
an explicit premise there, not a claimed consequence of (1.9) at this stage.
The source route is preserved from Research 396f36b690fd570b03fc2d04de298bebff31a11d;
neither completed Core second-moment target is imported/called by this entry.

### Exact remaining obligations

The deterministic domination of each actual Λ(u) by its suffix tube count
is now proved: source-positive terms have length n, the suffix has length
n−|u|, and (u++v).take(|u|+j)=u++v.take(j) identifies the actual inherited
states. Family constraints and earlier ancestry are dropped only in this
upper comparison; the original count definition is unchanged. The existing
first-normal conditional count estimate, with the already measurable complete
spinal event, gives descendantIntegral_le_originalTubeMean after native
nonnegative conditional integration. No integrability or independence is added.

The numerical source estimate still requires summing these normal-root bounds
by generation with the exact sibling budgets. Only then may the uniform tube bounds turn the
actual integrals into Ψ_(0,A) Ψ_(a+1,A) terms and yield the claimed logarithmic
second-moment rate. That evaluation is not smuggled into the new theorem as
a moment/independence assumption. The marked entrance with p=floor(εa_n),
[xp,yp] and the final terminal window is also still open. The new ratio is
not a completed Lemma 3.4 survival asymptotic, Theorem 3.1 or §4 speed proof.


### Actual-MRCA checkpoint verification

Core `7ce036c11dd4a95b52eb580dffbc5874235651bf` completed its final full check
with mathematical sources fixed throughout: all five actual exits 0,
12,557 build jobs, 197 fresh required Lean regressions with registered axiom
audits, 68 tooling tests, import boundaries and Mathlib style. Core's
`.lake/mallein-actual-mrca-verified/report.json` records 214.76 seconds.

Research pins that exact public Core SHA; every other manifest package record
is unchanged. Research `.lake/mallein-actual-mrca-verified/report.json` records
four actual exit-0 stages: 11,262-job build, 34 fresh literature/axiom checks,
native 2/15-declaration interface checks, and 4 tooling tests. The three new
source declarations and all registered declarations use only propext,
Classical.choice and Quot.sound. Mathematical sources were fixed during this
final verification. No new axiom/sorry, extra moment, model or count interface
is introduced. Frozen thesis/PDF, main and old preflight remain untouched.

This certifies the actual finite MRCA-integral square bound, its actual-count
probability ratio and the fixed-normal-root Λ(u) integral comparison. It does
not certify the still-open numerical tube aggregation, marked floor entrance
or complete Lemma 3.4/Theorem 3.1/§4. The source probability-ratio finiteness and
positivity premises are recorded explicitly above and have not been disguised
as consequences of the as-yet-unassembled stable bound.


## 2026-12-04: identify actual normal-root and finite-generation sums

Mallein v2 Lemma 3.4 p.11 conditions the actual Λ(u) descendants at the first
normal birth. Its subsequent display groups those roots by split generation.
The previously checked conditional mean was a fixed-root statement, whereas
the checked second moment was expressed as a finite generation sum. The
identification between these expressions is now proved on the actual biased
additive tree in `SpinalSecondMoment.ae_mrcaSum_eq_normalRootSum`.

Core `State.ae_treeKernel_survive_prefix` derives ancestor presence from the
existing optional reproduction law: an absent parent has only absent children.
It works for arbitrary measurable states and countable slots, without
measurable state equality. Core `Spine.tsum_normalEntrance_eq_spineSiblings`
reindexes any nonnegative root payoff supported at depth at most n and with
present ancestors on its positive support. On such support, being normal is
exactly being off the unique distinguished ray; first normal birth is therefore
first departure from the ray. Native countable summation and the existing
ray-boundary generation identity give the finite generation sum.

Research applies this support result to the existing actual descendant count,
whose positive summands already require generation n survival. It derives
all support premises under the canonical biased law and uses the already
proved measurable ray observation. No model, count, local bias, independence,
finite offspring or cross-moment interface is introduced. The source-specific
deterministic support argument is private; the general mathematical root sum
is shared from Core.

This is a support/reindexing checkpoint, not the numerical conclusion of
Lemma 3.4. Remaining obligations: interchange the normal-root conditional
integrals with the actual MRCA sum; insert exact sibling budgets and both
uniform tube probabilities; obtain a finite positive numerical denominator;
then prove the marked entrance with p=floor(εa_n), actual [xp,yp] positions,
and final endpoint window. No stable survival lower rate is claimed here.

The same checkpoint additionally proves
`descendantIntegral_le_uniformTubeProbability`. At each inherited normal-root
state y, the existing path many-to-one inequality bounds the original suffix
mean by exp(upper(n)−y) times the suffix tube probability. Inserting any
uniform envelope q into the previously proved actual Λ(u) integral gives
that numerical factor while leaving the whole spinal event inside the
integral. This is an actual original-law subtree estimate, not the unrelated
one-family tilted-law integral; it does not assume independence of the event
and family. The general path many-to-one endpoint-weight inequality is shared
Core mathematics; no completed Core second-moment/survival target is called.
The q envelope is explicit input to this finite-root estimate, not an assumed
BRW second moment, normalized rate, or completed survival result. Aggregating
it with the exact sibling budget is still required.

### Next numerical target (not yet a Lean conclusion)

Write U for the terminal upper position, L_j for the tube's lower position,
and R for the exact siblings-only cutoff log S≤R. If q_0 bounds the full
unmarked spine tube probability and q_j bounds the suffix probability after
generation j, the remaining conditional integration must give

    E[C²] ≤ exp(U) q_0 [1 + Σ_(k<n) exp(U−L_(k+1)+R) q_(k+1)].

Both probability factors must be retained. The q_j can be chosen as the
strictly positive finite exponential upper envelopes supplied by the checked
uniform small-deviation estimates, rather than as exact probabilities that
might vanish. The displayed finite numerical expression would then be
strictly positive and finite: exp(U)q_0>0 and the bracket is at least 1.
This explains how to discharge the probability-ratio side conditions without
assuming that an exact tube probability is positive. It is not a proof of
the missing integral aggregation. The marked first-moment lower bound still
needs its floor entrance and final terminal window.

### Normal-root checkpoint verification

Core `05c07dddbae3a5d9ddef013ac85d2b7b717453f8` passed the full required
check: 12,557 build jobs, 197 fresh Lean regressions with registered axiom
checks, tooling, import boundaries and Mathlib style, all five exit codes 0.
The report at Core `.lake/mallein-normal-root-verified/report.json` records
238.80 seconds.

Research pins that exact public SHA; every external package record is
unchanged and its Core dependency checkout is clean. Its final report at
`.lake/mallein-normal-root-verified/report.json` records all four exits 0
(130.15 seconds): 11,264-job build, 34 independent fresh literature checks
with registered axiom audits, native 2/15-declaration result-interface checks,
and 4 tooling tests. Both new source entries and the new Core support
theorems use only propext, Classical.choice and Quot.sound. Mathematical
sources were fixed throughout final validation; only this evidence paragraph
was appended afterward. No sorry or new axiom is introduced.

This certifies the actual almost-sure root/generation identification and the
fixed-root uniform-probability integral bound, not the still-open final
numerical MRCA sum, entrance, or Lemma 3.4 lower asymptotic. Frozen
thesis/PDF, main and old preflight were not modified.


## Numerical first-normal-root weight integration

The exact siblings-only cutoff now gives a numerical bound for the actual
first-normal-root weight sum. At split generation k, the selected child has
position at least L_(k+1), and S≤exp R implies

    Σ_(i≠spine child) exp(−y_i) ≤ exp(R−L_(k+1)).

Multiplication by the conditional continuation factor exp(U) q_(k+1),
followed by the already checked first-normal/generation reindexing, gives
Σ_(k<n) exp(U−L_(k+1)+R) q_(k+1). All actual spinal families have finite
weight by the native LocalBias density support theorem; dividing by the
positive finite exponential parent weight identifies absolute family weight.
Thus the all-family mark cutoff is legitimately converted to the exact
siblings-only cutoff without adding a family-moment assumption.

Core's pointwise entry uses arbitrary countable child slots, an explicit
default slot and arbitrary real initial position. Research SpinalNumerical
reassembles the source argument independently from shared count reindexing,
sibling identities and existing biased-tree support; it does not call that
completed Core entry. Integrating on the existing whole spinal corridor
event A gives its actual probability factor P_hat(A). Finite q_j give
finiteness of the actual root-weight integral via the same bound and the
finiteness of the biased probability measure. No event/family independence,
cross moment, finite offspring or additional tail assumption is used.

The finite numeric root integral is **not yet** the full original-count
second moment. Remaining: interchange/sum the fixed-normal-root actual
conditional descendant estimates, identify P_hat(A) with an upper tube
probability q_0, assemble the finite positive second-moment envelope and
Cauchy–Schwarz ratio, then retain the entrance floor error and terminal
window in the first-moment lower bound. Full Lemma 3.4 remains open.

### Exact remaining integral-identification step

The accepted fixed-normal-root conditional estimate is written under
`State.generationPathLaw`, while the numerical root-weight envelope above
is under the canonical biased `treeKernel`. These are the same process:
`State.treeKernel_generations` and `State.pathKernel_eq_generationPathLaw`
identify the generations pushforward of the tree law with the Dirac-root
path law. The next proof must transport the entire measurable descendant
count/event integrands through that map, use countable nonnegative
integration for the fixed roots, and then apply the numerical envelope.
No new Markov construction or event/family independence is needed. The
existing actual-MRCA/first-normal-root a.e. identity identifies the count sum;
it must not be used to skip this integral-law transfer. The root weight
calculation and its actual integral are proved here; this transfer is not.

These additions are AI-assisted formalization of the cited argument and its
reusable form; no new mathematical novelty, completed human review or external
registry acceptance is claimed.

### Numerical-root checkpoint verification

Core `705e5ad2c5d53ae0533b3ac85da4eda7444a19c0` passed the final full
check with the generalized slot/initial-position statement fixed throughout:
12,559-job build, 197 fresh required Lean regressions with registered axiom
checks, 68 tooling tests, import boundaries and Mathlib style, all five
actual exits 0 (204.04 seconds). The report is
Core `.lake/mallein-spinal-numeric-final/report.json`. An earlier interim
run during API generalization is not the final evidence.

Research pins that exact public Core SHA; every external package record is
unchanged and the Core checkout is clean. Research's final report at
`.lake/mallein-spinal-numeric-final/report.json` records all four actual
exits 0 (132.44 seconds): 11,280-job build, 35 fresh independent literature
modules with registered axiom audits, two native result-interface modules
(2 principal and 15 bridge declarations), and 4 tooling tests. The literature
report explicitly includes SpinalNumerical and both new declarations. New
Core and Research entries use only propext, Classical.choice and Quot.sound.
Proof sources were fixed throughout final verification. Only documentation
was subsequently changed. No new axiom/sorry, moment or independence premise
is introduced.

Count correction: the preceding actual-MRCA and normal-root reports each
contain 34 fresh literature modules, separately from the two native modules.
Their audit counts above are corrected from 36 to 34. The present total of
37 modules likewise means 35 literature plus two native modules, not 37
fresh literature modules. All three literature reports were checked directly.

This certifies the numerical first-normal-root sum, its whole-event integral
probability factor and finite-coefficient integrability corollary. It does
not certify the full actual-count second-moment bound, probability-ratio
denominator, floor entrance, Lemma 3.4 lower asymptotic or the full article.
Frozen thesis/PDF, main, old preflight and the other split repositories were
not modified.


## Complete count-integral transfer and numerical second moment

The previous tree/path integral-identification obligation is now proved.
The full fixed-normal-root Λ(u) count is measurable from its actual ancestor
records. Native treeKernel_generations plus pathKernel_eq_generationPathLaw
transports both sides of the conditional continuation estimate to the same
canonical biased tree law. No new path law or independence premise is used.
Tonelli summation over the fixed normal roots then gives the actual descendant
integral bound in normalDescendantIntegral_le_uniformTubeBounds.

A positive spinal count term satisfies the whole corridor/family event A
by the explicit path and mark support of F. This bounds the diagonal term
by P_hat(A). The previously proved actual MRCA/normal-root identity and
countable integration put the off-diagonal counts under the numerical
root-weight bound, giving the actual original-law second moment

    E[C²] ≤ exp(V_n) P_hat(A) [1+Σ exp(V_n−L_(k+1)+R) q_(k+1)].

The unmarked scalar spine path-law pushforward identifies the whole tube
event, so P_hat(A)≤q_0; reproduction constraints are dropped only for this
upper comparison. Full-event/family independence is never assumed.
For q_j=exp(b_j), the explicit denominator

    S = exp(V_n) exp(b_0) [1+Σ exp(V_n−L_(k+1)+R) exp(b_(k+1))]

is finite and strictly positive by finite summation of real exponentials.
The public exponential-envelope theorem returns these derived properties,
the actual second-moment bound, and (E C)^2/S≤P(C!=0). In particular none
of these conclusions is inserted as an assumed moment hypothesis. The old
conditional quotient wrapper has been removed rather than retained as a
parallel source entry; general arbitrary-denominator use belongs to the
existing process-free Cauchy–Schwarz theorem. The original source argument
remains the retained many-to-one/MRCA/normal-subtree/ratio route.

This completes the finite-n numerical second-moment and ratio obligations.
It does not complete the stable-rate specialization or first-moment lower:
the suffix-envelope finite-mesh/common-threshold assembly must still be
instantiated at the original clock, and the boundary entrance must retain
p=floor(εa_n), actual [xp,yp], the global n mark cutoff and final endpoint
window. Core markedPathManyToOne and map_relativeMarkedPathCount_law already
provide the existing actual-count/joint-marked-walk ingredients; they should
be reused, not replaced by another count or probability model.
No frozen exposition/PDF, main or registry submission is modified.

### Count-integral/numerical-moment checkpoint verification

Research `.lake/mallein-count-second-moment-final/report.json` records five
actual exit-0 stages with mathematical sources fixed: full build, 35 fresh
independent literature modules and registered axiom checks, native result
interface checks (2 principal and 15 bridge declarations), Mathlib lint-style
for the changed source module, and 4 tooling tests. Total wall time was
130.76 seconds. All seven current SpinalSecondMoment declarations were
audited; the removed conditional quotient is no longer registered or called.
Only propext, Classical.choice and Quot.sound occur. The source-only
checkpoint keeps the exact Core pin
`705e5ad2c5d53ae0533b3ac85da4eda7444a19c0`; Core sources, dependency records
and its clean checkout were not modified, so the previously accepted full
Core regression remains the baseline rather than a falsely claimed rerun.
Only checklist/audit prose was revised after final verification.

The cutoff remains in the count payoff and spinal event. Neither the
original offspring kernel nor its tilted scalar/joint law is replaced by
a newly truncated reproduction law. These are AI-assisted formalizations of
the cited source route; no new mathematical novelty, completed human review
or external registration is claimed. The actual finite numerical moment and
derived ratio are proved. The marked entrance/first-moment lower, asymptotic
suffix-envelope assembly and final barrier-survival link remain source
assembly obligations; complete Lemma 3.4 is not claimed. Frozen exposition,
PDFs, main, old preflight and other split repositories remain untouched.

## Actual first moment and exact floor entrance

Core `9708e3f5e53203e48e80f14a42332aea47eea76d` adds the general
`Additive.lintegral_relativeMarkedPathCount` in the existing marked-count
observation owner. For arbitrary countable slots, measurable raw marks,
potential φ, initial position x and measurable nonnegative payoff F,
boundary normalization gives

    E[C_F] = E_joint[exp(Σ X_j) F(finitePrefix(x,X),B)].

The proof uses the existing complete count pushforward and
markedPathManyToOne, with boundary normalization supplying a.e. finite
realized family weight. There is no additional moment, finite family,
injective mark projection or independent mark/displacement premise.
The actual count and the original joint law are unchanged. No new law or
compatibility interface is introduced.

`SpinalFirstMoment.lean` independently extracts the endpoint lower weight
from this general identity and proves the deterministic-prefix Markov step
of Mallein v2 Lemma 3.4, p.10. The same native killed marked-step kernel is
used on the prefix and suffix. Chapman–Kolmogorov, the IID box probability
and explicit path containment give

    P(tube through p+r, terminal target)
      >= ν{X in [−y,−x], B<=A}^p * q,

where q bounds the actual same-law suffix endpoint probability uniformly
on [−(y+drift)p,−(x+drift)p]. One global mark threshold is used in both
parts. No strong Markov or event/family independence is assumed.

For p=floor(εa), the checked bounds εa/2<=p<=εa (when εa>=2) give a
fixed scaled compact enclosure of that exact drifted interval, with explicit
conditions on drift and width. These conditions are finite-n geometry,
not new stable-law hypotheses; drift=θa_n/n tends to zero under the source
scale, while the small entrance parameter is chosen before n tends to
infinity. For positive box mass r the actual prefix mass r^p is positive
and log(r^p)/a_n tends to ε log r by Mathlib's floor ratio limit.
The combined theorem is an inequality for the same actual original-tree
marked count, not a new count or an assumed first-moment estimate.

Source details retained or repaired locally:

* the original, unreflected prefix endpoint lies in [xp,yp], not pointwise
  [xεa_n,yεa_n]; the reflected version and proved compact enclosure retain
  the floor error;
* the final window used to extract exp(endpoint) is kept in the suffix
  event, although the subsequent Markov display on source p.10 omits it;
* exact sibling cutoff log S<=R is represented as B<=log(1+exp R), as
  established in the prior cutoff audit; B and log S are not equated;
* no threshold is changed from the original global n to n−p.

This proves the finite-n first-moment/entrance product. The source lower
asymptotic is not yet closed. The remaining steps are: derive a positive
entrance box from the two-sided stable-attraction assumptions; instantiate
the uniform marked endpoint lower rate for the remaining horizon with the
same global cutoff; build the common finite suffix-upper mesh; take the
finite-sum logarithmic rate and identify count positivity with the actual
barrier-survival event. The public finite-product theorem states its
uniform actual suffix-probability bound explicitly; that input is not
claimed to follow merely from compilation. The next proof can use the
existing arbitrary-length marked horizontal endpoint bounds and finite
moving-cell kernel product, with fixed cells chosen before n tends to
infinity. It must not substitute a fixed-n moving-corridor rate directly
at n−floor(εa_n) while changing the original scale or cutoff.

These are AI-assisted formalizations of the cited source route, without
claims of new mathematical novelty, completed human review or external
registration. Frozen thesis/PDFs, main, old preflight and the other split
repositories are not modified.

### First-moment/entrance checkpoint verification

Core `.lake/mallein-first-moment-final/report.json` records all five actual
exit codes 0 (210.36 seconds): 12,559-job full build, 197 fresh required
regressions and registered axiom audits, 68 tooling tests, import boundaries
and Mathlib style. The general first-moment declaration is registered in
SpinalWeightTail and its public source was fixed throughout that run.
The verified Core commit is `9708e3f5e53203e48e80f14a42332aea47eea76d`.

Research pins that public SHA; the dependency checkout is clean, and the
only changed package record is BranchingProcess. Research's corresponding
`.lake/mallein-first-moment-final/report.json` has all five actual exits 0
(139.77 seconds): full build, 36 fresh independent literature modules with
registered axiom audits, native interface checks (2 principal and 15 bridge
declarations), Mathlib style for SpinalFirstMoment and 4 tooling tests.
All six new source declarations pass their exact axiom inventories with
only propext, Classical.choice and Quot.sound. Proof sources and the Core
pin were fixed throughout final verification; only this verification prose
was added afterward. `git diff --check` passes. No sorry/new axiom or
assumed stable-asymptotic conclusion is introduced. This evidence certifies
the stated finite-n estimates, not completion of Lemma 3.4 or the article.

## 2026-12-04: actual original-clock Lemma 3.4 lower bound

### Generic Core dependencies and single ownership

Core `1b178a0be080f62e2cd7ee2cf4ed568ccb2b9d6f` supplies two small
support results: zero-centered attraction to a limit charging the negative
half-line forces the increment law to charge that half-line; any joint law
with such mass has a negative displacement box and a bounded mark with
positive mass. Neither requires moments, stable attraction, independence of
coordinates or a probability normalization in the second assertion.

The existing continuous-corridor partition and marked lower-rate proof are
generalized in place to an arbitrary interior terminal center and actual
horizon H_n, retaining amplitude a_n and cutoff threshold_n. The old midpoint,
H_n=n result is derived from this theorem, not a second implementation.
This avoids replacing the original global mark cutoff by one indexed by H_n.

### Original source hypotheses and entrance

The Research statement retains arbitrary measurable original marks, their
probability law, exponential normalization, zero-centered scalar attraction
to an alpha-stable limit with 0<cdf(0)<1, and original weighted (1.9).
No finite family, nonempty-offspring, finite raw variance, cross weight,
extra positive-box premise or mark/increment independence is introduced.
Strict stability and the clock regular variation follow from attraction.

`SpinalFirstMoment.exists_entrance_box_of_stable_attraction` derives an actual
joint box of mass r>0. `ReproductiveTail.marked_cutoff_of_weighted_family_tail`
rewrites the original weighted tail under the actual joint spinal law and
uses the derived clock ratio kappa(a)/kappa(delta*a) to obtain, for every
delta>0, kappa(a_n) P_hat(B>log(1+exp(delta*a_n)))→0. This is the exact
siblings cutoff already identified by 1+S=exp(B), not an equality of B and
log S.

The entrance remains p_n=floor(epsilon*a_n) with actual reflected endpoint
interval [-y*p_n,-x*p_n], subsequently enclosed in a fixed scaled compact
interval by the existing floor estimates. The original-clock critical
balance a_n*kappa(a_n)/n→1 gives a_n/n→0 and p_n/n→0. The prefix cost is
p_n log r/a_n→epsilon log r. Its endpoint restriction is not discarded.

### Actual suffix estimates and moment assembly

`SpinalSuffix.exists_remaining_endpoint_lower` uses the single Core endpoint
proof on H_n=n-p_n. An inset linear tube and the exact difference between
(p_n+k)/n and k/(n-p_n) yield a lower bound uniform over the actual compact
entrance interval and retaining the final window [-epsilon*a_n,0]. The
amplitude and all-family mark cutoff remain indexed by original n.

`SpinalSuffix.eventually_uniform_suffix_upper` fixes a finite time mesh before
taking n→infinity. A finite intersection gives one threshold for every mesh
point. Preceding cuts and a bounded mesh gap give the upper bound for all
H<=n and all initial positions. There is no substitution of a varying mesh
in a fixed-parameter eventual assertion.

Write K=-d*C*2^alpha>0 for the clock/escape tuple supplied by the original
attraction theorem, and c=K*width^(-alpha). For theta>=c and delta>0 the
actual existing marked state-tree count C_n has, for any eta>0,

    E[C_n^2] <= exp((2*theta+width+delta-2*c+eta)*a_n)

ultimately. This uses the already proved actual MRCA integral and native
finite summation. The n prefactor has zero logarithmic cost by the native
truncated-moment critical-balance theorem, not a new regular-variation or
moment input. Explicit entrance/inset parameter choice also proves

    E[C_n] >= exp(q*a_n)  for every q<theta-c, ultimately.

Both are actual moments under the original state-tree law. They are not
assumed envelopes for a replacement count.

### Physical event and final quantitative statement

`BarrierLower.eventually_measure_survival_ge_exp_of_critical_scale` combines
the two moments by native Cauchy–Schwarz. The exponential second-moment
envelope is finite and strictly positive, supplying all denominator side
conditions. `map_stateTree_law` transports count positivity to the physical
raw BRW; dropping the lower tube, mark and terminal restrictions includes it
in the original event of a path surviving below theta*a_n*j/n.

For theta>0, let r0=(K/theta)^(1/alpha). Choosing width=r0+epsilon/4 and
delta=eta=epsilon/8 ensures c<=theta. With q=theta-c-eta, the probability
ratio exponent is -width-delta-3*eta >= -r0-epsilon. Thus for every
positive epsilon,

    P(original surviving path below theta*a_n*j/n)
      >= exp(-((K/theta)^(1/alpha)+epsilon)*a_n), ultimately.

This closes the quantitative **original-increment-clock** Lemma 3.4 lower,
including the derived positive box, original weighted tail, floor entrance,
global truncation, terminal window, actual moments and physical event.
It does not identify K with a differently printed limiting-law convention.
The source norming/inverse calibration remains the independent issue recorded
above; Theorem 3.1/Remark 3.2 and section 4 remain unclosed. The next step is
to combine the existing raw upper and this lower using one common clock and
escape tuple, rather than repeat either moment proof.

### Verification

Core full verification on the committed source tree: all five stages exit
0 (tooling, build, 198 required fresh Lean regressions with named axiom
audits, import boundaries and Mathlib style). Core report:
`.lake/mallein-suffix-window-final/report.json`. Research pins that exact
public Core revision; other dependency records are unchanged. Research
full verification is recorded below after completion. Frozen thesis/PDF,
main, old preflight and other split repositories are not modified.

Research final verification `.lake/mallein-barrier-lower-final/report.json`: full build (11,310 jobs), all 39 fresh source-proof modules with 95 registered declaration axiom audits, native result-interface checks, changed-module Mathlib style and four literature-tooling tests each exit 0. Only standard propext/Classical.choice/Quot.sound are permitted. No sorry or new axiom is introduced.

## 2026-12-04: common-clock quantitative Theorem 3.1 assembly

`BarrierBounds.exists_eventually_survival_bounds` now derives both sides
under one tuple (d,P,C) supplied by the actual lower theorem. For K=-d*C*2^alpha,
positive theta and any a_n→infinity with a_n*kappa_X(a_n)/n→1, there is
w>0 satisfying theta=K*w^(-alpha)-w/(alpha+1), and for every epsilon>0,
ultimately at one common threshold,

    exp(-((K/theta)^(1/alpha)+epsilon)*a_n)
      <= P(original physical survival below theta*a_n*j/n)
      <= exp((-w+epsilon)*a_n).

The positive root is not a hypothesis: the native intermediate-value theorem
is applied to f(w)=(theta+w/(alpha+1))*w^alpha on [0,R], where
R=((K+1)/theta)^(1/alpha), f(0)=0<K<f(R). This has exactly the source
shrinking-width equation. The source upper/lower proofs are called directly;
no probability, moment, kernel or root implementation is copied.

This is a quantitative form of the two raw-clock bounds in v2 Theorem 3.1,
not an assertion that the printed norming convention has been identified.
The lower exponential bound also supplies eventual strictly positive survival
mass if a subsequent logarithmic formulation needs it. The source Remark 3.2
still requires the regular-varying time/scale substitution and the large-theta
root asymptotic. That and the independent printed-clock calibration remain
explicit obligations before reproducing the source's exact notation. Section 4
selection/diameter/speed and a stable restart strengthening are not proved by
this checkpoint. No frozen thesis/PDF or other repository is edited.

**Hypothesis calibration boundary:** the displayed weighted reproductive-tail
hypothesis in BarrierLower/BarrierBounds has the original weighted-integral
structure with prefactor kappa_X(R). The literal printed (1.9) instead uses
R^alpha/L*(R) under its printed convention. Implication/equivalence between
those prefactors is part of the unresolved normalization bridge; it is not an
extra proved consequence of this checkpoint. Consequently these statements
are not claimed as the literal source theorem under its uncalibrated printed
hypotheses. Both the scale and the tail-prefactor transfer must be checked
before claiming that reproduction complete.

Final two-sided-bound verification: `.lake/mallein-barrier-bounds-final/report.json` records build (11,312 jobs), 40 fresh source modules with 96 registered declaration axiom audits, native result-interface checks, changed-module Mathlib style and four tooling tests, all exit 0. Proof files were fixed during verification; only this factual documentation was appended afterward. Core remains the same verified public `1b178a0be080f62e2cd7ee2cf4ed568ccb2b9d6f`.

## 2026-12-04: Remark 3.2 scale steps and §4 parameter audit

### Proved deterministic steps, not an assumed inverse asymptotic

Core `736011a6f6cffd2a0b92801e8a977c18b170ab8e` adds the general theorem
`Asymptotics.tendsto_powerBalance_root`: for any filter, positive alpha,beta,
A>=0 and eventually positive w, theta→infinity and

    theta*w^alpha + A*w^beta = K

imply w→0 and theta^(1/alpha)*w→K^(1/alpha). No continuous root choice,
ordering of exponents or positivity premise on K is required. The source
root equation is the instance beta=alpha+1, A=1/(alpha+1).

`StableScaleTime.tendsto_scale_div_of_criticalClock_ratio` reuses the existing
sequential regular-variation inversion of the monotone truncated second
moment V. Since x*kappa_X(x)=x^3/V(x) and V has index 2-alpha, a ratio r>0
of critical clocks yields a ratio r^(1/(alpha+1)) of spatial scales. Neither
monotonicity of kappa_X nor regular variation of a chosen sequence is added.
Local finiteness of the measure, slow variation and 0<alpha<=2 are explicit.

Research `RemarkScale.critical_time_scale_ratio` derives the clock-value
ratio from the actual two critical balances and H_n/n→t>0, rather than
assuming the desired inverse limit. It gives

    a_(H_n)/a_n → t^(1/(alpha+1)),

including H_n=floor(t*n) by the existing floor-time lemma.
`inverse_width_asymptotic` gives the other deterministic step in Remark 3.2.
These are necessary ingredients for (3.5)–(3.6), not a claim that the actual
changed-barrier events and the double h/n probability limits are assembled.
That source probability assembly remains the next precise obligation.

### Printed (1.6), (1.7), and genuine clock compatibility

The official journal PDF (2017, Teor. Veroyatnost. i Primenen. 62(2),
pp.365–392, p.367, DOI:10.4213/tvp5117), checked on 2026-12-04, still prints
Y in (1.6) and the infimum over all positive exact solutions in (1.7), as
does arXiv v2. It is not an extraction error confined to the preprint.
Primary journal PDF:
https://www.mathnet.ru/links/e5241b72f8ee5b6cf72b3064b1765038/tvp5117.pdf .
Author-hosted revision dated 2015-09-15:
https://www.math.univ-toulouse.fr/~bmallein/publications/brwalphaspine.pdf .

The formal audit theorem `gaussian_unit_clock_forces_unit_variance` uses
native attraction compatibility: attraction to N(0,v), v>0, gives
kappa_X(B_n)/n→1/v. Thus also asserting unit raw clock forces v=1.
This is a proved obstruction to silently resetting the clock while keeping
an arbitrary Gaussian limit. It is not, by itself, a complete BRW counterexample
to the literal theorem or a proof that every possible normalization repair fails.

A valid calibrated pair already exists in Core: the normalization-rescaling
compatibility theorem rescales the limiting stable law together with its
norming sequence. If a separately specified source clock kappa_s satisfies
kappa_s/kappa_X→r>0, raw rates convert with factor r*d; the literal coefficient
for the unscaled limit requires r*d=1. The weighted-tail zero limits transfer
under positive finite comparable clock factors (native Theta/limit tools).
Neither the printed-Y definition nor slow variation alone supplies this
comparison. We do not replace Y by X, select a large inverse branch, or alter
the source tail condition and then call that an established equivalent
formulation. The small exact-root issue and literal source calibration remain
open as recorded above. No frozen exposition is edited.

### Lemma 4.7: separate slope and polynomial slack

Research `RemarkScale.polynomial_slack` proves the required choice from the
source root equation. For fixed 0<d<1, the normalized coefficient tends to

    L=(1-d)^(-1/alpha)>1.

One may choose eta=(L-1)/4, so 0<2*eta<L-1 and the coefficient is ultimately
above 1+2*eta. This lets a fixed sufficiently large block parameter provide
N^(-1-2*eta), and a time horizon floor(N^eta) gives O(N^(-eta)) after the
source N*time union bound. The physical barrier and bounded-step event
comparisons still need to be connected; no completed Lemma 4.7 is claimed.
This is a repair to the intermediate parameter inference, not a verbatim
reproduction of its same-epsilon choice. A checked example alpha=1,d=1/4
gives L=4/3<3/2=1+2*d, illustrating why that limiting argument cannot establish
the same-slack assertion. It is not a counterexample to every possible
version of the final N-BRW probability statement.

The expectation step can use source (2.4) directly:

    E[Z^+] <= integral_0^infinity min(1,N*exp(-y)) dy = log N+1,

for N>=1. This estimate has no time prefactor or new moment hypothesis;
its actual-endpoint instantiation and speed argument remain to be formalized.

### Lemma 4.8: growth time and vertical margin

Let q_N=floor(gamma*log N), m_N~lambda*T_N,
T_N=log N*kappa_s(log N), nu_N=C_*/kappa_s(log N).
The source forced growth after the surviving path costs at most R*q_N in
height. To remain above the steeper line, the explicit required inequality is

    R*q_N <= epsilon*nu_N*m_N + (1+2*epsilon)*nu_N*q_N.

After division by log N its two sides tend to R*gamma and epsilon*C_*lambda.
The strict margin R*gamma<epsilon*C_*lambda makes the comparison valid
ultimately. Merely observing q_N/T_N→0 does not prove it. Choosing a large
fixed lambda suffices for this source construction; the stated arbitrary
lambda>0 claim does not follow from these estimates without further argument.
There is also the difference between m_N and m_N+q_N. A reserved time margin
must be included when returning to a specified final horizon. We record a
proof gap for that general assertion, not an unproved claim that the lemma
itself is false. No alternate growth construction is silently substituted.

### §4.4: the actual failure event and a sufficient second-moment budget

For T=min(m,tau), {T=m} includes successful entrance tau=m. Use
A={tau>m}; on its complement tau<=m and the successful endpoint estimate
holds, including tau=m. The Lemma 4.8 all-times failure probability controls
A, not the larger event {T=m}. This distinction must be reflected in the
future renewal construction.

For M the original one-step maximal displacement, native Cauchy–Schwarz
and the L2 triangle inequality give the sufficient failure estimate

    |E[sum_(k<=m) min_(j<=N) M_(k,j) * 1_A]|
      <= m*sqrt(N*E[M^2])*sqrt(P(A)).

Indeed each minimum has square at most the sum of the N squared values;
the triangle inequality costs m. No independence or centering is needed for
this bound. The stronger printed sqrt(N*m) budget is not assumed. Exponentially
small P(A) suffices despite the weaker polynomial prefactor. This estimate's
actual selected-process coupling/renewal instance is still an implementation
obligation; the audit alone does not certify that theorem.

### Verification

Core full report `.lake/mallein-remark-scale-final/report.json`: all five
stages exit 0, 12,563 build jobs, 199 fresh required Lean regressions with
named axiom audits, 68 tooling tests, import boundaries and Mathlib style.
Research pins that exact public Core SHA; other dependency records are
unchanged. Research final verification is recorded below after completion.
Frozen thesis/PDF, main and other split repositories remain untouched.

### A direct analytical obstruction to the literal exact-root infimum

This is a source audit argument, not yet a new Lean counterexample declaration.
Take X=Y standard Gaussian (alpha=2), so ordinary zero-centered attraction is
uncontroversial (sums divided by sqrt(n) have the same standard Gaussian law).
Let phi be its positive continuous density, c=phi(0),
V(x)=integral_(-x)^x y^2*phi(y)dy and kappa(x)=x^2/V(x). For 0<x<=1,

    0<V(x)<=2*c*x^3/3,   kappa(x)>=3/(2*c*x).

Thus kappa is continuous on (0,1], kappa(x)→infinity as x decreases to zero,
and kappa(1)<infinity. For every integer n>kappa(1), the intermediate-value
theorem gives a root of kappa(x)=n in (0,1). The nonempty exact-root set is
bounded below by zero, so its infimum, the literal printed b_n, lies in [0,1].
It cannot tend to infinity and hence cannot normalize nondegenerate Gaussian
sums to the asserted limit. This example satisfies the stable-limit and
two-sided-sign conditions; it is not the previously disallowed use of an
unrelated nonstable limit. It refutes the printed universal normalization
claim, not by itself the full N-BRW theorem after a suitable normalization repair.

Consequently selecting an asymptotic large inverse is a necessary repair to
that formula, not a proved equivalence with its literal all-positive-root
infimum. Replacing the variable Y by X in (1.6) alone does not repair this
small-root problem: X=Y in the example. Core's actual attraction/asymptotic
clock formulation avoids the defect without silently asserting that literal
(1.7) has been reproduced. The additional Y/X and limiting-law calibration
questions remain distinguished from this specific exact-root obstruction.

### Why arbitrary lambda is not supplied by the displayed growth argument

There is a useful quantitative check on the preceding vertical-margin audit.
By normalization, if m_R=E[# {ell>=-R}], then

    m_R <= exp(R)*E[sum exp(ell)] = exp(R),

so log(m_R)<=R. For a fixed gamma, a uniform positive probability of having
more than N descendants at floor(gamma*log N) generations requires
 gamma*log(m_R)>=1: otherwise Markov's inequality bounds that probability
by N^(gamma*log(m_R)-1), which tends to zero. Thus R*gamma>=1 for this
particular forced-growth argument. The vertical margin epsilon*C_*lambda
cannot be made arbitrarily small while keeping that argument unchanged.
This confirms the distinction between a sufficiently large fixed lambda
(which suffices for the later speed proof) and the unproved arbitrary-lambda
source assertion. It does not rule out a different proof of that assertion.

The Gaussian increment example can also be realized by a nonempty normalized
BRW, so it need not be dismissed as an incompatible reproduction model.
Let the number K of children be 1 or 2, independently of their displacements,
with P(K=2)=exp(1/2)-1, and let each original displacement be N(-1,1).
Then E[K]=exp(1/2)>1, K>=1, and

    E[sum exp(ell)] = exp(1/2)*exp(-1+1/2)=1.

Exponential tilting of N(-1,1) has law N(0,1), so the actual spinal
increment X has precisely the standard Gaussian law Y used above. There are
at most two children and all Gaussian exponential-polynomial moments are
finite; in particular the maximal original displacement has finite second
moment and the squared relative spinal log weight is integrable. The latter
implies the quadratic weighted-tail condition, while the Gaussian printed
prefactor is asymptotic to x^2. Thus the nonempty/supercritical, normalization,
stable-sign and stated moment/tail requirements are compatible with this
example under the ordinary attraction meaning. The obstruction is specifically
the claimed exact-root normalizer equivalence, not failure of those model
requirements. This realization is also an analytical audit, not yet a new
formalized example or a counterexample to the correctly normalized speed law.

Research final report `.lake/mallein-remark-scale-final/report.json`: full build (11,314 jobs), 41 fresh source modules with 100 registered declaration axiom audits, native result-interface checks, changed-module Mathlib style and four tooling tests all exit 0. Only the standard reviewed axioms are used. Proofs were fixed during final verification; this factual record and analytical source audit are documentation, not additional Lean-verified claims.

## 2026-12-04: actual probability assembly for raw-clock Remark 3.2

`BarrierTimeChange.exists_eventually_largeTime_survival_bounds` now closes
the actual-BRW large-time probability step. The hypotheses are the original
raw marked offspring probability law, exponential normalization, zero-center
attraction of the actual tilted increment law to a two-sided alpha-stable
limit, and the explicitly increment-clock weighted tail. No positive-box,
variance, cross moment, finite-family, norming-ratio or probability-envelope
hypothesis is added. All 0<alpha<=2 are covered by the existing attraction API.

It returns one common tuple d>0,P,C with the actual clock/escape properties;
write K=-d*C*2^alpha>0. For every s>0 and epsilon>0 there is h0>0 such that
for every fixed h>h0, every a_n→infinity with a_n*kappa_X(a_n)/n→1, and
every integer H_n with H_n/n→h, eventually

    exp((-(K/s)^(1/alpha)-epsilon)*a_n)
      <= P(original BRW path up to H_n stays below (s*a_n/n)*j)
      <= exp((-(K/s)^(1/alpha)+epsilon)*a_n).

The h0 choice is independent of the sequence a and the integer horizon
approximation; the eventual n threshold may depend on these objects and h.
This is the quantified original-clock form of source (3.6), including the
original terminal generation. Taking s=K gives exponent -1. Taking s=(1-d)K
or s=(1+d)K gives the distinct exponents needed by §4. The no-atoms and extra
centering issues at index one are not reintroduced. H_n=floor(h*n) is a
special case of the already proved general horizon-ratio hypothesis.

### Proof correspondence and finite parameters

The existing source Lemma 3.3 upper and Lemma 3.4 lower are used under the
same d,P,C, with the original physical offspringFieldLaw and its actual
hasPathHistoryIn event. No replacement scalar event, tree law or new coupling
is defined. The critical-scale ratio gives b=h^(1/(alpha+1)); the effective
slope at generation H_n tends to s*h/b. Strict fixed slopes lo<s*h/b<up
therefore sandwich the actual event. This step is proved as set inclusion
for all ancestral indices j, rather than treating close slopes as equal.

Both original estimates are evaluated at H_n by an actual composition with
H_n→infinity. Exponent products a_(H_n)/a_n are then bounded at one common
threshold, retaining the integer rounding and all root-to-terminal constraints.

Here is the explicit choice on the same source critical-width curve. Set
r=(K/s)^(1/alpha), e=min(epsilon,r), gamma=r-e/2 and L=r+e/2. For b as above,

    w=gamma/b,
    lo=K*(L/b)^(-alpha),
    up=K*w^(-alpha)-w/(alpha+1).

The upper curve is exactly the same shrinking-width root equation used in
Lemma 3.3. Since D=K/gamma^alpha-s>0, one may take

    h0=gamma/((alpha+1)*D)+1.

Then lo<s*h/b<up, the lower normalized cost is
b*(K/lo)^(1/alpha)=L, and the upper normalized width is b*w=gamma.
Applying the source estimates with an arbitrarily small inner error and
reserving the remaining e/2 for the a_(H_n)/a_n comparison gives the displayed
bounds. This is an explicit parameter choice in the original upper/lower
curve argument, not an alternate probabilistic proof. It removes the need
to assert continuity of an unspecified inverse/root selection.

This source module proves the actual probability assembly, rather than only
the deterministic scale lemmas from the preceding checkpoint. It does not
separately expose the exact finite-theta coefficient in printed (3.5), and
it does not declare literal (1.6)/(1.7) or its tail-prefactor calibration fixed.
The correctness boundaries of the exact-root formula and printed Y/X pair
remain those audited above.

### §4 continuation boundary

The new theorem provides actual ordinary-BRW block probabilities for slopes
on either side of K. The next selected-process step must still identify the
actual raw N-selection law, use the existing causal population comparison,
and perform the N*generation candidate union bound. The corrected independent
slope/polynomial slack of Lemma 4.7 remains required. The countably indexed
raw offspring and locally sorted StepLaw already share their actual trajectory
law in Core; no new tree-address permutation is needed.

Fixed-N speed exists in the Core under normalization, nonempty offspring,
supercriticality and leftmost positive first moment; it does not require a
finite spinal variance. The source (1.10) gives the needed physical first
moment after reflection. However, an independent source §4.4 reproduction
must still follow its Kingman/diameter and initial-cloud comparison, or clearly
state which primitive Core results are shared. Calling a completed finite-
variance logarithmic speed theorem would neither reproduce that proof nor
cover all stable indices. This checkpoint does not make that substitution.

A further deterministic obligation for capacity-indexed §4 rates is choosing
an actual asymptotic large inverse of x*kappa_X(x), or giving a direct
arbitrary-spatial-scale version. The above theorem takes any genuinely
critical sequence and proves its probability statement; no existence of the
literal exact-root infimum is assumed or certified. That inverse-existence
bridge, capacity-clock reindexing, fixed-N source reproduction and selected
speed assembly remain explicit implementation tasks, not additional model
hypotheses inserted to claim completion.

Verification of the critical-sequence-relative actual probability checkpoint: `.lake/mallein-barrier-timechange-final/report.json` records build (11,316 jobs), 42 fresh source modules with 101 registered declaration axiom audits, native result checks, changed-module Mathlib style and four tooling tests all exit 0. An initial style pass exposed a pre-existing line break before a semicolon in RemarkScale; it was corrected, freshly compiled and the full final run passed. Proofs were fixed during final verification.

## 2026-12-04: constructed critical scales and capacity-clock probabilities

### Core large-inverse construction, with no duplicate inverse interface

Verified public Core `4ab1ebd6b0cfab08816720a6368b5cf36e3f20f1` now supplies
`Asymptotics.tendsto_apply_inverseScale_floor_div`. If a real sequence f_k
tends to infinity and f_(k+1)/f_k→1, the existing integer inverse gives

    g_n=inverseScale (k ↦ floor(f_k)) (n+1),
    g_n→infinity,  f_(g_n)/n→1.

There is no new inverse definition, monotonicity premise or exact-root
assumption. Native first-threshold bounds give f_(g_n)>=n and
f_(g_n-1)<n; adjacent-ratio convergence bounds the overshoot. The integer
rounding is retained, and the inverse divergence reuses its existing proof.

`StableScaleTime.exists_criticalScale_of_stableSlowVariation` applies this
to f_k=k*kappa_X(k). Compact-uniform regular variation of the monotone
truncated second moment V, and Mathlib's uniform-limit composition theorem,
give V(k+1)/V(k)→1. The identity k*kappa_X(k)=k^3/V(k) yields the adjacent
ratio. The resulting real sequence a_n=g_n satisfies a_n→infinity and
 a_n*kappa_X(a_n)/n→1. No critical sequence is assumed as extra model input.

The divergence theorem for kappa_X is weakened in place from finite to
locally finite measures; its proof already uses only local truncated moments,
regular variation and monotonicity of V. The existence theorem has the same
local finiteness, slow variation and 0<alpha<=2 hypotheses. Stable attraction
supplies them in the probabilistic application. No extra increment moment,
monotone-clock or regular-variation assumption on a chosen sequence is added.

Core `.lake/mallein-critical-inverse-final/report.json` records all five stages
exit 0: 12,565 build jobs, all 199 fresh required tests with named axiom audits,
68 tooling tests, import boundaries and Mathlib style. The full run also
checks downstream callers of the weakened measure hypothesis.

### One actual probability proof generalized in place

`BarrierTimeChange.exists_eventually_largeTime_survival_bounds` is generalized
in place; the earlier critical-sequence-specific proof is not retained as a
parallel implementation. Its common clock/escape tuple still comes from the
same original attraction and weighted tail. For every s,error>0 there is
h0>0 such that every fixed h>h0, arbitrary L_n→infinity, deterministic slopes
v_n with v_n*kappa_X(L_n)→s, and integer H_n with
 H_n/(L_n*kappa_X(L_n))→h have the actual probability bounds

    exp((-(K/s)^(1/alpha)-error)*L_n)
      <= P(original BRW survives up to H_n below v_n*j)
      <= exp((-(K/s)^(1/alpha)+error)*L_n),
    K=-d*C*2^alpha>0.

The auxiliary critical sequence is now constructed inside the proof. Its
values at H_n are compared directly with L_n by the existing critical-clock
inversion. Thus there is no index-collision interpolation, inserted process,
new probability space or approximation of the physical tree law. The same
private slope/event inclusion and exponent comparison are generalized to
separate the internal critical sequence from the actual outer spatial scale.

The preceding original-clock Remark 3.2 form follows by setting L_n=a_n,
v_n=s*a_n/n and H_n/n→h: critical balance gives both changed-clock limits.
Hence the actual probability assembly is no longer conditional on an
unconstructed critical-scale witness. This does not identify that witness
with the defective literal exact-root infimum, nor identify printed Y/X
norming and tail factors.

### Actual ordinary-BRW input for §4 at the capacity logarithm

`BarrierCapacity.exists_eventually_capacityClock_survival_bounds` uses only
the preceding general result, logarithmic divergence, native floor-length
ratios and exp/log identities. At L_N=log N it retains exactly

    m_N=floor(h*log N*kappa_X(log N)),
    v_N=s/kappa_X(log N),
    N^(-(K/s)^(1/alpha)-error) <= rho(m_N,v_N)
      <= N^(-(K/s)^(1/alpha)+error),

for each sufficiently large fixed h. This is an actual single-root BRW
probability under the original offspringFieldLaw, not a supplied envelope or
a spinal-walk event. It has no supplied inverse, finite original variance,
finite cross moment or finite-family assumption. The reflection convention
is the library's left-side upper barrier, corresponding to the source's
right-side lower barrier.

For 0<d<1, s=(1-d)K gives r=(1-d)^(-1/alpha)>1. Choose
eta=(r-1)/4 and error=2*eta; the proved upper becomes N^(-1-2*eta).
This is the actual ordinary-BRW bound needed by the corrected Lemma 4.7
union argument, with a separate polynomial horizon exponent eta. The
same-epsilon source inference is not revived. For s=(1+d)K, r<1;
choosing error=(1-r)/2 gives the lower N^(-1+(1-r)/2), supplying a
positive polynomial amplification margin for §4.4. No weaker or stronger
selected-process conclusion is claimed by this one-root calculation.

### Remaining selected-process work

The N-selection candidate union/coupling, bounded-step path lemma and its
actual conditional fresh descendants still have to be connected to this
ordinary-BRW input. The source fixed-N Kingman/L1 proof and the selected-speed
asymptotic are not completed by these probability bounds. The forced-growth
vertical margin, arbitrary-lambda claim and genuine failure event {tau>m}
remain exactly the independent §4.8/§4.4 audit items above. The required
L2 failure budget is m*sqrt(N E[M^2]), not an assumed sqrt(Nm) estimate.
The printed-clock/tail-factor problem remains separately recorded; no
unproved equivalence has been used to close it.

No frozen thesis/PDF, main or other split repository is modified. Research
pins the exact public Core revision above. Final Research validation follows.

Additional fixed-N signature check: the full-capacity public entry
`Frontier.AsymptoticSpeed.selectedPopulationEndpointTrajectory_ae_hasAsymptoticSpeed_and_L1_of_stepLaw`
requires N>0, the actual StepLaw, normalization, nonempty offspring and
HasLeftmostFirstMoment, and returns a common speed for every deterministic
full initial cloud. It does **not** require supercriticality, a spinal
variance or a reproductive-tail condition. Supercriticality appears in the
separate small-initial-population capacity-hit route, not that full-capacity
entry. The native Kingman L1 primitive is
`repairedInfiniteSelection_tendsto_constant_L1_of_leftmostMoment`; the actual
trajectory-law and initial-cloud transport must be retained when using it.
This signature audit is not yet an independent source Lemma 4.4 proof.

For the later upper expectation calculation, once Z is the actual integrable
selected endpoint and A={Z>=-a} with a>=0, the exact pointwise inequality is

    Z <= -a + a*1_A + Z^+,
    E[Z] <= -a*(1-P(A)) + E[Z^+].

The source (2.4) estimate E[Z^+]<=log N+1 then controls the expectation at a
polynomial horizon without a new moment bound. The a*P(A) correction is
retained. Its endpoint/selected-process instantiation remains part of the
§4 proof work; this audit does not substitute an unproved event probability.

Final spatial/capacity verification `.lake/mallein-spatial-capacity-final/report.json`: normal pinned-Core build (11,320 jobs), all 43 fresh source modules with 102 registered declaration axiom audits, native result-interface checks, changed-module Mathlib style and four tooling tests each exit 0. It uses exactly public Core `4ab1ebd6b0cfab08816720a6368b5cf36e3f20f1` without development LEAN_PATH overrides. Temporary development compiles were not counted as final evidence. Proofs were fixed during verification; only factual documentation was appended afterward.


## §4 adaptive candidates and deterministic windows (2026-12-04)

The actual selected process is `RootIndexed.selectedPopulationTotalized`:
all surviving children are considered before the first N are selected. Its
past measurability, exact generation and capacity bound are reused. No
first-N-slot restriction on an unordered raw offspring law is substituted.
`SelectedTrials.measure_candidate_trials_le` proves, for every measurable
ordinary subtree event A and T starting generations,

    P(∃k<T, ∃p∈selectedPopulation(k), subtree(p)∈A) ≤ T N P(A).

It includes empty/non-full initial populations and infinite candidate child
families. The pointwise sorting fallback is harmless for this bound; identifying
it with a lawful physical N-BRW still uses the existing a.e. admissible-domain
law results. Its proof applies fresh-subtree factorization at each fixed
address and sums indicators, then takes a finite union over k. It does not
assume independence of overlapping trials or of different starting generations.
The shared Core input is the stronger finite-population bound P(A)E[#S],
with random cardinality and an a.e. depth-at-least-observation condition.

The deterministic Lemma 4.6 is proved in Core as
`Process.Path.exists_window_above_slope`, by the original failed-window
induction. Failure of a non-strict above-line window is strict and therefore
has positive length. This repairs only the printed proof's zero-step ambiguity;
it changes neither the strategy nor the conclusion. The finite-prefix version
allows v=K and arbitrary x(0), with endpoint excess x(n)-x(0).

These steps do not yet prove Lemma 4.7. Core also derives actual selected
ancestor membership from the existing deterministic population theorem, with
no new ancestry recursion. Remaining: express the positions along these
ancestors as the shifted ordinary subtree event, control any large step by the
one-generation boundary weight bound, and combine the deterministic window
with the ordinary-BRW polynomial estimate using separate d and eta. In the
left-selection mirror, the source right-speed upper bound is a lower bound
on left speed. The full-capacity Kingman/L1 primitive previously audited is
reused, not the finite-variance log-squared correction theorem. Forced-growth,
restart failure {tau>m}, and printed-clock calibration remain independent
open obligations. No additional offspring moment is introduced here.

The weak-assumption review removes measurable-space and measurable-singleton
assumptions on addresses from the general finite-population union theorem:
Mathlib's Finset measurable structure is generated by membership coordinates,
and countability already makes its singleton sets measurable. The selected
process application keeps only the address measurable-space input explicitly
required by its existing adaptedness theorem; it adds no singleton premise.


### Exact next §4.7 event and expectation calculation (not yet certified)

Write L=log N, nu=(1-d)K/kappa_X(L), n=floor(N^eta), and
m=floor(h L kappa_X(L)). The path lemma is used in the source right-selection
orientation with v=-nu and large-step threshold R=(1+2eta)L. A terminal
position at least -(1-2d)nu*n forces a length-m above-slope-v window once

    m*(R+nu) < d*nu*n.

The strict inequality supplies the strict endpoint premise of Lemma 4.6.
Along a selected terminal lineage every window starts at an actually selected
ancestor, by the newly verified prefix theorem. Thus the precise missing
pointwise inclusion is endpoint-bad ⊆ large-step ∪ candidate-survival.
The generic trial-union theorem alone does not establish that inclusion.
The large-step event is another use of the same union with a one-generation
subtree event; boundary weights give its single-root probability ≤exp(-R).
With rho≤N^(-1-2eta), the union estimate is

    P(endpoint-bad) ≤ n*N*(rho+exp(-R)) ≤ 2*N^(-eta).

This keeps eta independent of d. The positive fixed truncated second moment
gives kappa_X(L)≤C L², already available in the scale estimates. Consequently
the window remainder divided by nu*n is O((log N)^6/N^eta), so no new regular
variation hypothesis or moment is required for that strict window margin.
This is an explicit assembly plan, not a claim that the event inclusion or
selected endpoint probability has compiled.

For the left mirror M=-Z, put a=(1-2d)nu*n (d<1/2). The desired integration
step is E[M]≥a*(1-P(M≤a))-E[M^-], with E[M^-]≤log N+1 from source (2.4).
The existing full-capacity mean/speed inequality E[M]/n≤v_left then gives

    kappa_X(L)*v_left ≥ (1-2d)(1-d)K*(1-2N^(-eta))
                        - kappa_X(L)*(log N+1)/n.

This is the source right-speed upper bound after reflection. Its use depends
on the actual selected endpoint identification and probability estimate above;
no finite-variance correction theorem may stand in for either missing step.


Core checkpoint `5b4953aaa569ba45f08852e9a31d793f93440f9a` was pushed to
`codex/mallein-stable-rate`. Final Core report
`.lake/mallein-selected-trials-final/report.json` records exit 0 in every
stage: 12,571 build jobs, all 201 fresh required Lean modules and their named
axiom audits, 68 tooling tests, import boundaries and Mathlib style. Only
propext, Classical.choice and Quot.sound are permitted. Research pins this
public SHA; all other dependency metadata and revisions are unchanged.
Research final validation is performed below without a development LEAN_PATH.


Final pinned Research verification
`.lake/mallein-selection-candidates-final/report.json`: all five stages exit 0.
The normal full build completes 11,324 jobs. All 44 fresh literature modules
and 103 registered named axiom audits pass, including SelectedTrials. Native
result-interface checks, changed-module Mathlib style and four tooling tests
also pass. The pinned Core is exactly the public SHA above; no development
LEAN_PATH is used. Only factual verification text is appended after these
checks. The full Mallein article and selected-speed asymptotic remain unclosed.


## §4.7 actual selected endpoint inclusion (2026-12-04)

Core `RootIndexed.selectedPopulationTotalized_subtree_window_of_endpoint`
now proves the missing same-field selected-to-unrestricted-subtree implication.
It uses actual ancestor membership, full selected survival, path-potential
concatenation, take/drop identities and the verified finite-path Lemma 4.6.
Its displacement is relative to the terminal particle's own initial root;
the initial cloud can be arbitrary. No probability or sorting-domain premise
is introduced in this deterministic implication.

Research `SelectedEndpoint.measure_endpoint_excess_le` performs the actual
probability inclusion. The bad-step event is the union over selected q at
k<n of an original, unrestricted one-generation endpoint at most -R below q.
Its complement forces every selected ancestral edge to be at least -R. A
terminal reflected endpoint above v(n-m)+Rm then gives the length-m ordinary
subtree trial at a selected ancestor k≤n-m<n. Both events are controlled by
the same SelectedTrials union theorem; trial independence is never used.

The single-root exp(-R) input is **not** re-proved: it is the existing
`Spine.measure_hasEndpointBelow_le_exp` at generation one, which uses only
HasBoundaryNormalization. Consequently the actual finite-horizon estimate is

    P(∃p∈S_n, -V(p)>v(n-m)+Rm) ≤ n N [exp(-R)+rho_m(-v)].

The left side requires an actual selected particle. It therefore does not
confuse a zero-valued empty-population endpoint fallback with a physical
particle. Nonemptiness needed for later identification with the totalized
minimum is still to be supplied by the original model's nonempty-offspring
condition and existing law interface. Large displacements are covered with
non-strict endpoints, so no atomlessness assumption is needed.

This closes the previously missing event inclusion and large-step finite
bound. The logarithmic-scale margin, independent slope/poly slack assembly
and expected-value/speed integration still need Lean composition. No full
Lemma 4.7, selected-speed theorem, source printed-clock calibration or lower
speed/growth claim is made by this finite-horizon result.


Core checkpoint `2120f1d9fc12a45149bacd94f10458eca6735376` passes every
stage in `.lake/mallein-endpoint-window-final/report.json`: full build,
201 fresh required Lean regressions including the new path-window axiom
audit, all 68 tooling tests, import boundaries and Mathlib style. Research
pins this public Core SHA; other dependency metadata is unchanged.


Final Research report `.lake/mallein-selected-endpoint-final/report.json`
records exit 0 for all five stages: normal full build (11,332 jobs), all
45 fresh literature modules / 104 named declaration axiom audits, native
result-interface checks, changed-module Mathlib style and all four tooling
tests. Core is pinned to the exact public SHA above, without development
LEAN_PATH overrides. Only factual verification/checklist text changed after
validation. The selected polynomial asymptotic and speed assembly are still
unclosed; these checks certify the stated finite-horizon bound.


## §4.3: selected polynomial probability and upper speed (2026-12-04)

Core `a52c0a6312961fe92a9fda5c5e040954dce9865a` supplies a generic
probability-space fact: B≥1 and E exp(-X)≤B imply integrability of X^-
and E[X^-]≤log(B)+1, from X^-≤log(B)+exp(-log(B))*exp(-X).
Its exponential integrability step is shared with the existing fourth-moment
proof; no parallel endpoint process or extra moment hypothesis is introduced.

`SelectedUpper`, `SelectedMean`, `SelectedSpeed` complete one direction.
For d∈(0,1/2), choose s=(1-d)K and
eta=((1-d)^(-1/alpha)-1)/4>0. The ordinary barrier trial has probability
at most N^(-1-2eta); at n=floor(N^eta), the actual candidate union and
large-step term yield probability at most 2N^(-eta) for an actual selected
particle below (1-2d)K*n/κ_X(log(N)) in the left convention.
The logarithmic margin is proved, not assumed. A fixed positive truncated
second moment and its monotonicity imply κ_X(log(N))≤C(log(N))² eventually;
therefore κ_X(log(N))*(log(N)+1)/floor(N^eta) tends to zero without finite
original variance or a new regular-variation hypothesis.

For M the existing actual selected minimum, a,p≥0 and P(M≤a)≤p,
E[M]≥a(1-p)-E[M^-]≥a(1-p)-(log(N)+1). The existing fixed-block
mean/speed comparison gives the same lower bound divided by n for the
left speed. The fixed-N a.s. and L¹ speeds are derived from the established
first-moment theorem, not assumed by the final entry; every deterministic
full-capacity initial cloud is covered. Thus every c<K is eventually below
κ_X(log(N))*v_N. Reflecting positions gives the source upper-speed side.
The theorem retains K=-b C 2^alpha with its clock and stable-path escape
certificates; it does not identify K with the unresolved literal printed
(1.6)/(1.7) normalization. The raw weighted relative-tail integral is
transported exactly at each threshold through the existing joint score law;
no quadratic finite-variance tail predicate is substituted.

Source (2.4) is the all-time exponential first-passage bound, not a separately
printed log(N)+1 identity. Our expectation step uses the existing exponential
envelope directly instead of repeating the source tail integral. This is a
local analytic simplification with the same constant and moment assumptions;
the actual coupling, candidate union and speed proof strategy are unchanged.
Only the leftmost positive first moment is required on this side. A checked
example derives it from source (1.10)'s reflected square moment; this does
not weaken the full theorem until the opposite side is proved.

### Next dependency: source Lemma 4.8

The source order is survival for m generations followed by
q=floor(gamma log(N)) generations of growth, not the thesis initial-growth
restart. Source (1.3)'s supercriticality is needed here: a homogeneous
edge-truncated subfamily gives a genuine supercritical GW contained in the
line-killed BRW. Bounded truncation permits the normalized-GW limit without
adding raw offspring moments. Choose gamma log(rho)>1 for N+1 descendants.
Capacity overflow is success here, so the existing capped growthTrialSuccess
(which treats overflow as failure) must not be reused as that event.
The current generic finite-slot normalized-growth proof is owned by the old
selected-path speed subtree; the next implementation must reuse/generalize
that proof at the proper population owner rather than duplicate it.

The vertical budget requires R*q≤epsilon*nu*m+(1+2epsilon)*nu*q.
Strict R*q<epsilon*nu*m also resolves atoms/ties: survival at the weaker
slope and strict budget put descendants strictly beyond the target line
at overflow. The route currently certifies sufficiently large fixed lambda,
which suffices for speed, not the source's literal arbitrary-lambda assertion.
For a deadline H=floor(lambda log(N)κ_X(log(N))), reserve survival time
floor((lambda/2)log(N)κ_X(log(N))) and prove m+q≤H; do not silently
replace m+q by m. Independent root forests then amplify success.
In the restart step the true failure is {tau>m}; {min(m,tau)=m} also
includes successful tau=m. The sufficient crude bad-event L² budget is
m*sqrt(N E[M²])*sqrt(P(failure)), not an unproved sqrt(Nm) improvement.
These growth/restart observations are a proof plan and source audit only,
not yet formal probability theorems. Frozen thesis/PDF and main are untouched.


Checkpoint validation: Core report
`.lake/mallein-log-first-moment-final/report.json` records exit 0 for the
12,573-job full build, 201 fresh required regressions and named axiom audits,
68 tooling tests, import boundaries and Mathlib style. Research pins public
Core `a52c0a6312961fe92a9fda5c5e040954dce9865a`; all other dependency
metadata is unchanged. Research final report
`.lake/mallein-selected-speed-final/report.json` records exit 0 for the final
11,342-job full build, all 48 fresh literature modules / 108 named
declaration axiom audits, the native result interface, all four final changed
modules' Mathlib style and four tooling tests. The final tail-law observation
is local to SelectedSpeed, not a separate Lemmas interface. The obsolete
helper name in the first style command was removed and style rerun on the
actual final modules. No additional axioms or sorry are introduced. Only this
factual validation paragraph was added after the checks.


## Lemma 4.8 growth checkpoint (2026-12-04)

`Growth.lean` now proves the homogeneous growth input and the large-fixed-
lambda deadline budget described above. Start with the first two present
raw child slots; nonempty offspring and E[#offspring]>1 give mean>1.
The existing all-selected-edges cutoff convergence produces an M with
supercritical mean rho>1 after discarding every selected edge with potential
above M. This genuine homogeneous binary Galton--Watson subfamily can go
extinct. Its normalized original-field count converges a.s. to integrable W
with EW=1 by the existing theorem. No additional raw offspring moment or
independent reproduction object is supplied.

For a< EW, integrability implies P(W>a)>0; a.s. convergence and monotone
continuity of eventual-tail events give a positive lower bound on P(Y_j>a).
This elementary fact is extracted to Core's probability-convergence owner,
and the old normalized-growth trial proof now calls it instead of retaining
a duplicate proof. The Core result needs no measurability/integrability of
the approximating variables, nonnegativity, independence or UI. Applying
a=1/rho and gamma=2/log(rho), the floor estimate
q_N≥gamma log(N)-1 yields rho^q_N≥rho*N eventually, hence Z_q_N>N
with a uniform positive probability. This is an overflow success; no capped
growthTrialSuccess event is used. The finite-slot count is already identified
with the selected population cardinality. A pathwise induction on the existing
selectedAlong predicate proves every generation-j retained particle has
actual displacement at most M*j.

For the fixed deadline H=floor(lambda log(N) kappa_N), reserve
m=floor((lambda/2)log(N) kappa_N), q=floor(gamma log(N)).
Only kappa_N→infinity is used. Given K,epsilon,gamma>0,R≥0 and the
barrier large-time threshold h0, take
lambda0=max(0,max(2*h0,2*R*gamma/(epsilon*K)))+1. For every
lambda>lambda0, eventually m,q>0, m+q≤H and R*q<epsilon*(K/kappa_N)*m.
For every k≤q the proved strict bound is
(1+epsilon)*(K/kappa_N)*m+R*k
 < (1+2*epsilon)*(K/kappa_N)*(m+k).
Thus the slower survival line and bounded-edge growth stay strictly inside
the target at every growth time. This budget certifies sufficiently large
fixed lambda, not the literal arbitrary-lambda statement, and requires no
atomlessness. No original finite increment variance is used.

Remaining probability work is substantive: select the successful ordinary
survivor with its fresh normal subtree, multiply the actual survival and
growth probabilities, amplify across the original independent roots and
transfer to the all-time event for the actual finite-capacity selected
process. The existing overflow comparison primarily exposes the best
endpoint and pre-overflow embeddings; it must not be mistaken for the
strict worst-front/all-times assertion without the additional comparison.
The source renewal construction and squared-moment failure penalty remain
unproved here. Its true failure is {tau>m}; success at tau=m must not be
counted as failure. No first-moment replacement for that step is asserted.


Growth checkpoint validation: Core
`a2081fab191a2b86c7afab3f3e48abf43aecc435` is public and pinned exactly
in Research. `.lake/mallein-growth-normalized-final/report.json` records
exit 0 for the full 12,575-job build, all 202 fresh required regressions
and named axiom audits, all 68 tooling tests, import boundaries and Mathlib
style. The existing normalized growth-trial proof is checked after replacing
its duplicate probability-limit argument by the general Core result.
Research `.lake/mallein-growth-input-final/report.json` records exit 0 for
the final 11,346-job full build, all 49 fresh literature modules / 110 named
axiom audits, the existing result-interface checks, Growth module style and
four tooling tests. Development compiled temporarily against the local Core
build, but final verification uses only the pinned public Core dependency
without a development LEAN_PATH override. Other dependency metadata is
unchanged. No sorry, new axioms, frozen thesis/PDF or main changes. Only this
factual paragraph was added after verification.


## Fresh survival/growth continuation and strict finite-capacity comparison

`Spine/Path/Continuation.lean` now proves a general original-law product lower
bound. A measurable history set C at deterministic generation m determines
a countable family of qualifying surviving addresses. Choose the first one
in a countable enumeration of generation-m addresses, using native
`Measurable.find`. Off the survival event a fixed generation-m address is
used; if that generation has no addresses the event is empty and the result
is trivial. The existing `selectedSubtreeStepField_event_factorization` gives
the exact product for this chosen root and any measurable descendant-field
event A. The choice tests only the surviving prefix/history, never future
growth success. Generation-m information includes the chosen particle's
state but excludes its own reproduction at depth m, so the subtree event
starts with the correct unobserved root reproduction. Inclusion in the event
allowing any qualifying root gives
P(hasPathHistoryIn(C))*P(A)≤P(exists qualifying root with subtree in A).
No nonextinction, finite population, normalization, moments or independence
of overlapping trials is assumed. No second subtree law is defined.

The required path observation is now centralized. The general measurable
additive update `displaceWith_measurable` accepts arbitrary child slots and
measurable marks, with an additive state monoid (commutativity unnecessary).
The old same-space displacement theorem specializes it. Complete histories
are generation measurable even for longer addresses because the observation
uses only their first m edges. The two previously duplicated private
displacement/history measurability proofs in MRCA Prefix/ActualContribution
are removed, and their callers use these common entries.

`GrowthContinuation.exists_survival_growth_probability` applies this actual
branching property to the original bounded-selector event Z_q>N, using the
already proved p>0 and q=floor(gamma log N). Its conclusion keeps the actual
original-tree root u, its weak-line ancestral history, and more than N actual
selected subtree addresses. For every growth generation j≤q and retained v,
u++v survives in the original tree and
V(u++v)<(1+2*epsilon)*nu*(m+j). This follows from
V(u)≤(1+epsilon)*nu*m, V_subtree(v)≤M*j and
M*q<epsilon*nu*m. The prefix and descendant displacement decomposition is
the established `pathPotential_append`; the selected paths' true survival
comes from the existing selectedAlong predicate, now with its elementary
survival implication exposed at the step-selection owner. No extra family
second moment is imposed on the original law.

The actual finite-capacity step is also strengthened at its existing owner.
`Law/Causal/Restarted/Threshold.lean` uses the same installed trajectory V
whose full original path law is already proved in Overflow. Up to and
including first overflow, if N auxiliary particles have positions strictly
below a, then the actual installed slice has exactly N particles and every
one is strictly below a, with exactly N actual selected particles. Take an N-element subset of those particles and
use the existing simultaneous coupled-successor injection. Its N distinct
images exhaust the selected slice, whose capacity is at most N. Position
domination then gives the strict result at ties as well. This is stronger
than merely finding one selected particle below the auxiliary minimum.
The statement requires finite causal auxiliary slices and the existing
explicit admissibility/initial-domination hypotheses, but no normalization,
nonempty offspring, moments or even N>0. It introduces neither a new
particle process nor a new coupling law.

This does not yet close the unrestricted source Lemma 4.8. The installed
comparison takes a pointwise finite causal auxiliary population. The existing
`ofRestartedRealPositionSets` already provides a total finite-slice tube
process: only parents with infinite exponential weight are discarded, and
the original finite-weight hypothesis makes that guard almost surely inactive
at all countably many coordinates. Prefer this existing construction and
`mem_ofRestartedRealPositionSets_of_path` to
rebuilding finiteness or adding a raw-law hypothesis. Finite ancestral
restriction/exhaustion remains an alternative existing tool, not a necessary
new interface. The selected surviving root is only an event witness; it must
not be used to retrospectively prune the comparison population. The latter
must be the whole adapted line-killed population. Identifying the grafted
path family with its actual guarded-population membership, the all-time
crossing event, independent-root amplification, large-fixed-lambda stable-
clock probability assembly and renewal lower speed remain explicit obligations. The true restart failure remains {tau>m}, not
{min(m,tau)=m}. No claim about replacing the source squared moment by a
first moment, or about arbitrary lambda, is made at this checkpoint.


The next assembly has existing owners; do not duplicate them.
`mem_ofRestartedRealPositionSets_of_path` identifies genuine constrained
paths with the guarded population when all ancestral exponential weights
are finite. `HasBoundaryNormalization.ae_totalPotentialWeight_ne_top` and
countable coordinate marginals remove that guard almost surely. Use
`measure_finiteRootEventAvoidance_le_exp` in
`Genealogy/RootIndexed/Law/IndependentEventCount.lean` for independent roots,
not a new trial law. For s=(1+epsilon)K, r=(K/s)^(1/alpha)<1, choose
eta=(1-r)/4. The established barrier lower bound is eventually
rho_N≥N^(-r-eta); the positive constant p is eventually at least N^(-eta).
Once the actual one-root event is identified, these bounds give
N*p*rho_N≥N^((1-r)/2) and the desired stretched-exponential root failure
via the existing event-avoidance theorem. This paragraph specifies the
remaining composition, not an implemented amplified-probability theorem.
The sufficiently large fixed deadline multiplier is supplied by Growth;
no arbitrary-lambda conclusion follows merely from these interfaces.


Continuation/threshold checkpoint validation: public Core
`49490550cc054e2c0e0514199c483f14b8eeba1f` is pinned exactly in Research.
Core `.lake/mallein-continuation-threshold-final/report.json` records exit 0
for the full 12,579-job build, all 203 fresh required regressions and named
axiom audits, all 68 tooling tests, import boundaries and Mathlib style.
The new whole-slice threshold result and the general path/continuation
interfaces have explicit named axiom audits. The old MRCA callers compile
using the common measurability entries after deletion of their duplicate
private proofs. Research `.lake/mallein-survival-growth-final/report.json`
records exit 0 for the 11,350-job full build, all 50 fresh literature
modules / 111 named declaration axiom audits, existing original-model
result-interface checks, GrowthContinuation style and four tooling tests.
Final validation uses only the fixed public Core dependency, with no local
LEAN_PATH override; other dependency metadata is unchanged. No sorry or
new axiom is introduced. Frozen thesis/PDF and main are untouched. Only
this factual verification paragraph was added after the checks.


## Actual absorbed population and independent-root amplification

This checkpoint closes the guarded-population membership and independent-root
steps left open above. Core's `Stepwise.population_take_mem` states that every
ancestral prefix of a retained generation-n address belongs to its own earlier
selected generation. It follows from the existing selected-path characterization;
no separate path-selection implementation or stochastic assumption is needed.

Research names the already proved one-root event `hasSurvivingGrowth` and proves
its measurability. The event retains the actual surviving prefix, more than N
local descendants after q=floor(gamma log N), and the strict displacement bound
at every growth generation. The internal `finite_growth_family` combines their
ancestral prefixes into more than N complete paths lying strictly below the
stronger line at every positive generation. At time zero they start at zero.

`Absorbed.population` is the existing guarded position-window process with
N initial roots at zero, cutoff zero (hence anchor zero at every time), and
window (-infinity,c*j) for j>0. It defines no new recursion or probability law.
Its finite slices are inherited. Only a.e. finite original exponential weight
is used to make its infinite-weight guard inactive on every original coordinate.
There is no boundary-normalization premise. Under raw nonempty and supercritical
offspring, including infinite mean, the previously derived growth constants give

    P(card(absorbed_(m+q)) <= N) <= exp(-N*p*rho_m),

where rho_m is the actual ordinary BRW weaker-line survival probability.
One successful root yields more than N distinct actual retained paths;
terminal non-overflow therefore implies every root misses the same measurable
one-root event. The existing independent-root avoidance theorem supplies the
exponential bound. No extra cross moment, count moment or assumed independence
of overlapping within-root candidates is used.

The actual N-selected all-time event is not yet transferred to this terminal
bound. Its established coupled trajectory/strict-threshold interface remains
the next step, followed by the common stable-clock parameter assembly and
restart lower speed. This checkpoint does not certify full Lemma 4.8, its
literal arbitrary-lambda assertion, or a first-moment lower-speed extension.


Validation: public Core `a8ed86b239a5562700d5cd4fcdbb0dc910f9f979`
is pinned exactly. Core `.lake/mallein-absorbed-prefix-final/report.json`
records all steps exiting zero: complete build, 203 fresh required regressions
and axiom checks, 68 tooling tests, import boundaries and Mathlib style.
Research `.lake/mallein-absorbed-final/report.json` records all steps exiting
zero: the 11,354-job build (20.92 s), 51 fresh literature modules and
118 named axiom audits (219.60 s), original-model result-interface checks
(5.62 s), changed-module Mathlib style (1.72 s) and four tooling tests
(0.11 s). The total Research check wall time was 247.97 s. These are warm-cache
measurements, not clean-build benchmarks. Final compilation uses the public
fixed Core checkout without a local LEAN_PATH override. No other dependency
revision changes; no sorry/new axiom, frozen thesis/PDF or main edit.


## Lemma 4.8 actual full-path comparison and raw-clock assembly

`SelectedLower.lean` closes the actual selected-trajectory event and the
speed-sufficient large-fixed-lambda probability estimate. It uses the existing
rank-installed coupled field V with exactly the original full product path
law; it adds no selected population recursion or alternative probability law.
The existing absorbed process is pulled back to the left copy. Both initial
slices consist of exactly N roots at zero. At the first absorbed overflow,
there are more than N actual retained particles strictly below c*j. The
established strict whole-slice comparison applies through that generation,
so every actual N-selected particle is strictly below c*j. This contradicts
the measurable no-crossing event (at every j<=H some selected particle is
at or above c*j). The first overflow cannot occur at generation zero. The
argument handles ties and requires only a.e. finite original exponential
weight; left local finiteness is derived, not separately assumed.

After exact path-law transfer, terminal non-overflow and the preceding
independent-root bound give exp(-N*p*rho_m). No moment condition is used in
this finite-time comparison/amplification. The definition also treats N=0;
no-crossing is then empty at time zero. Source applications use positive N.
The canonical decidable equality induced by the specified node order is used
consistently; no alternative selection on a different equality instance is
silently substituted.

For the stable assembly, keep the same certified clock kappa and
K=-b*C*2^alpha>0. Given epsilon>0 take s=(1+epsilon)K and
r=(K/s)^(1/alpha)<1. Set eta=(1-r)/4 and delta=1-r-2eta>0.
The existing ordinary survival theorem gives rho_m>=N^(-r-eta), uniformly
beyond one N threshold at m=floor((lambda/2)log(N)kappa(log(N))).
The positive growth constant p is eventually at least N^(-eta).
Consequently N*p*rho_m>=N^delta. The established growth-deadline theorem
supplies one lambda0>0 so that every fixed lambda>lambda0 admits the exact
q=floor(gamma log N), m+q<=floor(lambda log(N)kappa(log(N))) and strict
M*q<epsilon*(K/kappa(log(N)))*m. The comparison therefore proves

    P(no strict full-slice crossing by that deadline)
      <= exp(-N^delta)

below the line (1+2epsilon)K*j/kappa(log(N)). All eventual bounds use one
common N threshold. No second/cross/family moment is added; the hypotheses
are the source normalization, nonempty/supercritical offspring, stable
attraction, two-sided limit and weighted tail. This is the sufficiently large
fixed-lambda version needed for velocity, not a proof of the source's literal
arbitrary-lambda claim. The printed normalization questions remain separate.

The subsequent renewal/restart speed lower bound is not yet proved. Its
true failure remains {tau>m}, while tau=m is success; the original squared
one-step extreme moment and its bad-event expectation penalty must next be
connected to an actual selected-process restart. No first-moment weakening
or full article completion is claimed here.


Validation: Research remains pinned to public Core
`a8ed86b239a5562700d5cd4fcdbb0dc910f9f979`; the isolated 4.36.0 upgrade is
not part of this mathematical checkpoint. `.lake/mallein-selected-lower-final/report.json`
records every step exiting zero: 11,358-job complete build (14.87 s),
52 fresh literature modules / 123 named axiom audits,
original-model result-interface checks, changed-module Mathlib style and four
tooling tests. The complete check wall time was 348.93 s.
Final checks use the exact public Core checkout and no LEAN_PATH override.
No new axiom/sorry, original moment strengthening, frozen thesis/PDF or main
edit is introduced. Only this factual paragraph follows the checks.


## Actual first-cycle stopping objects and general cycle comparison

Research now pins public Core `249b5d08addbd34ed6120b30db2da6af3f7ac692`.
Core's existing `Sequence/IID/Blocks/SpeedComparison.lean` now proves its
comparison first at any random clock T_k with T_k/k->t>0 a.s. and any
pairwise-independent identically distributed integrable reward sequence.
No clock/reward independence is assumed. Clock escape follows from t>0;
no pathwise positive-duration restriction is added to that general theorem.
Separate IID duration/reward corollaries derive the clock limit via native
Mathlib strong law. Both existing fixed-length cases derive from the same
comparison, replacing their duplicate strong-law calculations. All original
fixed-length callers retain the same hypotheses. Core full verification
records 204 fresh required tests / axiom audits and all other checks passing.

`SelectedRestart.lean` implements the original actual first cycle. The strict
whole-slice crossing event is measurable in the presampled generation sigma
algebra at its own generation, by the existing selected-population adaptedness
and depth-j position. It uses no generation-j offspring. Native
`firstDeclaredSuccess` supplies tau. The natural bounded duration is exactly
min(tau,H), extracted from its finite WithTop value; no alternate hitting-time
or Nat.find implementation is maintained. For N,H>0 it is pointwise positive
and <=H, integrable for any finite field law, with mean >=1 under any
probability field law. These facts are not assumed for the source application.

The exact event {tau>H} equals `SelectedLower.noCrossing N H c` (including
H). For tau<=H, the full actual selected slice at T is strictly below c*T;
this includes tau=H. Thus success at the deadline is not charged to failure.
The established stretched-exponential estimate can be rewritten directly by
this set equality; no duplicate probability theorem is introduced.

Still missing for the restart speed proof: construct successive actual reset
cycles and prove the joint cycle-duration/displacement mark sequence IID from
stopped fresh selected-subtree laws; establish reset domination of the actual
N-selection trajectory, and connect source (1.10) to its bad-event square
budget. Do not assume that entire successive infinite presampled fields are
independent: a shifted future field can be a subtree of the preceding field.
Independence is needed for the *observed stopped cycle marks*, via the
conditional fresh-future law. The general cycle theorem does not certify
these model obligations. The source construction remains the baseline.
The existing sufficient H*sqrt(N*E[M^2])*sqrt(P(tau>H)) budget and the large
fixed-lambda clock are retained; no unproved sqrt(NH) bound or first-moment
replacement is claimed.


First-cycle checkpoint validation: fixed public Core
`249b5d08addbd34ed6120b30db2da6af3f7ac692`, unchanged rc2 dependency closure.
`.lake/mallein-selected-restart-final/report.json` records exit zero for all
steps: 11,360-job complete build (11.45 s), 53 fresh
literature modules / 137 named axiom audits,
original-model result-interface checks, changed-module Mathlib style and four
tooling tests. Total wall time 283.25 s; no LEAN_PATH override.
No axiom/sorry, frozen thesis/PDF, main or isolated-upgrade edit is introduced.

Owned temporary-file cleanup at the two safe checkpoints archived and hashed
scratch logs, moved exact command scripts into the final ignored report
folders, and removed 11 completed `/tmp` files. Net retained-space saving,
including compressed archives and cleanup reports, was 60709 bytes. All
final build/axiom/literature evidence is retained. No worktree or dependency
cache was removed: the mathematics and unresolved release candidate remain
active, and downstream artifact paths still reference them. No global prune,
container deletion, user-data deletion or other-session cleanup was performed.
Details are in the two checkpoint `cleanup.json` files.

## Same-row successive reset comparison

`SelectedCycles.lean` follows Mallein arXiv:1503.03762v2 §4.4's iid row
construction, reflected to left selection. It uses the existing full
countable-offspring ranked transition and run. For chosen durations d(s),
S_0=B_0=0 and

    S_{k+1}=S_k+d(S_k),
    B_{k+1}=max_i R(shift(S_k,rows), B_k*1, d(S_k))_i.

The actual unreset run satisfies R(rows,0,S_k)_i<=B_k for every coordinate.
Its proof uses only the existing run split and initial-state monotonicity.
The existing complete ranked-batch identity explicitly transports the bound
to the original tree's selectedPopulationRankPosition on that same field;
this is not a same-old-address assertion or a supplied trajectory law.

Translation covariance identifies B_{k+1}-B_k with the maximum endpoint of
the zero-initial shifted run. For ordered batches with a leftmost child,
its absolute value is at most the sum of the existing per-row leftmost-child
absolute envelopes. Whole-slice strict crossing gives the actual reset
increment < c*d(S_k), including crossing exactly at the deadline. There is
no new transition, no new run implementation and no additional moment in
these deterministic conclusions. The source-specific cycle recursion lives
in Research, not in generic Process.Restart or Core Lemmas.

This closes the deterministic reset-domination obligation recorded above.
The durations in this module are arbitrary functions of the fixed environment's
starting generation: their stochastic stopping-time properties are not
implicitly assumed or inferred. Remaining before the lower-speed theorem:
transport the first-cycle stopping mark to the existing canonical iid row
law, derive joint duration/displacement mark independence after successive
bounded stopped shifts, and integrate the original squared-envelope budget.
Only stopped marks, not whole shifted future fields, may be claimed iid.
No completion of the lower-speed result, literal arbitrary-lambda assertion
or printed norming calibration is claimed.

Same-row checkpoint validation retains public Core
`249b5d08addbd34ed6120b30db2da6af3f7ac692` and the unchanged pinned rc2
closure. `.lake/mallein-selected-cycles-final/report.json` records all five
steps exiting zero: 11,362-job complete build (7.19 s), fresh literature
and named axiom checks (195.63 s), original-model result-interface check,
changed-module Mathlib style and four tooling tests. Total wall time was
209.80 s. The exact commands and final fresh compiler/axiom evidence remain
in that ignored folder; there is no LEAN_PATH override. The inactive duplicate
1265-byte draft compile log was removed after success (817-byte net saving
after cleanup metadata). Active worktrees, upgrade candidate, dependency
caches and all final audit evidence remain. No frozen thesis/PDF, main,
Core source or dependency pin changed at this checkpoint. Only this factual
verification paragraph follows the executed checks.

## Actual stopped row marks and their joint IID law

Public Core `4112e96ca92854b0c875906a2ed0234fc2fb70a9` proves complete IID tail
freshness after any natural-valued strict-prefix stopping time, with no
uniform bound, state topology or moment. Native IsStoppingTime.measurableSpace
is the past information. Disjoint finite-time cells plus independent
coordinate subfamilies give the exact past-event/future-event product and
full-tail pushforward law. The former finite-block cell proof derives from
this complete-tail result; the finite-block API and regressions remain.

The separate Independence/Iterate owner proves that any measure-preserving
shift theta and measurable mark independent of theta generate mutually
independent marks mark(theta^k), with the original mark law. Its finite
family proof uses the existing finSucc criterion, reversing the finite
indices, and native measure pushforwards/restrictions. These are full mutual
independence assertions, not merely pairwise independence. They do not assume
or imply independence of the overlapping whole states theta^k. Core's full
12,583-job build, all 204 required regressions, ten additional named axiom
audits, tooling, import and style checks passed before publication.

Research's SelectedCycleLaw applies these results to the actual row model
used in Mallein arXiv:1503.03762v2 section 4.4. It uses the existing repaired
run, proves strict-prefix adaptedness by prefix invariance, and identifies
that run exactly with infiniteOffspringRun on every lawful row sequence.
The native first-declaration construction gives tau; T=min(tau,H) is a
natural stopping time with 0<T<=H for H>0, finite expectation under every
finite row law, and E[T]>=1 for probability laws. Native progressive
stopped-value measurability proves that (T, maximum endpoint at T) is a
stopped mark. The complete mark sequence is IID under the canonical row law
for every probability offspring law; legality/repair inactivity is separately
proved rather than being folded into an independence assumption.

The iterated stopped shift equals shifting the *same* original rows by the
cumulative clock from SelectedCycles.cycleState. Its two mark components are
exactly that construction's clock and reset-position increments. Thus the
probabilistic marks are the ones in the previously proved actual trajectory
comparison, not displacements of auxiliary test particles. On lawful ordered
rows the absolute first-cycle displacement is bounded by the full H-step
sum of the existing one-row leftmost-child envelopes, including on tau>H.
Success at tau=H retains its strict crossing bound. No source moment or
independence hypothesis is added to this identification.

Still required: transfer the previously established original-tree failure
probability to this stopping observation using the existing ranked-row law,
integrate the original squared extreme envelope, and combine with the large
fixed-lambda stable scale and the general cycle speed comparison. These
remaining expectation/probability steps are not certified by the IID theorem
alone. The arbitrary-lambda source assertion and printed clock calibration
remain separate source issues. The square-root-in-time estimate is not
assumed; H*sqrt(N*E[M^2])*sqrt(P(tau>H)) remains the sufficient failure budget.
Only after this original-square-moment route closes will a first-moment
weakening be assessed. Frozen thesis/PDF, main and upgrade candidates remain
untouched.

Why a sufficiently large *fixed* lambda suffices for the intended final speed
bound (mathematical assembly, not a claim that the remaining Lean inputs are
proved): fix epsilon, choose lambda above its certified growth threshold, set
H=floor(lambda*log(N)*kappa(log(N))) and c=(1+2*epsilon)*K/kappa(log(N)).
On success the displacement D<c*T; on true failure A={tau>H}, the envelope
budget gives E[|D|*1_A]<=H*sqrt(N*E[M^2])*sqrt(P(A)). Since c>=0 and E[T]>=1,

    E[D]/E[T] <= c + H*sqrt(N*E[M^2])*exp(-N^delta/2).

The certified kappa(log(N))=O(log(N)^2) bound makes H=O(log(N)^3).
Multiplying the error by kappa(log(N)) still tends to zero for each fixed
lambda and delta>0. The principal c term cancels the cycle duration, so no
arbitrary-lambda growth assertion is needed to reach limsup<=K after
epsilon decreases to zero. The required source failure-law transfer and
square-integral inputs remain precisely those listed above; this calculation
does not replace them by assumptions in a final theorem.

Next ownership review: the existing slot-zero batch envelope is already
`infiniteOffspringBatchSlotZeroNorm`; its measurable and first-moment support
is in Kingman/Lemmas/ArrayBounds. The square-budget application should reuse
this object and move any independently reusable envelope facts to their
selection owner, rather than importing internal Lemmas as public API or
creating a parallel envelope. No first-moment extension is claimed yet.

Stopped-mark checkpoint validation: Research pins the exact public Core
`4112e96ca92854b0c875906a2ed0234fc2fb70a9`; the targeted update changed no
other package revision or toolchain. No LEAN_PATH override was used for this
final verification. `.lake/mallein-stopped-cycle-law-final/report.json`
records all steps exiting zero: 11,368-job complete build (39.61 s), 55 fresh
literature modules with 169 named reviewed axiom checks (233.28 s), original
result-interface validation, changed-module Mathlib style and four tooling
tests. Total wall time was 283.64 s. The independently validated Core full
check and Research fresh compiler evidence remain in their respective final
ignored report folders, along with exact commands and pins.

At the safe checkpoints, 13 owned inactive scratch files were compressed,
SHA256 verified and removed from their old locations: ten Core compile/probe
files and three Research build/style/pin logs. Net saving including archive
and cleanup metadata was 58,037 bytes. All final verification evidence and
reproduction scripts remain. Active math/upgrade worktrees, required caches,
fixed dependencies, user data and other-session workspaces were retained.
No global prune or unfrozen-worktree cleanup was performed. These factual
validation/cleanup notes follow the completed checks; no Lean source changed
after them.

## Actual finite-cycle speed and original square budget checkpoint

This supersedes the open law/moment items in the stopped-mark checkpoint above.
SelectedFailure proves exact equality of the true failure probability with the
existing original-field noCrossing event, using the spatial-rank full-slice
row law and the newly public complete rank enumeration. SelectedCycleMoment
uses the unchanged extreme-child envelope to prove E[D²]<=H² N E[Xi_0²].
Native Cauchy–Schwarz on the restricted failure measure gives the stated
H*sqrt(N E[Xi_0²])*sqrt(P(tau>H)) contribution. Success at tau=H is included.
No moment of cross weights, number of offspring or stable increment variance
is introduced. The old private measurability/first-moment envelope support
is moved to its public Core selection owner and its callers migrated.

SelectedCycleSpeed telescopes the exact original IID joint marks, identifies
the cumulative clock/reset position with SelectedCycles.cycleState and applies
the established same-batch run domination. The general Core random-clock SLLN
comparison then yields v<=E[D]/E[T]. From source (1.10), MemLp2 implies the
existing Kingman first-moment input and derives actual a.s. speed existence;
its finite-cycle failure budget therefore has no supplied speed premise.
These steps follow the original restart route, reflected to left selection.

Still open: stable-scale assembly of this actual speed budget, including
kappa-normalized vanishing of the stretched-exponential error, followed by
comparison with the already proved opposite speed direction. Sufficiently large
fixed lambda is the proved deadline range. The printed arbitrary-lambda,
clock calibration and stronger sqrt(HN) source estimate are not asserted.
The weaker H sqrt(N) estimate above is enough for the intended limit but that
remaining limit must still be compiled. No first-moment extension is claimed.

Checkpoint verification uses public Core
`2079106d5e4763033c525ffa618b36ef65839850`. The targeted pin update changed
no other package revision or toolchain. The final reproduction has no LEAN_PATH
override. `.lake/mallein-cycle-moment-final/report.json` records all exits zero:
11,378-job complete build (120.62 s), 58 fresh literature modules and 180
named reviewed-axiom checks (327.69 s), original result interface (16.57 s),
all three changed-module Mathlib style checks (1.94 s) and tooling tests
(0.09 s); total wall time 466.91 s. Source-level and printed-normalization
limitations above remain despite these mechanical checks. Core separately
passed 12,585 build jobs, 205 fresh regressions, import/style and axiom checks.

The same Core checkpoint audits every declaration in the 14 public IID
modules, their one Lemmas module and Independence/Iterate against pinned
Mathlib and the isolated 4.36.0 tree. Nine relevant native files are byte-identical.
The exact whole-sequence HasLaw duplicate is deleted with all clients migrated
to iIndepFun.hasLaw_infinitePi; coordinatewise mapping now directly reuses
infinitePi_map_pi. No alias remains. Product-law convenience names are honestly
recorded as thin interface debt, not new foundational results; stopped-tail
freshness and joint stopped-mark IID remain genuine missing upstream bridges.
See Core docs/architecture/IID_UPSTREAM_REUSE_AUDIT.md for the declaration table.

At this safe checkpoint, 13 owned inactive scratch files were archived and
SHA256 verified before removing their old paths. Net saving after archives
and cleanup metadata is 89,258 bytes. Final compiler reports, interrupted-run
evidence, exact reproduction scripts, dependency pins/caches and all active
or isolated upgrade worktrees are retained. No global prune, dependency
upgrade, thesis/PDF edit, main update or Palomar registration occurred.
No Lean source changed after the final verification.

## Original square-moment stable lower-speed direction

SelectedLowerSpeed now closes the raw-clock asymptotic assembly left open
at the preceding checkpoint. Write kappa_N=kappa_X(log N),
H_N=floor(lambda log N kappa_N) and I=E[Xi_0²]. The internal scale lemma
proves kappa_N sqrt(H_N² N I) exp(-N^delta/2)->0 using only the derived
kappa_N<=C(log N)², divergence, delta>0 and fixed lambda>0. The bound by
an elementary polynomial times exp(-N^delta/2) is deliberately coarse;
it does not import the source's stronger square-root-in-time assertion.

Given final c>K, epsilon=(c-K)/(4K)>0 gives (1+2epsilon)K<c.
Choose the actual growth bound's delta,lambda0 and fix lambda=lambda0+1.
The whole-slice no-crossing bound transfers exactly to P(tau>H_N), its square
root is <=exp(-N^delta/2), and the cycle mean-ratio inequality gives
kappa_N v_N <= (1+2epsilon)K+o(1). The principal term cancels the mean cycle
time, so an arbitrary-lambda source assertion is unnecessary. The velocity
is first constructed for the existing canonical batch run; rank-batch HasLaw
and a.e. legality transfer its a.s. limit to the original field, with the
existing origin-to-arbitrary-initial-state and rank-zero endpoint identities.
The statement includes every deterministic full-capacity initial vector.

Orientation and normalization: X=-ell reflects original right selection to
this library's minimum selection. HasBoundaryNormalization says
E sum exp(-X)=1, exactly source E sum exp(ell)=1. The tilted law and raw clock
are those of X. The theorem concludes eventual kappa_N v_N<c for every c>K;
source velocity is -v_N, so it has the corresponding eventual lower bound.
K=-b C 2^alpha is accompanied by kappa_X(B_n)/n->b>0 and the actual stable
path escape-rate specification C<0; those witnesses are derived, not assumed.
The absolute-root print norming and its small-root ambiguity are not smuggled
into the hypotheses or claimed resolved. No cross moment, original increment
variance, extra alpha=1 centering, or first-moment replacement is introduced.
Source (1.10) is the reflected extreme-child square moment on the lawful
ordered representation. The already proved opposite direction still needs
its certificate explicitly identified with this one before presenting a
single common-constant full limit. Source printed normalization remains a
separate calibration task.

Lower-speed checkpoint verification pins unchanged public Core
`2079106d5e4763033c525ffa618b36ef65839850`. No dependency or toolchain changed,
and no local-path override was used. The final report
`.lake/mallein-lower-speed-final/report.json` records every exit zero:
11,380-job complete build (23.57 s), 59 fresh literature modules and 181 named
reviewed-axiom checks (404.63 s), original result-interface checks (11.82 s),
changed-module styles (2.96 s), and four tooling tests (0.13 s); total wall
443.11 s. Core itself is unchanged, so the preceding full 205-regression
acceptance is retained rather than repeated without a new Core concern.
No Lean source changed after this completed validation.

Four owned inactive compile/style logs were archived and SHA256 checked before
removing the scratch paths. Net saving including archive and cleanup metadata
is 71 bytes. Final reports, reproduction script, dependency caches, active
worktrees and the isolated upstream candidate remain. No thesis/PDF, main,
old preflight, other repository or Palomar registration changed.

Next mathematical review is the first-moment lower-speed question. This proof
uses (1.10) precisely to integrate the reset displacement in L2 and apply
Cauchy–Schwarz on true failure. L1 of the extreme alone does not supply that
L2 input; the square condition cannot simply be deleted. A genuinely weaker
route needs a separately proved bound for E[|D|;tau>H], compatible with the
actual paired-field construction and its information, before any first-moment
speed extension can be stated. No such extension is certified at this checkpoint.
The additional IID-prefix/partition upstream candidates are outside this
mathematical slice and are not grounds for broad renaming or rebuilding.

## Common coefficient, actual velocity and two-sided limit

SelectedLimit now closes the common-certificate assembly. Both directions
use nu=tiltedPotentialLaw(L.potential,-1,L.raw) and the same B_n, alpha and
stable limiting law. Their b witnesses are limits of the same real sequence
kappa_nu(B_n)/n, so native limit uniqueness gives equality. The stable path
probability measures coincide by IsStableClockProcessLaw.unitInterval_measure_eq.
Consequently the two small-range escape specifications have the same
probabilities at every radius and native limit uniqueness identifies C.
Thus K=-b C 2^alpha is exactly common; no numerical inequality or unproved
normalization convention replaces this equality.

The lower direction is applied to L.sortedPotentialImage; raw sorting is not
assumed. The original raw offspring mean, extreme square moment and tilt are
transported to that law. The source relative-weight tail integral proof is
shared with SelectedSpeed in the internal Lemmas/Selection/Law owner, without
another marked law or repeated integral argument. The first moment needed by
the established fixed-N a.s./L1 speed theorem is derived from source (1.10).
On the same full-capacity actual-field law, the two a.s. endpoint limits at
zero initial position have equal velocities by native uniqueness. The common
speed retains the old theorem's a.s./L1 convergence for every deterministic
initial full population. The order squeeze therefore yields

    kappa_X(log N) v_N -> K > 0,
    kappa_X(log N) (-v_N) -> -K.

Here v_N is the library's minimum-selected velocity. The original source
maximum-selected actual velocity v_N^src=-v_N^min has the negative limiting constant; this
sign is part of the theorem's second limit, not an informal renaming of K.
All stable indices 0<alpha<=2 and the original square moment remain supported.
No cross moment, original finite stable variance, additional index-one
centering, assumed matching constant or assumed matching velocity is added.

### Printed form: sufficient calibration and actual missing step

Let r_N denote the multiplier in the literal printed formulation. From the
proved raw-clock limit, a separately proved ratio
r_N/kappa_X(log N)->r>0 would give r_N*v_N^src -> -r*K. To print the source
constant C_*, one must additionally identify its actual normalization with
C_*=r*K. When r_N=kappa_X(log N) this reduces to r=1 and C_*=K; neither is
silently inferred from similar notation. The source (1.6) uses a truncated
moment of the limiting stable Y, whereas kappa_X uses the original tilted
increment X. Their ratio/calibration and (1.7)'s inverse/small-root convention
remain separate, previously documented obligations. No conditional printed
statement or assumed ratio is added to the public theorem. Independent source
normalization review can now address this exact residual without redoing
the two-sided probability or speed proof. Complete article coverage and a
first-moment replacement of (1.10) are still not claimed.

### Independent normalization review: guardrails and calibrated route

Independent review of v2 (1.6), (1.7), (3.3)–(3.6) and (1.11) confirms the
source uses the limiting Y in its printed L*, whereas the general increment
slowly-varying correction tracks X. This is a normalization obligation, not
by itself a counterexample to the source theorem. In the Gaussian example a
printed limiting variance tau² can be self-consistent with tau⁴=sigma_X²;
a mismatch against a separately chosen standard normal is not a universal
contradiction and is not used here.

Truncated second moments of X may jump or vanish near zero. Regular variation
does not supply eventual strict monotonicity. An infimum over all exact roots
need not select a diverging inverse branch: for Gaussian limiting Y,
V_Y(x) is of order x³ at zero and kappa_Y(x)=x²/V_Y(x) is of order 1/x
there. Neither continuity, existence of exact roots, nor a diverging root
selected by the printed global infimum is assumed by our theorem.

A sufficient calibrated route uses the actual positive tail clock kappa_X,
a diverging asymptotic inverse a_n with n/(a_n*kappa_X(a_n))->1, the stable
limit calibrated to that actual clock, and the positive escape constant for
an interval of radius 1/2 (full width one). For c>0, time change Y_(ct) multiplies
that constant by c; spatial scaling cY multiplies it by c^alpha. Thus the
actual b and the halfwidth-one C in our certificate yield precisely
K=-b*C*2^alpha. This identifies what a source-specific calibration must prove;
we do not silently set b=1, reuse a near-zero root, or claim that such an
inverse has already been constructed from the literal print convention.

For m=lambda*(log N)*kappa_X(log N), a correctly calibrated diverging inverse
would have a_m asymptotic to lambda^(1/(alpha+1))*log N. Consequently the
ratio of C_* a_m/m to C_*/kappa_X(log N) tends to
lambda^(-alpha/(alpha+1)), not one for arbitrary fixed lambda. This supports
the already proved sufficiently-large-fixed-lambda use of the source (3.5)
route. It does not establish the literal blanket arbitrary-lambda assertion,
nor prove that assertion false. The raw-clock theorem and its proof need none
of these unverified print identifications. No additional normalization theorem
or assumed calibration is added to the Lean statement in this checkpoint.

Common-limit checkpoint validation uses unchanged public Core
`2079106d5e4763033c525ffa618b36ef65839850`, with no dependency, toolchain,
local-path override or Core source change. The complete Research report
`.lake/mallein-speed-limit-final/report.json` records all exits zero:
11,384-job complete build (8.11 s), 60 fresh literature modules and 182
named reviewed-axiom checks (340.48 s), actual result-interface checks
(11.54 s), all three changed-module style checks (3.58 s), and four tooling
tests (0.20 s); total wall time 363.90 s.
The latest Core 205-test acceptance remains valid for its unchanged pinned
tree. Source review limitations are exactly the printed-calibration and
remaining article obligations above, not missing common-K or common-speed
inputs. No Lean source changed after the completed final verification.

Three owned inactive compile/style logs were SHA256 verified inside an archive
before their scratch paths were removed. Net saving after archive and cleanup
metadata is 76,075 bytes. Final compiler evidence, full reproduction script,
dependency pins/caches, active worktrees, isolated upgrade evidence and user
data remain. No thesis/PDF, main, old preflight, other repository or Palomar
registration changed. The next mathematical extension to review is the
first-moment restart question, separately from this closed original-(1.10)
raw-clock theorem. The pending piFinset candidate remains a later coherent
Core maintenance slice, not part of the source speed proof.

## Complete raw-clock statement audit against v2 and first-moment boundary

Rechecked the primary v2 PDF, especially Theorem 1.1 and (1.3)–(1.10),
Lemma 4.4 pp.14–15, and the actual array/cycle construction pp.18–19:
https://arxiv.org/pdf/1503.03762v2 . The mathematical argument follows that
version; published-normalization differences remain separately identified above.

### Correct original symbols and observables

The source actual velocity is v_N in (1.1). Its nu_N in sections 4.2–4.4 is
a positive comparison slope scale, not a name for the actual negative speed.
The earlier README and common-limit audit accidentally called the actual
reflected velocity nu_N; those descriptions are corrected. The Lean theorem
only uses `speed` and `-speed`, so its mathematical statement and sign never
depended on that mistaken name.

Use u_N for the formal minimum-selection speed. Reflect original child
positions ell to x=-ell: the formal minimum endpoint is the negative of the
source maximum x_n^N(1). Hence actual source v_N=-u_N and the proved limit is
kappa_X(log N)*v_N -> -K, while kappa_X(log N)*u_N -> K>0. The source
minimum x_n^N(N) corresponds to the other formal extreme, not this rank-zero
observable. Reflection preserves the absolute truncated second moment and the
absolute corridor/range events, so it does not reverse or alter the positive
escape-rate constant. It reverses position and velocity.

### Exact quantifiers: fixed N is not joint scaling

For every N>0 and every deterministic vector of N initial positions, the
formal actual field has

    M_n/n -> u_N almost surely,
    E|M_n/n-u_N| -> 0 as n -> infinity.

The second limit is eLpNorm(...,1)->0 under the probability field law; it is
ordinary L1 convergence. The later deterministic limit is

    kappa_X(log N)*u_N -> K as N -> infinity.

There is no uniform rate in N in the fixed-N statement and no joint statement
for M_(H_N) with N changing, no path-uniform convergence, no random initial
cloud in this entry, and no all-rank convergence asserted. Such diagonal or
uniform conclusions do not follow by exchanging the two limits. The actual
source maximum endpoint and deterministic full-capacity initial clouds are
covered after reflection. Source Lemma 4.4 additionally proves a common speed
for every rank, the other extreme and variational formulas, using Lemma 4.3.
Those separate all-rank/diameter/inf-sup reproductions remain open; they are
not certified by the rank-zero main entry. Theorem 1.1's printed L* multiplier
and constant retain their separate calibration obligation.

### Explicit hypothesis correspondence

| Formal input | Source condition / role |
|---|---|
| StepLaw with raw probability law, measurable potential, ordering valid a.e. | Indexed measurable representation of child points and their real increments; raw slots need not already be sorted. Dynamics are additive scalar increments after projection, not arbitrary nonlinear state updates. Multiplicities remain. |
| hne: no empty family a.s. | (1.3) nonextinction of each reproduction, preserving full N capacity. |
| hsuper: extended expected child count >1 | (1.3) supercriticality; infinite mean is allowed. |
| hb: E sum exp(-phi)=1 | (1.4) under ell=-phi. Also gives finite total exponential weight a.e., legal one-sided ordering and control of the negative part of the formal minimum child. |
| hDOA with zero centering and some norming B_n | The explicit uncentered sum convergence following (1.5); no nonzero centering sequence or hidden finite mean is supplied. Raw tilted real law is identified after sorting. |
| IsAlphaStable alpha and 0<cdf(limit,0)<1 | 0<alpha<=2 and the source two-sided positivity after reflection. Source P(Y>=0) becomes formal P(-Y<=0), so this orientation comparison does not require an atom-free boundary assumption. |
| htail | (1.9) at the actual original-increment clock: log W+phi_i>R becomes log W>R+ell_i, with weight exp(ell_i). The tail integral is <=E W=1, hence its toReal is not silently discarding an infinite integral. |
| hs: E[(ordered extreme)^2]<infinity | Exactly (1.10), since formal min phi=-source max ell. No cross weight moment or original finite spinal variance is added. |
| horder N | Choice of tie-breaking order for addresses. This is a representation choice, not an additional distributional or atomlessness hypothesis. |

The first moment for fixed-N a.s./L1 existence is derived from hs. The clock
ratio b, stable process law, C and K=-b*C*2^alpha are conclusions, not inputs.
Index one has no additional sine-centering hypothesis. Sorting/projection
transports offspring mean, extremal moment, tilt and source tail; the public
signature does not assume that an arbitrary raw law is globally sortable on
null exceptional configurations. The supplied StepLaw has one a.e. legal
domain, per the existing library interface.

### What is actually weakened in this checkpoint

SelectedCycleFirstMoment derives integrability of the same original clipped
cycle reset displacement D from E|Xi_0|<infinity and the existing lawful-row
envelope. It adds no new process. SelectedCycleSpeed.speed_le_cycle_mean
now takes that first moment instead of a square moment; all existing callers
are migrated to the same theorem. The original (1.10) main theorem is kept.
For a raw law, the existing integrable_sortedPotentialImage_firstSlot_abs
obtains this input from boundary normalization plus the one-sided
HasLeftmostFirstMoment. If Z=max ell in source orientation, the proposed
additional first moment is E[Z^-]<infinity: E[Z^+] is already controlled by
the exponential normalization. Thus which side of the first moment is meant
is explicit.

The actual-cycle truncation theorem proves, for every real cutoff b and any
set A of environments,

    E[|D|;A] <= H*b*P(A) + H*N*E[(|Xi_0|-b)_+].

No independence of A or second moment is assumed (even measurability of A
is unnecessary for this restricted-integral statement). It is an actual
same-cycle cost bound, not a hypothesis that a desired error already vanishes.
It reveals exactly what a naive truncation argument would still have to prove.

### Why the marginal L1 bound does not finish the speed extension

At A={tau>H}, P(A)<=exp(-N^delta), multiplying the above bound by the
clock would require nonnegative cutoffs making both

    kappa*H*b_N*exp(-N^delta) -> 0,
    kappa*H*N*E[(Z-b_N)_+] -> 0,  Z=|Xi_0|.

Mere L1 gives no uniform rate for the second tail. For example a nonnegative
integrable random variable may have survival function
1/(x log x (log log x)^2) for x>=exp(e), with remaining mass placed at zero;
then E[(Z-b)_+]=1/log log b above that cutoff. A vanishing first displayed
term with kappa*H->infinity forces b_N<=exp(N^delta) eventually. The second
term is then at least kappa*H*N/log(N^delta), which diverges at
H of order (log N)*kappa and kappa->infinity. This is an obstruction to this
marginal-tail bound, not a counterexample to a first-moment N-BRW theorem,
and is not presented as an admissible BRW example or as a Lean-proved speed
counterexample. Original (1.10) still supplies the proved Cauchy–Schwarz route.

### Wang restart comparison: the mechanisms are different

| Item | Mallein section 4.4 | Wang restart failure-cost route |
|---|---|---|
| Initial configuration | N roots at one location in each cycle | A selected single-root path and truncated growth trials, then a successful polynomial-size root cloud |
| Reset observation | Maximum of the reflected N-selected slice at T=min(tau,H) | Successful trial root/entry position and its translated continuation at the terminal horizon |
| Bad event information | True whole-cycle failure {tau>H}, measurable at H | An entrance/deadline event measurable at T_N=O(log N), well before the terminal horizon |
| Cost control | Full-H extremal envelope over N parent rows per generation | Truncate the selected-path costs before the deadline; fresh continuation costs after the deadline factor with its bad event |
| Proved moment budget | Current global bound uses source (1.10); present checkpoint adds integrability and marginal truncation | FirstMomentFailure proves T_N E[(X-b)_+] plus a probability-weighted continuation cost; its cost lemma itself needs no spine variance/cross moment, although historical continuation applications have their own assumptions |

Wang's useful order of limits relies on T_N/log N bounded: first let N grow
at fixed b, then let b grow using integrability. Mallein's all-N reset maximum
and its H-measurable failure event are not the same objects, and substituting
the Wang endpoint or declaring independence of post-deadline costs would be
an unproved change of model/observation. The full historical Wang theorem
also carries finite-spine-variance/cross-weight continuation assumptions;
those are not automatically Mallein's general stable (1.9). No equality of
the mechanisms or of their full hypotheses is assumed.

### Candidate source-faithful next bridge, not yet formalized

The original Mallein coupling already contains N independent ordinary-root
trials. For each fixed N and horizon, let F_i be failure of root i and q=P(F_i). On the actual selected
no-crossing event all F_i occur. Conditional on all other complete root trees,
a finite predictable set of generation-t reads in root i still has mean cost
E[Z] times its number of reads. With at most N such reads, integrating against
intersection(F_j,j!=i) would give an upper bound N E[Z] q^(N-1). Filler-root
reads have the analogous q^N bound. Summing over root labels and H generations
would retain a polynomial prefactor against the stretched-exponential product.

To turn that observation into a theorem, the *actual installed coupling's*
read addresses must be identified, assigned to their original/filler root,
and shown measurable with respect to that root's past plus all other roots'
complete information. The current unconditional trajectory-field law alone
is insufficient for this conditional factorization. Existing ordinary/strong
branching and finite predictable-batch results should be reused for that
precise enlarged-information bridge, not a new assumed independence premise.
This instantiation and the resulting uniform bad-cost bound are still open;
no first-moment full speed improvement is claimed by this checkpoint.

The Wang comparison above concerns the current library's first-moment
development of the thesis restart construction, including later proof review;
it does not attribute every later first-moment appendix argument to the
original May manuscript. The construction, later moment extension, and
source-specific continuation assumptions are distinguished rather than
asserted to be the same human proof or the same stable model.

First-moment audit checkpoint verification uses unchanged public Core
`2079106d5e4763033c525ffa618b36ef65839850`. The complete report
`.lake/mallein-first-moment-audit-final/report.json` records every exit zero:
11,386-job complete build (4.85 s), 61 fresh literature modules
and 184 named reviewed-axiom checks (488.70 s), original
result-interface checks (9.03 s), all four changed-module
style checks (2.66 s), and four tooling tests
(0.13 s). Total wall time is 505.37 s.
The original-(1.10) full raw-clock theorem and all migrated cycle-mean callers
are rechecked. The new public facts are cycle integrability and the actual
marginal-tail cost bound, not an assumed uniform failure expectation or a
first-moment full speed formula. No Lean source changed after verification.

Core source, all dependency pins/toolchain, frozen thesis/PDF, main and the
old preflight remain untouched; there is no Palomar registration. Four owned
inactive compile/style logs were archived and SHA256 verified before removing
their old paths. Net saving including archive and cleanup metadata is
192,787 bytes. Final proof/compiler evidence, exact reproduction script,
required caches, active worktrees, isolated upgrade records and user data remain.

## Observed-event sampling and the remaining cycle-cost bridge (2026-12-04)

Core PR #24, merged as `6323d8115e452424d9f164d5f2e4bab7edbdc5ae`,
proves `map_countableChoice_restrict_of_indep`. If a countably ranged index
is chosen using a sigma-algebra G, the indices used on A in G have common
observation law nu and are individually independent of G, then

    (P restricted to A).map(selected observation) = P(A) * nu.

The abstract theorem needs no moments, standard-Borel hypothesis, mutual
independence of the observation family, or probability/finite-measure
assumption beyond its explicit independence premises. The BRW field version
`stepFieldLaw_predictableAddress_map_restrict` derives independence from the
actual product coordinate geometry. Freshness is required only on A, not
outside it. The old fixed-generation entry now derives from this theorem;
its separate long partition proof was removed. Both existing endpoint
first-moment/predictable-lineage production callers rebuilt. A regression
conditions on a complete other-root event, deliberately chooses an inspected
coordinate outside that event, and obtains the exact nonnegative cost integral
using native Mathlib measure transport. Full Core CI passed all 206 tests.

For the next source instantiation, keep the existing coupled field V in
`SelectedLower.measure_noCrossing_le`. By
`restartedRealPositionTrajectoryField` and
`restartedRealPositionNSelectedBRWField`, this is the consistently assembled
rank-installed field. Its definition is valid at every generation; capacity
limits the comparison through overflow, not the definition of its reads.
No extra process, time reindexing, or independence of the actual cycle failure
from its own steps is justified or needed by the sampling theorem.

For a source root r and generation k, the inspected coordinate set can be

    {(s,u) : length(u) < k or s != r}.

It contains the complete other-root fields and the current global past.
A fresh source read at depth at least k is outside this set when its source
root is r. Apply the restricted sampling law on the intersection of the
other-root failures, the selected-parent event, and this source-root event.
This gives the one-read mean factor; selected parents and source-root choices
may remain dependent on the inspected information.

The unfinished work is concrete: identify each actual selected-parent read
with the existing `rankInstalledBlockChoice` evaluation, instantiate its
past-measurable fibers and freshness, and transport the cycle mark through
the existing selected-parent batch map with the required pointwise trajectory
identification. A marginal field/trajectory law alone does not prove this
joint assertion. Then sum the conditional read costs over the actual finite
selected populations and source roots. If the N independent original-root
failures have probability at most q_N, the proposed bound is

    E[abs(cycle displacement); actual failure]
      <= 2 * H * N^2 * E_mu[abs(value' step 0)] * q_N^(N-1).

This displayed bound is a remaining target, not a theorem in the current
library. Ordinary-root and fallback-root terms respectively retain N-1 and
N other-root failure factors. Their event inclusions must use the existing
absorbed-growth witnesses at the actual deadline. The original (1.10) speed
theorem remains the proved public result; no first-moment full-speed
extension is claimed.

CI maintenance in this checkpoint keeps the same fixed Mathlib/toolchain
revisions. The old main run skipped dependency-artifact download because no
unexpired `mathlib-build` artifact was available, hence rebuilt Mathlib.
Research now falls back to Mathlib's native `lake exe cache get`; full proof
checks still run after cache restoration. Feature branches use the complete
PR gate, with main-push and manual checks retained, avoiding duplicate
feature-push/PR builds of the same tree.
