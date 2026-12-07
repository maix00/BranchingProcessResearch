module
public import BranchProc.Probability.Distributions.Stable.Gaussian.Basic
public import BranchProc.Probability.Distributions.Stable.Domain.Attraction
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Basic
public import Mathlib.Probability.CDF

/-!
# Independent Gaussian obstruction to literal (1.7)

## Public declarations

- `LiteratureProofTest.Mallein2018Stable.Normalization.GaussianObstruction`:
  every centered Gaussian of positive variance is stable, has mass on both
  sides of zero and attracts itself in the usual sense, but the literal
  all-positive exact-root infima tend to zero and cannot normalize that limit.

Mallein, N-Branching random walk with α-stable spine, arXiv:1503.03762v2,
(1.6)–(1.7), p.2, also author-hosted revision dated 2015-09-15.
This refutes the preliminary normalizer equivalence, not a correctly normalized
speed theorem. No full offspring model is claimed as part of this target.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.Normalization
open BranchProc.ProbabilityTheory
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Topology _root_.NNReal

def GaussianObstruction : Prop :=
  ∀ (v : ℝ≥0), v ≠ 0 →
    let μ := gaussianReal 0 v
    let B := fun n : ℕ => sInf {x : ℝ | 0 < x ∧ stableScaleTime 2 μ x = (n : ℝ)}
    IsAlphaStable 2 μ ∧ (0 < cdf μ 0 ∧ cdf μ 0 < 1) ∧
      IsInDomainOfAttraction μ μ ∧ Tendsto B atTop (𝓝 0) ∧
      ¬ IsInDomainOfAttractionAlong μ μ B (fun _ => 0)

end LiteratureProofTest.Mallein2018Stable.Normalization
