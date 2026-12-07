module

public import BranchProc.Probability.Distributions.DomainOfAttraction.Basic
public import BranchProc.Probability.Distributions.Stable.Gaussian.Basic
public import BranchProc.Probability.Process.RandomWalk.Path.Truncation.Normalized

/-!
# Gaussian-domain truncation consequence; not the full attraction criterion

## Public declarations

* `LiteratureProofTest.Feller1971.GaussianTruncation.Statement`: independent explicit mathematical target.

W. Feller, An Introduction to Probability Theory and Its Applications, II, 2nd ed. (1971), XVII.5 Theorem 2. This statement is separate from the completed production proof.
-/

@[expose] public section
namespace LiteratureProofTest.Feller1971.GaussianTruncation
open BranchProc BranchProc.ProbabilityTheory
open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.Topology _root_.ENNReal
open BranchProc.ProbabilityTheory.RandomWalk

def Statement : Prop :=
  ∀ {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {normalization : ℕ → ℝ} (h : IsInDomainOfAttractionAlong ν
      (gaussianReal 0 1) normalization (fun _ => 0))
    (hnormalization : ∀ n, 0 < n → 0 < normalization n)
    {radiusMultiplier : ℝ} (hradius : 0 < radiusMultiplier),
  Tendsto (fun n : ℕ => (n : ℝ) *
      |truncatedIncrementMean ν (radiusMultiplier * normalization n)| /
        normalization n) atTop (nhds 0)

end LiteratureProofTest.Feller1971.GaussianTruncation
