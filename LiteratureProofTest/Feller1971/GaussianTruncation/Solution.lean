module

public import LiteratureProofTest.Feller1971.GaussianTruncation.Challenge
import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Normal.BlockTail

/-!
# Gaussian-domain truncation consequence; not the full attraction criterion from Core

## Public declarations

* `LiteratureProofTest.Feller1971.GaussianTruncation.solution`: proves the explicit source target using the production result.

W. Feller, An Introduction to Probability Theory and Its Applications, II, 2nd ed. (1971), XVII.5 Theorem 2. No mathematical proof is duplicated.
-/
@[expose] public section
namespace LiteratureProofTest.Feller1971.GaussianTruncation
open BranchProc BranchProc.ProbabilityTheory
open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.Topology _root_.ENNReal
open BranchProc.ProbabilityTheory.RandomWalk

theorem solution : Statement := by
  unfold Statement
  intro ν hν normalization h _ radiusMultiplier hr
  exact BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Normal.tendsto_nat_mul_abs_truncatedIncrementMean_div_scale_zero_of_gaussian h hr

end LiteratureProofTest.Feller1971.GaussianTruncation
