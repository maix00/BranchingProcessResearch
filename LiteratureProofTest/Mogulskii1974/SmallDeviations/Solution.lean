module
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Normal.ContinuousBoundary

public import LiteratureProofTest.Mogulskii1974.SmallDeviations.Challenge
import BranchProc.Probability.Process.Levy.DomainOfAttraction.PathClass.Rate

/-!
# Relative M-class inner and outer rates with source index-one and inverse-clock conditions from Core

## Public declarations

* `LiteratureProofTest.Mogulskii1974.SmallDeviations.FiniteVarianceCorridor_solution`: finite-variance continuous-corridor rate.

* `LiteratureProofTest.Mogulskii1974.SmallDeviations.solution`: proves the explicit source target using the production result.

A. A. Mogulskii, Small deviations in the sample function space, Theorem 4, §5, p.765 (1974); DOI 10.1137/1119081. No mathematical proof is duplicated.
-/
@[expose] public section
namespace LiteratureProofTest.Mogulskii1974.SmallDeviations
open BranchProc BranchProc.ProbabilityTheory
open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.BigOperators _root_.Topology _root_.ENNReal _root_.NNReal
open BranchProc.Skorokhod BranchProc.Skorokhod.PathClass.StepCorridor
open BranchProc.ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability

theorem solution : Statement := by
  unfold Statement
  exact BranchProc.ProbabilityTheory.HasIndepIncrements.approximableSet_innerOuterRate_of_stable_attraction

/-- Mogulskii Theorem 3, continuous-boundary specialization, terminal-left endpoint. -/
theorem FiniteVarianceCorridor_solution : FiniteVarianceCorridor := by
  unfold FiniteVarianceCorridor
  intro ν hν scale hscale hsmall hmean hvariance lower upper hwidth hlower hupper
  dsimp only
  have h := BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.centeredFiniteVariance_sourceRelativeContinuousBoundaryProbabilityRate
    (BranchProc.Asymptotics.IsSmallDeviationScale.of_tendsto hscale hsmall) hmean hvariance lower upper hwidth hlower hupper
  apply h.2.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  congr 3
  simp only [BranchProc.ProbabilityTheory.iidSequenceLaw]
  apply congrArg (Measure.infinitePi (fun _ : ℕ => ν))
  ext ξ
  simp only [Skorokhod.PathClass.StepCorridor.relativeContinuousBoundaryCorridorSet,
    Set.mem_inter_iff, Skorokhod.PathClass.StepCorridor.continuousBoundaryCorridorSet,
    Set.mem_ofPred_eq]
  have hpath : BranchProc.ProbabilityTheory.RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n ξ ∈ Skorokhod.terminalLeftPathSpace :=
    Skorokhod.terminalLeftPath_mem_space _
  have hzero : BranchProc.ProbabilityTheory.RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n ξ ⊥ = 0 := by
    rw [BranchProc.ProbabilityTheory.RandomWalk.terminalLeftNormalizedStepCadlagPathIcc_apply_of_ne_top]
    · simp [BranchProc.ProbabilityTheory.RandomWalk.normalizedStepPath]
    · norm_num [unitInterval]
  have hv (t : unitInterval) :
      BranchProc.ProbabilityTheory.RandomWalk.terminalLeftNormalizedStepCadlagPathIcc scale n ξ t =
        (scale n)⁻¹ * ∑ k ∈ Finset.range
          (if t = ⊤ then n - 1 else ⌊(n : ℝ) * (t : ℝ)⌋₊), ξ k := by
    by_cases ht : t = ⊤
    · subst t
      simpa [AdditivePath.displacement] using
        BranchProc.ProbabilityTheory.RandomWalk.terminalLeftNormalizedStepCadlagPathIcc_apply_top scale hn ξ
    · rw [BranchProc.ProbabilityTheory.RandomWalk.terminalLeftNormalizedStepCadlagPathIcc_apply_of_ne_top scale n ξ ht]
      simp [ht, BranchProc.ProbabilityTheory.RandomWalk.normalizedStepPath, AdditivePath.displacement]
  simp only [hpath, hzero, true_and, hv]

end LiteratureProofTest.Mogulskii1974.SmallDeviations
