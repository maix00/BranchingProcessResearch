module
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.Speed

public import LiteratureProofTest.Wang2026AsymptoticSpeed.TrajectoryAndSpeed.Challenge
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.L2Limit

/-!
# Original centered L2 trajectory limit, all initial exponents and original stronger moments from Core

## Public declarations

* `LiteratureProofTest.Wang2026AsymptoticSpeed.TrajectoryAndSpeed.SpeedLimit_solution`: Wang Theorem 1.2, original moment hypotheses specialized from the weaker production speed theorem.

* `LiteratureProofTest.Wang2026AsymptoticSpeed.TrajectoryAndSpeed.solution`: proves the explicit source target using the production result.

WANG Yiyang, Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring, unpublished Fudan dissertation (2026), Theorem 1.1. No mathematical proof is duplicated.
-/
@[expose] public section
namespace LiteratureProofTest.Wang2026AsymptoticSpeed.TrajectoryAndSpeed
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open BranchProc BranchProc.ProbabilityTheory
open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.Topology _root_.ENNReal
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation

theorem solution : Statement := by
  unfold Statement
  exact BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.tendsto_eLpNorm_two_selectedPopulationEndpoint_div_sub

/-- Wang Theorem 1.2, original moment hypotheses specialized from the weaker production speed theorem. -/
theorem SpeedLimit_solution : SpeedLimit := by
  unfold SpeedLimit
  intro L hμ hsuper hne hnorm hcross hfirst hfour σ hσ hspine
  have hsq : Integrable (fun x : ℝ => x ^ 2)
      (tiltedPotentialLaw realPotential (-1) L.sortedPotentialImage) :=
    Integrable.of_integral_ne_zero (by rw [hspine.2]; exact pow_ne_zero 2 hσ.ne')
  rw [L.tiltedPotentialLaw_sortedPotentialImage] at hsq
  exact BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.exists_speed_with_logSq_limit
    L hne hnorm (hcross.hasSpinalWeightTail L.potential L.raw hnorm hsq) hfirst hσ hspine

end LiteratureProofTest.Wang2026AsymptoticSpeed.TrajectoryAndSpeed
