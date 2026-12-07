/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import LiteratureProofTest.Mallein2018Stable.PopulationDiameter.Challenge
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Diameter

/-!
# Lemma 4.3: PopulationDiameter source specialization

## Public declarations

- `LiteratureProofTest.Mallein2018Stable.PopulationDiameter source specialization.diameterTail`: Uniform quantitative diameter tail for every deterministic full initial cloud.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.3, pp.13–15. Positions are negated
and ranks reversed for left selection. Source (1.3), (1.4), (1.10)
remain explicit; no stable-attraction clock is involved.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.PopulationDiameter
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.Filter
open scoped ENNReal Topology

theorem diameterTail : DiameterTail := by
  intro μ hμ hb hne ho hm hi
  have hs : ∀ᵐ ξ ∂μ, Step.IsSiblingClosed ξ := by
    filter_upwards [(mem_ae_iff_prob_eq_one (orderedBySteps_measurable realPotential)).mpr ho]
      with ξ hξ
    exact hξ.isSiblingClosed
  exact exists_infiniteOffspringRun_diameter_tail_bound μ hb hne hs hm hi

end LiteratureProofTest.Mallein2018Stable.PopulationDiameter

#print axioms LiteratureProofTest.Mallein2018Stable.PopulationDiameter.diameterTail
