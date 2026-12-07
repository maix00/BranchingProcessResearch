/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import LiteratureProofTest.Mallein2018Stable.DiameterSpeed.Challenge
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Diameter
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.CommonSpeed
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.Variational

/-!
# Source specialization of the selected-population diameter and common speed

## Public declarations

- `LiteratureProofTest.Mallein2018Stable.DiameterSpeed.diameterTail`:
  the explicit Lemma 4.3 target, including the uniform logarithmic time threshold.
- `LiteratureProofTest.Mallein2018Stable.DiameterSpeed.commonSpeed`:
  the explicit Lemma 4.4 target, including every initial cloud, every rank,
  a.s./L¹ convergence and both zero-start variational identities.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemmas 4.3–4.4, pp.13–15. Specializations of Core;
no independent production proof or additional moment condition is introduced.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.DiameterSpeed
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

theorem commonSpeed : CommonSpeed := by
  intro μ hμ hb hne ho hm hi N hN
  obtain ⟨v,hv⟩ := repairedInfiniteOffspringRun_allRanks_ae_and_L1_speed hN μ hb hne ho hm hi
  have hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ :=
    ((memLp_two_iff_integrable_sq ((value'_measurable 0).aestronglyMeasurable)).mpr hi).integrable (by norm_num) |>.norm
  exact ⟨v,hv,
    speed_eq_sInf_normalizedMaximumMean hN μ hb hne ho hslot ((hv (fun _ => 0)).2 ⟨N-1,by omega⟩),
    speed_eq_sSup_normalizedMinimumMean hN μ hb hne ho hslot ((hv (fun _ => 0)).2 ⟨0,hN⟩)⟩

end LiteratureProofTest.Mallein2018Stable.DiameterSpeed

#print axioms LiteratureProofTest.Mallein2018Stable.DiameterSpeed.diameterTail
#print axioms LiteratureProofTest.Mallein2018Stable.DiameterSpeed.commonSpeed
