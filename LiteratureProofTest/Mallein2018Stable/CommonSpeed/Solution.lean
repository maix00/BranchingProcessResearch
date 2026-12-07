/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import LiteratureProofTest.Mallein2018Stable.CommonSpeed.Challenge
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.CommonSpeed
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.Variational

/-!
# Lemma 4.4 (4.4)–(4.5): CommonSpeed source specialization

## Public declarations

- `LiteratureProofTest.Mallein2018Stable.CommonSpeed source specialization.CommonSpeed source specialization`: One a.s./L¹ speed for every rank and deterministic full initial cloud, with both zero-start variational formulas.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.4 (4.4)–(4.5), pp.13–15. Positions are negated
and ranks reversed for left selection. Source (1.3), (1.4), (1.10)
remain explicit; no stable-attraction clock is involved.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.CommonSpeed
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.Filter
open scoped ENNReal Topology

theorem commonSpeed : CommonSpeed := by
  intro μ hμ hb hne ho hm hi N hN
  obtain ⟨v,hv⟩ := repairedInfiniteOffspringRun_allRanks_ae_and_L1_speed hN μ hb hne ho hm hi
  have hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ :=
    ((memLp_two_iff_integrable_sq ((value'_measurable 0).aestronglyMeasurable)).mpr hi).integrable (by norm_num) |>.norm
  exact ⟨v,hv,
    speed_eq_sInf_normalizedMaximumMean hN μ hb hne ho hslot ((hv (fun _ => 0)).2 ⟨N-1,by omega⟩),
    speed_eq_sSup_normalizedMinimumMean hN μ hb hne ho hslot ((hv (fun _ => 0)).2 ⟨0,hN⟩)⟩

end LiteratureProofTest.Mallein2018Stable.CommonSpeed

#print axioms LiteratureProofTest.Mallein2018Stable.CommonSpeed.commonSpeed
