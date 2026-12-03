/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Stable.Normalization
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.SmallScale

/-!
# Internal source-scale adaptation for Mallein v2 Lemma 2.6

`clock_of_sourceScale` and `clock_and_strictTail_of_sourceScale` compose the existing Core source
reindexing and smaller-scale clock theorems with the non-strict tail (2.5).
It is shared proof support, not another probability-law or rate interface.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 2.6, pp. 6–7, (2.5), with the divergent-scale
convention in Theorem 2.3, p. 5. The raw increment-based clock and its
normalization caveat are retained in the public callers.
-/

namespace LiteratureProofTest.Mallein2018Stable
open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology

lemma clock_of_sourceScale
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B scale : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ)
    (hsmall : Asymptotics.IsSmallDeviationScale scale B) :
    Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) / (n : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, B', hsmall', _⟩ :=
    RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.exists_source_reindexed_mogulskii_data
      hsmall hStable hDOA
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
      (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable)
  have hrate := tendsto_stableSmallDeviationRate_zero_of_slowVariation
    hsmall'.stableNorming.2.1 hsmall'.stableNorming.2.2 hsmall'.scale_tendsto_atTop
    hsmall'.scale_div_normalization_tendsto_zero hStable.alpha_pos hStable.alpha_le_two hslow
  have hclock : Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) / (n : ℝ))
      atTop (𝓝 0) := by
    unfold stableSmallDeviationRate at hrate
    simpa only [stableScaleTime, div_div, mul_comm] using hrate
  exact hclock

lemma clock_and_strictTail_of_sourceScale
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B scale : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ)
    (hsmall : Asymptotics.IsSmallDeviationScale scale B)
    (htail : Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
      ν.real {z | (n : ℝ) ≤ z.2}) atTop (𝓝 0)) :
    Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) / (n : ℝ))
      atTop (𝓝 0) ∧
    Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
      ν.real {z | (n : ℝ) < z.2}) atTop (𝓝 0) := by
  have hclock := clock_of_sourceScale ν hDOA hStable hsmall
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
    (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable)
  have hκ := (stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hStable.alpha_pos hStable.alpha_le_two hslow).comp hsmall.tendsto_atTop
  have hstrictTail : Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
      ν.real {z | (n : ℝ) < z.2}) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ htail
    · filter_upwards [hκ.eventually_ge_atTop 0] with n hn
      exact mul_nonneg hn measureReal_nonneg
    · filter_upwards [hκ.eventually_ge_atTop 0] with n hn
      exact mul_le_mul_of_nonneg_left
        (measureReal_mono (fun z (hz : (n : ℝ) < z.2) => hz.le)) hn
  exact ⟨hclock, hstrictTail⟩

end LiteratureProofTest.Mallein2018Stable
