/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Stable.Normalization

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.TerminalStep
public import BranchProc.Probability.Process.RandomWalk.Path.Skorokhod.TerminalLeft.ContinuousBoundary
import all LiteratureProofTest.Mallein2018Stable.Lemmas.Clock

/-!
# Completing the nth joint observation in Mallein's corridor event

## Public declarations

- `LiteratureProofTest.Mallein2018Stable.TerminalStep.globalCutoff_fullGrid_ge_terminalLeft_mul_last`:
  the all-n closed-grid event with marks ≤n dominates the margin-protected
  terminal-left prefix with marks ≤n through n−1, times the original joint
  probability {|X|≤εa_n, ξ≤n} of the final observation.
- `LiteratureProofTest.Mallein2018Stable.TerminalStep.terminalFactor_log_cost_tendsto_zero`:
  that factor tends to one and has zero logarithmic cost at the source
  normalization κ_ν(a_n)/n. No increment/mark independence or moment is added.

This is endpoint bookkeeping for B. Mallein, arXiv:1503.03762v2, Lemma 2.6,
pp.6–7, not the whole moving-boundary estimate. The source cutoff n is kept
on every observation. Non-strict tail (2.5) remains in the existing full-
prefix proofs. The finite endpoint comparison needs no tail condition;
the logarithmic endpoint cost uses scalar attraction and the small-deviation
scale, for every stable index 0<α≤2. Boundary continuity is imposed only
on [0,1], and the required prefix-event measurability is proved rather
than added as a source premise. The shared analytical dependencies are
Core's deterministic terminal comparison and joint-law prefix independence.
No separate process or within-observation independence is introduced.
-/

@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.TerminalStep
open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.RandomWalk
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
open BranchProc.Skorokhod.PathClass.StepCorridor
set_option backward.isDefEq.respectTransparency false

/-- Complete the actual nth step while keeping the common global cutoff n. -/
theorem globalCutoff_fullGrid_ge_terminalLeft_mul_last (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (scale : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (lower upper : ℝ → ℝ)
    (hl : Continuous (fun t : unitInterval => lower t))
    (hu : Continuous (fun t : unitInterval => upper t))
    (ε : ℝ) (hscale : 0 < scale n) :
    (iidSequenceLaw ν {ω : ℕ → ℝ × ℝ |
        (∀ t : unitInterval,
          lower t + ε < terminalLeftNormalizedStepCadlagPathIcc scale n (fun j => (ω j).1) t ∧
          terminalLeftNormalizedStepCadlagPathIcc scale n (fun j => (ω j).1) t < upper t - ε) ∧
        ∀ j < n - 1, (ω j).2 ≤ (n : ℝ)}) *
      ν {z | |z.1| ≤ ε * scale n ∧ z.2 ≤ (n : ℝ)} ≤
    iidSequenceLaw ν {ω : ℕ → ℝ × ℝ |
      InClosedCorridorOnGrid scale n lower upper (fun j => (ω j).1) ∧
      ∀ j < n, (ω j).2 ≤ (n : ℝ)} := by
  apply SmallDeviation.Marked.measure_closedGrid_ge_terminalLeft_mul_last
    ν scale hn lower upper ε (n : ℝ) hscale
  let l : C(unitInterval, ℝ) := ⟨fun t => lower t + ε, hl.add continuous_const⟩
  let u : C(unitInterval, ℝ) := ⟨fun t => upper t - ε, hu.sub continuous_const⟩
  have hm := measurableSet_terminalLeftNormalizedStepCadlagPathIcc_preimage_relativeContinuousBoundaryCorridorSet
    l u scale n
  have ho : Measurable (fun ω : ℕ → ℝ × ℝ => fun j => (ω j).1) :=
    measurable_pi_iff.mpr fun j => measurable_fst.comp (measurable_pi_apply j)
  have heq : {ω : ℕ → ℝ × ℝ | ∀ t : unitInterval,
      lower t + ε < terminalLeftNormalizedStepCadlagPathIcc scale n (fun j => (ω j).1) t ∧
      terminalLeftNormalizedStepCadlagPathIcc scale n (fun j => (ω j).1) t < upper t - ε} =
      {ω : ℕ → ℝ × ℝ | terminalLeftNormalizedStepCadlagPathIcc scale n (fun j => (ω j).1) ∈
        relativeContinuousBoundaryCorridorSet l u} := by
    ext ω
    constructor
    · intro hp
      refine ⟨?_, ?_, hp⟩
      · exact BranchProc.Skorokhod.terminalLeftPath_mem_space _
      · rw [terminalLeftNormalizedStepCadlagPathIcc_apply_of_ne_top scale n _
          (ne_of_lt (show (⊥ : unitInterval) < ⊤ by norm_num [unitInterval]))]
        simp [normalizedStepPath]
    · intro hp
      exact hp.2.2
  rw [heq]
  exact hm.preimage ho

/-- The extra final observation has zero normalized logarithmic cost.
Only the source scale is needed here; tail (2.5) remains a prerequisite of
the preceding whole-prefix estimate, not of one terminal observation. -/
theorem terminalFactor_log_cost_tendsto_zero
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B scale : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ)
    (hsmall : Asymptotics.IsSmallDeviationScale scale B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (stableScaleTime α (ν.map Prod.fst) (scale n) / (n : ℝ)) *
      Real.log ((ν {z | |z.1| ≤ ε * scale n ∧ z.2 ≤ (n : ℝ)}).toReal))
      atTop (𝓝 0) := by
  have hκ := clock_of_sourceScale ν hDOA hStable hsmall
  have hscale := hsmall.tendsto_atTop
  have hp : Tendsto (fun n => ν {z | |z.1| ≤ ε * scale n ∧ z.2 ≤ (n : ℝ)})
      atTop (𝓝 1) := by
    simpa only [measure_univ] using
      SmallDeviation.Marked.tendsto_measure_abs_fst_le_and_snd_le ν
        (fun n => ε * scale n) (fun n => (n : ℝ))
        (hscale.const_mul_atTop hε) tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n => (ν {z | |z.1| ≤ ε * scale n ∧ z.2 ≤ (n : ℝ)}).toReal)
      atTop (𝓝 1) := by
    simpa only [ENNReal.toReal_one, Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hp
  simpa only [Real.log_one, mul_zero] using hκ.mul (hr.log one_ne_zero)

end LiteratureProofTest.Mallein2018Stable.TerminalStep

#print axioms LiteratureProofTest.Mallein2018Stable.TerminalStep.globalCutoff_fullGrid_ge_terminalLeft_mul_last
#print axioms LiteratureProofTest.Mallein2018Stable.TerminalStep.terminalFactor_log_cost_tendsto_zero
