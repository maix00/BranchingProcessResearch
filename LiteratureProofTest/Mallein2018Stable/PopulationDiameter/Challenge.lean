/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.Repair
public import BranchProc.Combinatorics.BranchingWalk.Step.Ordering.ByPotential
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Lemma 4.3: PopulationDiameter

## Public declarations

- `LiteratureProofTest.Mallein2018Stable.PopulationDiameter.DiameterTail`: Uniform quantitative diameter tail for every deterministic full initial cloud.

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

def DiameterTail : Prop :=
  ∀ (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ],
    HasBoundaryNormalization realPotential μ → μ nonemptySupport = 1 →
    μ (orderedBySteps realPotential) = 1 →
    (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ →
    Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ initial : Fin N → ℝ,
      ∀ y : ℝ, 1 ≤ y → ∀ n : ℕ,
      C*(Real.log (N : ℝ)+Real.log y) ≤ (n : ℝ) →
      generationEnvironmentLaw μ N {ω | ∃ i j,
        y ≤ measurableRepairedInfiniteOffspringRun n (initial,ω) i -
          measurableRepairedInfiniteOffspringRun n (initial,ω) j} ≤
        ENNReal.ofReal (C*((N : ℝ)*(Real.log (N : ℝ)+Real.log y)/y)^2)

end LiteratureProofTest.Mallein2018Stable.PopulationDiameter
