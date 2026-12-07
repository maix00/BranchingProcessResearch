/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import Mathlib.Probability.CDF
public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Basic
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.ManyToOne.Event
public import BranchProc.Probability.BranchingRandomWalk.Spine.RandomWalk.IncrementProcess
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.RelativeWeight
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility

/-!
# Independent original-coordinate statement of the stable survival lower bound

B. Mallein, arXiv:1503.03762v2, Lemma 3.4, pp.10–11, reflected to exp(−x).
This fixes natural offspring slots and real displacements. It imports only
foundational definitions and probability laws, not the finished barrier theorem.
The statement uses the original increment clock κ_X. Equality with the printed
limiting-law clock is not an assumption or an asserted conclusion.

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.SurvivalLower.Statement`: the eventual exponential
  lower estimate, with all normalization, attraction, tail and scale premises
  explicit. No second-moment envelope, denominator or endpoint box is input.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.SurvivalLower
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.RandomWalk
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.ENNReal _root_.Topology

def Statement : Prop :=
  ∀ (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    {limit : Measure ℝ} [IsProbabilityMeasure limit] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : letI := tiltedPotentialLaw_isProbability realPotential μ hb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw realPotential (-1) μ) limit B (fun _ => 0))
    (_hStable : IsAlphaStable α limit) (_hcdf : 0 < cdf limit 0 ∧ cdf limit 0 < 1)
    (_htail : Tendsto (fun R => stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ) R *
      (∫⁻ ξ, ∑' i, realizedPotentialWeight realPotential (-1) ξ i *
        (if R < relativeSpinalWeight realPotential (ξ,i) then 1 else 0) ∂μ).toReal) atTop (𝓝 0)),
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ) (B n)/(n : ℝ)) atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α limit unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α limit (P : Measure _) C ∧
          ∀ θ : ℝ, 0 < θ → ∀ (scale : ℕ → ℝ), Tendsto scale atTop atTop →
          Tendsto (fun n => scale n*stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ)
            (scale n)/n) atTop (𝓝 1) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
            ENNReal.ofReal (Real.exp
              (-(((-d*C*2^α)/θ)^(1/α)+ε)*scale n)) ≤
              offspringFieldLaw μ (hasPathHistoryIn realPotential n 0
                {h | ∀ j : Fin (n+1), h j ≤ (θ*scale n/n)*j})

end LiteratureProofTest.Mallein2018Stable.SurvivalLower
