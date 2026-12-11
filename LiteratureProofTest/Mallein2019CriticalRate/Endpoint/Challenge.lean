/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.RootIndexed
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.Basic
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.RelativeWeight
public import BranchProc.Combinatorics.UlamHarris.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Interval
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
open BranchProc BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped Classical Topology ENNReal
namespace LiteratureProofTest.Mallein2019CriticalRate.Endpoint
noncomputable local instance sourceAddressOrder : LinearOrder (RootIndexed.TreeNode ℕ ℕ) :=
  RootIndexed.addressLinearOrder ℕ ℕ
/-- Independent normalized source-sign statement of Theorem 1.1 (1.5–1.6).
The law is reflected, so the source right-selection extrema are the negatives
of the reflected left-selection minimum and maximum. Canonical predictable ties. -/
def CriticalRateLimit : Prop :=
  ∀ (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (_hb : HasBoundaryNormalization realPotential μ)
    (_hne : μ nonemptySupport = 1)
    (_hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (_hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (_hsq : Integrable (fun x : ℝ => x^2) (tiltedPotentialLaw realPotential (-1) μ))
    (_hmark : (∫⁻ ξ, ∑' i, realizedPotentialWeight realPotential (-1) ξ i *
       ENNReal.ofReal ((relativeSpinalWeight realPotential (ξ,i))^2) ∂μ) < ∞)
    (b : ℝ) (_hbpos : 0 < b),
    let σ2 := ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ
    let φ := fun n : ℕ => ⌊Real.exp (b*(n:ℝ)^(1/3:ℝ))⌋₊
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      let S := fun n => RootIndexed.selectedPopulationTotalizedWithCapacity φ {0} (fun _=>0) id id n ω
      let v := fun p : RootIndexed.TreeNode ℕ ℕ => RootIndexed.position (fun _=>0) id ω p.1 p.2
      Tendsto (fun n : ℕ => (if hs : (S n).Nonempty then -(S n).inf' hs v else 0)/(n:ℝ)^(1/3:ℝ))
        atTop (𝓝 (-(3*Real.pi^2*σ2/(2*b^2)))) ∧
      Tendsto (fun n : ℕ => (if hs : (S n).Nonempty then -(S n).sup' hs v else 0)/(n:ℝ)^(1/3:ℝ))
        atTop (𝓝 (-(3*Real.pi^2*σ2/(2*b^2)+b)))

end LiteratureProofTest.Mallein2019CriticalRate.Endpoint
