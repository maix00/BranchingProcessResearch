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
open BranchProc.ProbabilityTheory.BranchingRandomWalk BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped Classical Topology ENNReal
namespace LiteratureProofTest.Mallein2019CriticalRate.Profile
noncomputable local instance sourceAddressOrder : LinearOrder (RootIndexed.TreeNode ℕ ℕ) :=
  RootIndexed.addressLinearOrder ℕ ℕ
/-- Repaired source-sign statement of Theorem 4.2: add a one-sided cubic
little-o modulus at the endpoint; arbitrary positive continuous profiles
are not asserted. -/
def RepairedProfileLimit : Prop :=
  ∀ (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (_hb : HasBoundaryNormalization realPotential μ)
    (_hne : μ nonemptySupport = 1)
    (_hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (_hcenter : ∫ x, x ∂tiltedPotentialLaw realPotential (-1) μ = 0)
    (_hsq : Integrable (fun x : ℝ => x^2) (tiltedPotentialLaw realPotential (-1) μ))
    (_hmark : (∫⁻ ξ, ∑' i, realizedPotentialWeight realPotential (-1) ξ i *
       ENNReal.ofReal ((relativeSpinalWeight realPotential (ξ,i))^2) ∂μ) < ∞)
    (h : C(unitInterval, ℝ)) (_hpos : ∀ t, 0 < h t)
    (_hbound : ∀ L > (0:ℝ), ∃ r > (0:ℝ), ∀ t : unitInterval,
      1-r < (t:ℝ) → h 1-h t ≤ L*(1-(t:ℝ))^(1/3:ℝ)),
    let σ2 := ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ
    let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
    let φ := fun n k : ℕ => ⌊Real.exp (a n*h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
    let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
    let g := h 0 - (Real.pi^2/2*σ2) *
      (∫ s in (0:ℝ)..1, h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
    ∀ᵐ ω ∂(RootIndexed.stepFieldLaw (Root:=ℕ) μ),
      let S := fun n : ℕ => RootIndexed.selectedPopulationTotalizedWithCapacity (φ n) (roots n)
        (fun _=>0) id id n ω
      let v := fun p : RootIndexed.TreeNode ℕ ℕ => RootIndexed.position (fun _=>0) id ω p.1 p.2
      Tendsto (fun n : ℕ => (if hs : (S n).Nonempty then -(S n).inf' hs v else 0)/a n)
        atTop (𝓝 g) ∧
      Tendsto (fun n : ℕ => (if hs : (S n).Nonempty then -(S n).sup' hs v else 0)/a n)
        atTop (𝓝 (g-h 1))

end LiteratureProofTest.Mallein2019CriticalRate.Profile
