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
# Independent statements of the same-population diameter and common speed

## Public declarations

- `LiteratureProofTest.Mallein2018Stable.DiameterSpeed.DiameterTail`:
  for n≥C(log N+log y), P(D_n≥y)≤C[N(log N+log y)/y]²,
  uniformly in N≥2, y≥1 and the initial cloud.
- `LiteratureProofTest.Mallein2018Stable.DiameterSpeed.CommonSpeed`:
  every rank, from every deterministic full initial cloud, has one common
  a.s./L¹ speed; at zero start, v=inf E[max X_n]/n=sup E[min X_n]/n.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.3 and Lemma 4.4 (4.4)–(4.5), pp.13–15.
The source chooses rightmost children; negating positions and reversing
ranks gives the left-selection statements below. In particular the source
minimum supremum becomes the left-selection maximum infimum. Only (1.3),
(1.4), (1.10) are used; stable attraction and (1.9) are not required.
The measurable repaired recursion agrees almost surely with the actual
legal offspring recursion by the existing Core repair/law identification.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.DiameterSpeed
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

def CommonSpeed : Prop :=
  ∀ (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ],
    HasBoundaryNormalization realPotential μ → μ nonemptySupport = 1 →
    μ (orderedBySteps realPotential) = 1 →
    (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ →
    Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ →
    ∀ (N : ℕ) (hN : 0 < N), ∃ v : ℝ,
      (∀ initial : Fin N → ℝ,
        (∀ᵐ ω ∂generationEnvironmentLaw μ N, ∀ i : Fin N,
          Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
            measurableRepairedInfiniteOffspringRun n (initial,ω) i) atTop (𝓝 v)) ∧
        ∀ i : Fin N, Tendsto (fun n : ℕ => eLpNorm (fun ω : GenerationEnvironment N =>
          (n : ℝ)⁻¹ * measurableRepairedInfiniteOffspringRun n (initial,ω) i - v)
          1 (generationEnvironmentLaw μ N)) atTop (𝓝 0)) ∧
      v = sInf (Set.range fun n : ℕ =>
        (∫ ω, measurableRepairedInfiniteOffspringRun (n+1) ((fun _ => 0),ω) ⟨N-1,by omega⟩
          ∂generationEnvironmentLaw μ N)/(n+1 : ℕ)) ∧
      v = sSup (Set.range fun n : ℕ =>
        (∫ ω, measurableRepairedInfiniteOffspringRun (n+1) ((fun _ => 0),ω) ⟨0,hN⟩
          ∂generationEnvironmentLaw μ N)/(n+1 : ℕ))

end LiteratureProofTest.Mallein2018Stable.DiameterSpeed
