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
# Lemma 4.4 (4.4)–(4.5): CommonSpeed

## Public declarations

- `LiteratureProofTest.Mallein2018Stable.CommonSpeed.CommonSpeed`: One a.s./L¹ speed for every rank and deterministic full initial cloud, with both zero-start variational formulas.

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

end LiteratureProofTest.Mallein2018Stable.CommonSpeed
