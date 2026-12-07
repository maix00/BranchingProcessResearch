/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Restart.StoppedBatch

/-!
# Actual stopped-cycle targets from Mallein's restart argument

B. Mallein, arXiv:1503.03762v2, §4.4, pp.18–19, reflected to left selection.
The objects are Core's actual stopped selection run, not an independently
postulated IID reward sequence. The first-moment targets strengthen intermediate estimates; they are not
additional assertions quoted verbatim from the article. The original
square-moment source route remains
in `SelectedCycleMoment`; the first-moment event bound below does not assert a
uniform vanishing failure cost or an improved stable speed theorem.

## Public declarations

* `JointIID`: duration and reset displacement together are IID across cycles.
* `DisplacementIntegrable`: the original normalized law and extreme-child
  absolute first moment imply integrability of the actual reset displacement.
* `EventCost`: an arbitrary event is controlled by a marginal truncation budget.
* `ExponentialOneSidedCost`: a bounded supercritical subfamily is derived from
  the source offspring mean, giving an exponential remainder under a first moment.
* `SpeedComparison`: the actual coordinate speed is bounded by E[D]/E[T].
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.RestartCycles
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart

def JointIID : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (H : ℕ) (c : ℝ)
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ],
    iIndepFun (fun k rows => Stopped.mark hN H c
      ((fun rows n => rows (Stopped.duration hN H c rows+n))^[k] rows))
      (generationEnvironmentLaw μ N) ∧
    ∀ k : ℕ, IdentDistrib (fun rows => Stopped.mark hN H c
      ((fun rows n => rows (Stopped.duration hN H c rows+n))^[k] rows))
      (Stopped.mark hN H c) (generationEnvironmentLaw μ N) (generationEnvironmentLaw μ N)

def DisplacementIntegrable : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (_hb : HasBoundaryNormalization realPotential μ)
    (_hn : μ nonemptySupport = 1) (_ho : μ (orderedBySteps realPotential) = 1)
    (_hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ) (H : ℕ) (c : ℝ),
    Integrable (fun rows => (Stopped.mark hN H c rows).2) (generationEnvironmentLaw μ N)

def EventCost : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (_hb : HasBoundaryNormalization realPotential μ)
    (_hn : μ nonemptySupport = 1) (_ho : μ (orderedBySteps realPotential) = 1)
    (_hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ)
    (H : ℕ) (c b : ℝ) (A : Set (GenerationEnvironment N)),
    (∫ rows in A, |(Stopped.mark hN H c rows).2| ∂generationEnvironmentLaw μ N) ≤
      (H : ℝ)*b*(generationEnvironmentLaw μ N).real A +
        (H : ℝ)*N*(∫ ξ, max (|value' ξ 0|-b) 0 ∂μ)

def ExponentialOneSidedCost : Prop :=
  ∀ (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (_hb : HasBoundaryNormalization realPotential μ)
    (_hn : μ nonemptySupport = 1) (_ho : μ (orderedBySteps realPotential) = 1)
    (_hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (_hslot : Integrable (fun ξ : Step ℕ ℝ => max (value' ξ 0) 0) μ),
    ∃ M : ℕ, ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (H : ℕ) (c : ℝ) (A : Set (GenerationEnvironment N)),
        (∫ rows in A, max (Stopped.mark hN H c rows).2 0 ∂generationEnvironmentLaw μ N) ≤
          (H : ℝ)*M*(generationEnvironmentLaw μ N).real A +
            (H : ℝ)*N*(∫ ξ, max (value' ξ 0) 0 ∂μ)*Real.exp (-γ*N)

def SpeedComparison : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (_hb : HasBoundaryNormalization realPotential μ)
    (_hn : μ nonemptySupport = 1) (_ho : μ (orderedBySteps realPotential) = 1)
    (_hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ)
    (H : ℕ) (_hH : 0 < H) (c v : ℝ)
    (_hv : ∀ᵐ rows ∂generationEnvironmentLaw μ N,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Stopped.run n rows ⟨0,hN⟩) atTop (𝓝 v)),
    v ≤ (∫ rows, (Stopped.mark hN H c rows).2 ∂generationEnvironmentLaw μ N) /
      (∫ rows, (Stopped.duration hN H c rows : ℝ) ∂generationEnvironmentLaw μ N)

end LiteratureProofTest.Mallein2018Stable.RestartCycles
