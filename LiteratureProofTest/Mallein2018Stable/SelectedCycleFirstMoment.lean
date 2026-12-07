/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import LiteratureProofTest.Mallein2018Stable.SelectedFailure
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Restart.FirstMoment
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Envelope

/-!
# Integrability of the actual clipped-cycle displacement

The original article assumes a square moment in (1.10). These intermediate
first-moment strengthenings now specialize Core; they are not additional
statements asserted verbatim by Mallein. The former proof is recoverable at
Research revision b288462ae058669d8a3f736fb9100e200aa7afc5.

## Public declarations

* `displacement_integrable`: the actual reset displacement is integrable
  from the extreme-child absolute first moment, without a square moment.
* `event_integral_abs_displacement_le` bounds E[|D|;A] by
  H*b*P(A)+H*N*E[(|Xi_0|-b)_+] for every real cutoff b and every event A.
  This is not yet a uniform vanishing-error estimate as N grows.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2 §4.4 pp.18–19. This weakens the moment input for the
same-cycle IID speed comparison, not the final stable speed theorem: the
rare-failure expectation still needs its own uniform bound. For a raw StepLaw,
`integrable_sortedPotentialImage_firstSlot_abs` already derives this hypothesis
from the one-sided first moment and the exponential normalization.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.SelectedCycleFirstMoment
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.ProbabilityTheory
variable {N : ℕ}

theorem displacement_integrable (hN : 0 < N) (μ : Measure (Step ℕ ℝ))
    [IsProbabilityMeasure μ] (hb : HasBoundaryNormalization realPotential μ)
    (hn : μ nonemptySupport=1) (ho : μ (orderedBySteps realPotential)=1)
    (hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ) (H : ℕ) (c : ℝ) :
    Integrable (fun rows => (SelectedCycleLaw.mark hN H c rows).2)
      (generationEnvironmentLaw μ N) := by
  exact BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped.displacement_integrable
    hN μ (by
      simpa [totalPotentialWeight_real_neg_one] using
        hb.ae_totalPotentialWeight_ne_top realPotential μ) hn ho hslot H c

/-- A marginal-tail cost bound for the same actual reset displacement.
It uses no independence of the event and no square moment. -/
theorem event_integral_abs_displacement_le (hN : 0 < N) (μ : Measure (Step ℕ ℝ))
    [IsProbabilityMeasure μ] (hb : HasBoundaryNormalization realPotential μ)
    (hn : μ nonemptySupport=1) (ho : μ (orderedBySteps realPotential)=1)
    (hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ)
    (H : ℕ) (c b : ℝ) (A : Set (GenerationEnvironment N)) :
    (∫ rows in A, |(SelectedCycleLaw.mark hN H c rows).2| ∂generationEnvironmentLaw μ N) ≤
      (H : ℝ)*b*(generationEnvironmentLaw μ N).real A +
        (H : ℝ)*N*(∫ ξ, max (|value' ξ 0|-b) 0 ∂μ) := by
  exact BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart.Stopped.event_integral_abs_displacement_le
    hN μ (by
      simpa [totalPotentialWeight_real_neg_one] using
        hb.ae_totalPotentialWeight_ne_top realPotential μ) hn ho hslot H c b A

#print axioms displacement_integrable
#print axioms event_integral_abs_displacement_le
end LiteratureProofTest.Mallein2018Stable.SelectedCycleFirstMoment
