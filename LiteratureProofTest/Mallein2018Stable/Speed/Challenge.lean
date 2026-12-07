/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Basic
public import BranchProc.Probability.Process.Stable.PathLaw.FullProcess
public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Law
public import BranchProc.Probability.BranchingRandomWalk.Assumptions.Moments
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.RelativeWeight
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility
public import BranchProc.Analysis.Asymptotics.Sequence.Speed
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.Basic
public import Mathlib.Probability.CDF
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.ParameterizedRootIndexed

/-!
# Independent first-moment original-clock stable-speed target

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.Speed.RawClockSpeed`: under the
  explicit original model and relative-weight tail assumptions, fixed-N
  endpoint a.s./L¹ speeds satisfy κ_X(log N)v_N→K and the reflected limit −K.
  Only the one-sided leftmost first moment is required, for 0<α≤2 and
  arbitrary countable original child slots. Clock/escape certificates fix K. The minimum-endpoint speed is also the
  supremum of positive-horizon zero-start normalized expectations; reflection
  gives the source right-selection maximum infimum in (4.5).

B. Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Theorem 1.1, §4, pp.2–3,12–19. This is an explicit weaker-moment
comparison at the original increment clock, not a literal transcription of
the printed limiting-law clock. Original square-moment proof routes remain
in SelectedLimit and its source dependencies. The L¹ conclusion is fixed N;
it is not the joint N/time endpoint limit. The original-clock repair uses a
diverging unit-clock normalizer and its derived stable reference law; the actual
closed-corridor physical-time rate identifies K. It does not assert equivalence
with the printed all-positive-root infimum. No novelty/registration claim is made.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.Speed
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.Asymptotics
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal _root_.NNReal

def RawClockSpeed : Prop :=
  ∀
    (ι E : Type*) [Countable ι] [MeasurableSpace E]
    (L : StepLaw ι ℕ E) [IsProbabilityMeasure L.raw]
    (hb : HasBoundaryNormalization L.potential L.raw)
    (hne : L.raw nonemptySupport=1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂L.raw)
    (hfirst : HasLeftmostFirstMoment L)
    {limit : Measure ℝ} [IsProbabilityMeasure limit] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : letI := tiltedPotentialLaw_isProbability L.potential L.raw hb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw L.potential (-1) L.raw) limit B (fun _ => 0))
    (hStable : IsAlphaStable α limit) (hcdf : 0 < cdf limit 0 ∧ cdf limit 0 < 1)
    (htail : Tendsto (fun R => stableScaleTime α (tiltedPotentialLaw L.potential (-1) L.raw) R *
      (∫⁻ ξ, ∑' i, realizedPotentialWeight L.potential (-1) ξ i *
        (if R < relativeSpinalWeight L.potential (ξ,i) then 1 else 0) ∂L.raw).toReal) atTop (𝓝 0))

    (horder : ∀ N, LinearOrder (RootIndexed.TreeNode (Fin N) ℕ)),
    letI := tiltedPotentialLaw_isProbability L.potential L.raw hb
    ∃ K : ℝ, 0 < K ∧
      (∃ A : ℕ → ℝ, Tendsto A atTop atTop ∧
        Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw L.potential (-1) L.raw)
          (A n)/(n : ℝ)) atTop (𝓝 1) ∧
        ∃ η : ProbabilityMeasure ℝ, IsStrictlyAlphaStable α (η : Measure ℝ) ∧
          (0 < cdf (η : Measure ℝ) 0 ∧ cdf (η : Measure ℝ) 0 < 1) ∧
          IsInDomainOfAttractionAlong (tiltedPotentialLaw L.potential (-1) L.raw)
            (η : Measure ℝ) A (fun _ => 0) ∧
          ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
            IsStableClockProcessLaw α (η : Measure ℝ) unitInterval.clock (P : Measure _) ∧
            Tendsto (fun T : ℝ≥0 => -(T : ℝ)⁻¹ * Real.log
              ((iidUnitPathBlockLaw (P : Measure _))
                {ω | ∀ t : ℝ≥0, t ≤ T → |iidUnitPathBlockProcess ω t| ≤ (1 : ℝ)/2}).toReal)
              atTop (𝓝 K)) ∧ ∃ speed : ℕ → ℝ,
      (∀ N, 0 < N → letI := horder N
        ∀ initial : Fin N → ℝ, (∀ᵐ field ∂RootIndexed.stepFieldLaw (Root := Fin N) L.sortedPotentialImage,
          HasAsymptoticSpeed (𝕜 := ℝ)
            (fun n => RootIndexed.selectedPopulationEndpointWithParameter N N n (initial,field)) (speed N)) ∧
        Tendsto (fun n : ℕ => eLpNorm (fun field => (n : ℝ)⁻¹*
          RootIndexed.selectedPopulationEndpointWithParameter N N n (initial,field)-speed N) 1
          (RootIndexed.stepFieldLaw (Root := Fin N) L.sortedPotentialImage)) atTop (𝓝 0)) ∧
      (∀ N, 0 < N → letI := horder N
        (speed N = sSup (Set.range fun n : ℕ =>
          (∫ field, RootIndexed.selectedPopulationEndpointWithParameter N N (n+1)
            ((fun _ => 0),field)
            ∂RootIndexed.stepFieldLaw (Root := Fin N) L.sortedPotentialImage)/(n+1 : ℕ))) ∧
        (-speed N = sInf (Set.range fun n : ℕ =>
          (∫ field, -RootIndexed.selectedPopulationEndpointWithParameter N N (n+1)
            ((fun _ => 0),field)
            ∂RootIndexed.stepFieldLaw (Root := Fin N) L.sortedPotentialImage)/(n+1 : ℕ)))) ∧
      Tendsto (fun N : ℕ => stableScaleTime α (tiltedPotentialLaw L.potential (-1) L.raw)
        (Real.log (N : ℝ))*speed N) atTop (𝓝 K) ∧
      Tendsto (fun N : ℕ => stableScaleTime α (tiltedPotentialLaw L.potential (-1) L.raw)
        (Real.log (N : ℝ))*(-speed N)) atTop (𝓝 (-K))

end LiteratureProofTest.Mallein2018Stable.Speed
