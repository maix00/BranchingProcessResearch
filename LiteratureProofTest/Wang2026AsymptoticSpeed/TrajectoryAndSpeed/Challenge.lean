module
public import BranchProc.Analysis.Asymptotics.Sequence.Speed

public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.FiniteVariance
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.PositiveMoment.FirstMoment
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.PositiveMoment.Sequence

/-!
# Original centered L2 trajectory limit, all initial exponents and original stronger moments

## Public declarations

* `LiteratureProofTest.Wang2026AsymptoticSpeed.TrajectoryAndSpeed.SpeedLimit`: Wang Theorem 1.2, original moment hypotheses specialized from the weaker production speed theorem.

* `LiteratureProofTest.Wang2026AsymptoticSpeed.TrajectoryAndSpeed.Statement`: independent explicit mathematical target.

WANG Yiyang, Asymptotic Speed of the N-Branching Random Walk with Infinite Offspring, unpublished Fudan dissertation (2026), Theorem 1.1. This statement is separate from the completed production proof.
-/

@[expose] public section
namespace LiteratureProofTest.Wang2026AsymptoticSpeed.TrajectoryAndSpeed
open BranchProc BranchProc.ProbabilityTheory
open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.Topology _root_.ENNReal
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.EndpointDeviation

noncomputable local instance (m : ℕ) : LinearOrder (RootIndexed.TreeNode (Fin m) ℕ) :=
  RootIndexed.addressLinearOrder (Fin m) ℕ

def Statement : Prop :=
  ∀ (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hsuper : ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.IsSupercritical
      (⟨L.raw, inferInstance⟩ : ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ℕ ℝ))
    (hnonempty : L.raw nonemptySupport = 1)
    (hboundary : HasBoundaryNormalization L.potential L.raw)
    (hcross : HasFiniteCrossWeight L.potential L.raw)
    (hfour : HasLeftmostFourthMoment L)
    {sigma a t : ℝ} (hsigma : 0 < sigma)
    (hspine : IsCenteredSecondMoment
      (tiltedPotentialLaw realPotential (-1) L.sortedPotentialImage) (sigma ^ 2))
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (ht : 0 < t)
    (hexp : a = 0 → HasLeftmostPositiveExponentialMoment L)
    {N H : ℕ → ℕ} (hcapacity : ∀ n, 0 < N n)
    (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun n => (H n : ℝ) / Real.log (N n : ℝ) ^ 3) atTop (𝓝 t)),
  let m n := ⌊(N n : ℝ) ^ a⌋₊
    let c := -a + (Real.pi ^ 2 / 2) * sigma ^ 2 * t
    let endpoint n (field : FiniteRootStepField (m n) ℕ ℝ) :=
      letI := RootIndexed.addressLinearOrder (Fin (m n)) ℕ
      RootIndexed.selectedPopulationEndpointWithParameter (m n) (N n) (H n)
        ((fun _ => 0), field)
    Tendsto (fun n => eLpNorm (fun field => endpoint n field / Real.log (N n : ℝ) - c)
      2 (finiteRootStepFieldLaw L.sortedPotentialImage (m n))) atTop (𝓝 0)

/-- Wang Theorem 1.2, original moment hypotheses specialized from the weaker production speed theorem. -/
def SpeedLimit : Prop :=
  ∀ (L : StepLaw ℕ ℕ ℝ) [IsProbabilityMeasure L.raw]
    (hsuper : ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw.IsSupercritical
      (⟨L.raw, inferInstance⟩ : ProbabilityTheory.BranchingProcess.OffspringConfigurationLaw ℕ ℝ))
    (hne : L.raw nonemptySupport = 1)
    (hnorm : HasBoundaryNormalization L.potential L.raw)
    (hcross : HasFiniteCrossWeight L.potential L.raw)
    (hfirst : HasLeftmostFirstMoment L) (hfour : HasLeftmostFourthMoment L)
    {σ : ℝ} (hσ : 0 < σ)
    (hspine : IsCenteredSecondMoment
      (tiltedPotentialLaw realPotential (-1) L.sortedPotentialImage) (σ ^ 2)),
  ∃ speed : ℕ → ℝ,
      (∀ N m : ℕ, 0 < m → m ≤ N → ∀ initial : Fin m → ℝ,
        let P := finiteRootStepFieldLaw L.sortedPotentialImage m
        let endpoint := fun field n =>
          RootIndexed.selectedPopulationEndpointWithParameter m N n (initial, field)
        (∀ᵐ field ∂P, Asymptotics.HasAsymptoticSpeed (𝕜 := ℝ) (endpoint field) (speed N)) ∧
        Tendsto (fun n : ℕ => eLpNorm (fun field =>
          (n : ℝ)⁻¹ * endpoint field n - speed N) 1 P) atTop (𝓝 0)) ∧
      Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ 2 * speed N) atTop
        (𝓝 ((Real.pi ^ 2 / 2) * σ ^ 2))

end LiteratureProofTest.Wang2026AsymptoticSpeed.TrajectoryAndSpeed
