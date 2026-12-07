module

public import BranchProc.Probability.Process.Levy.DomainOfAttraction.Partition.Energy
public import BranchProc.Probability.Process.Levy.PathLaw.TerminalLeft
public import BranchProc.Probability.Process.Path.PathClass.StepCorridor.Probability.Rate.FiniteUnionNullMeasurable
public import BranchProc.Probability.Process.Path.PathClass.StepCorridor.Probability.Rate.Relative
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.SmallScale

/-!
# Relative M-class inner and outer rates with source index-one and inverse-clock conditions

## Public declarations

* `LiteratureProofTest.Mogulskii1974.SmallDeviations.FiniteVarianceCorridor`: finite-variance continuous-corridor rate.

* `LiteratureProofTest.Mogulskii1974.SmallDeviations.Statement`: independent explicit mathematical target.

A. A. Mogulskii, Small deviations in the sample function space, Theorem 4, §5, p.765 (1974); DOI 10.1137/1119081. This statement is separate from the completed production proof.
-/

@[expose] public section
namespace LiteratureProofTest.Mogulskii1974.SmallDeviations
open BranchProc BranchProc.ProbabilityTheory
open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.BigOperators _root_.Topology _root_.ENNReal _root_.NNReal
open BranchProc.Skorokhod BranchProc.Skorokhod.PathClass.StepCorridor
open BranchProc.ProbabilityTheory.Process.Path.PathClass.StepCorridor.Probability

def Statement : Prop :=
  ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} (h : HasIndepIncrements X P)
    (hstationary : HasStationaryIncrements X P)
    (hstart : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (ν μ : ProbabilityMeasure ℝ)
    (hν : (ν : Measure ℝ) = P.map (fun ω => X 1 ω))
    {α : ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hY : IsStableLevyProcess α (μ : Measure ℝ) Y P')
    {normalization : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν : Measure ℝ) (μ : Measure ℝ)
      normalization (fun _ => 0))
    (hcenter : α = 1 → RandomWalk.FunctionalLimit.Stable.IsMogulskiiIndexOneCentered
      (ν : Measure ℝ) normalization)
    (hinverse : Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (normalization n) /
      (n : ℝ)) atTop (nhds 1))
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => scale n / normalization n) atTop (nhds 0))
    (hcdf : 0 < cdf (μ : Measure ℝ) 0 ∧ cdf (μ : Measure ℝ) 0 < 1)
    {G : Set (CadlagPath unitInterval ℝ)}
    (hG : HasRelativeVanishingEnergyGapApproximation α terminalLeftPathSpace G),
  let paths := fun n ω => Skorokhod.scalePath (scale n)⁻¹
      (Process.Path.Cadlag.pathMap (fun t ω => X ((n : ℝ≥0) * unitInterval.toNNReal t) ω) ω)
    ∃ C : ℝ, C < 0 ∧ HasStableProcessEscapeRate α (μ : Measure ℝ)
        (hY.unitIntervalPathLaw : Measure (CadlagPath unitInterval ℝ)) C ∧
      ∃! H : ℝ,
        ∃ A : RelativeFiniteCorridorUnionApproximation α terminalLeftPathSpace G,
          ∃ hLimits : RelativeFiniteCorridorUnionEnergyLimits A,
            H = hLimits.commonEnergy ∧
            (0 < H ∧ H ≤ (A.inner 0).realEnergy) ∧
            (∀ᶠ n : ℕ in atTop, 0 < (BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω | paths n ω ∈ G}).toReal) ∧
            (∀ᶠ n : ℕ in atTop, 0 < (P {ω | paths n ω ∈ G}).toReal) ∧
            Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
              Real.log (BranchProc.MeasureTheory.Measure.innerMeasure (μ := P) {ω | paths n ω ∈ G}).toReal)
              atTop (nhds (C * 2 ^ α * H)) ∧
            Tendsto (fun n => stableScaleTime α (ν : Measure ℝ) (scale n) / (n : ℝ) *
              Real.log (P {ω | paths n ω ∈ G}).toReal)
              atTop (nhds (C * 2 ^ α * H))

/-- Mogulskii Theorem 3, continuous-boundary specialization, terminal-left endpoint. -/
def FiniteVarianceCorridor : Prop :=
  ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (scale : ℕ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => scale n / Real.sqrt n) atTop (𝓝 0))
    (hmean : ∫ x, x ∂ν = 0) (hvariance : 0 < ∫ x, x ^ 2 ∂ν)
    (lower upper : C(unitInterval, ℝ))
    (hwidth : ∀ t, lower t < upper t)
    (hlower : lower ⊥ < 0) (hupper : 0 < upper ⊥),
    let event := fun n : ℕ => {ξ : ℕ → ℝ | ∀ t : unitInterval,
      let value := (scale n)⁻¹ * ∑ k ∈ Finset.range
        (if t = ⊤ then n - 1 else ⌊(n : ℝ) * (t : ℝ)⌋₊), ξ k
      lower t < value ∧ value < upper t}
    Tendsto (fun n : ℕ => scale n ^ 2 / (n : ℝ) * Real.log
      ((Measure.infinitePi (fun _ : ℕ => ν)) (event n)).toReal)
      atTop (𝓝 (-(Real.pi ^ 2) / 2 * (∫ x, x ^ 2 ∂ν) *
        ∫ t : unitInterval, (upper t - lower t) ^ (-(2 : ℝ)) ∂volume))

end LiteratureProofTest.Mogulskii1974.SmallDeviations
