/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.Path.Window.ContinuousBoundary
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.ContinuousBoundary
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.ClosedGrid
public import BranchProc.Analysis.Asymptotics.Sequence.Exponential.LogRate
import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Stable.Normalization
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility


/-!
# Uniform initial positions in Mallein v2 Corollary 2.5

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.UniformStart.sup_closedGridLogRate_of_sourceScale`:
  the supremum over every initial real position has the full-grid logarithmic
  rate d C 2^α∫(g−f)^(-α) and is eventually positive, from raw stable attraction.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Corollary 2.5, p.5; published Corollary 2.1, p.372.
This retains the finite-initial-cover proof and the arbitrarily widened
corridor upper comparison. It does not call Core's uniform-start upper or
supremum-rate theorems. The ordinary one-start lower theorem (Theorem 2.3),
strict terminal-left continuous-corridor rate, compact-cover geometry and
scalar functional limits are shared analytical dependencies. The ordinary
lower theorem is obtained from the more general marked lower bound, without
using the production uniform-start theorem; there is no circular dependency.
All 0<α≤2, the actual initial/final grid points and the derived raw clock
are retained. Printed limiting-Y norming is not silently equated with it.
-/

@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.UniformStart
open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open _root_.BranchProc.Skorokhod.PathClass.StepCorridor
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The upper direction of Mallein v2 Corollary 2.5, with the actual raw clock. -/
private lemma uniform_closedGrid_upper
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α d C : ℝ} {normalization scale : ℕ → ℝ}
    {R : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure R]
    (hsmall : Asymptotics.IsSmallDeviationScale scale normalization)
    (hStable : IsAlphaStable α μ)
    (hDOA : IsInDomainOfAttractionAlong ν μ normalization (fun _ => 0))
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) (hd : 0 < d)
    (hclock : Tendsto (fun n : ℕ => stableScaleTime α ν (normalization n) / (n : ℝ))
      atTop (𝓝 d)) (hEscape : HasStableProcessEscapeRate α μ R C)
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    {D : ℝ} (hD : d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper < D) :
    ∀ᶠ n : ℕ in atTop, ∀ initial : ℝ,
      iidSequenceLaw ν (closedGridCorridorEvent lower upper scale n initial) ≤
        ENNReal.ofReal (Real.exp (D * (n : ℝ) / stableScaleTime α ν (scale n))) := by
  classical
  let K := d * C * 2 ^ α
  have hc : ContinuousAt (fun ε : ℝ => K * continuousBoundaryRealEnergy α lower
      (upper + ContinuousMap.const unitInterval (4 * ε))) 0 := by
    have h := (continuousAt_continuousBoundaryRealEnergy_shift α lower upper hw).comp_of_eq
      (show ContinuousAt (fun ε : ℝ => 4 * ε) 0 by fun_prop) (by ring : 4 * (0 : ℝ) = 0)
    exact h.const_mul K
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0, K * continuousBoundaryRealEnergy α lower
      (upper + ContinuousMap.const unitInterval (4 * ε)) < D :=
    hc.tendsto.eventually (gt_mem_nhds (by simpa [K] using hD))
  obtain ⟨ε, hε, hεD⟩ := hnear.exists_gt
  let I := Set.Icc (lower ⊥) (upper ⊥)
  let U (s : I) := Set.Ioo ((s : ℝ) - ε) ((s : ℝ) + ε)
  obtain ⟨centers, hcover⟩ := isCompact_Icc.elim_finite_subcover U
    (fun _ => isOpen_Ioo) (by
      intro y hy
      exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, by constructor <;> dsimp [U] <;> linarith⟩)
  have hκ : Tendsto (fun n => stableScaleTime α ν (scale n)) atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos hStable.alpha_le_two
      (hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
        (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable))).comp hsmall.tendsto_atTop
  have hlocal (s : I) : ∀ᶠ n : ℕ in atTop,
      ∀ initial ∈ U s, iidSequenceLaw ν (closedGridCorridorEvent lower upper scale n initial) ≤
        ENNReal.ofReal (Real.exp (D * (n : ℝ) / stableScaleTime α ν (scale n))) := by
    let l := lower - ContinuousMap.const unitInterval ((s : ℝ) + 2 * ε)
    let u := upper - ContinuousMap.const unitInterval ((s : ℝ) - 2 * ε)
    have hwidth : ∀ t, l t < u t := by intro t; dsimp [l, u]; linarith [hw t]
    have hl : l ⊥ < 0 := by dsimp [l]; linarith [s.property.1]
    have hu : 0 < u ⊥ := by dsimp [u]; linarith [s.property.2]
    have hE : continuousBoundaryRealEnergy α l u = continuousBoundaryRealEnergy α lower
        (upper + ContinuousMap.const unitInterval (4 * ε)) := by
      unfold continuousBoundaryRealEnergy continuousBoundaryDensity
      congr 1
      funext t
      dsimp [l, u]
      congr 1
      ring
    have hRate := continuousBoundary_logRate_of_stableDomain hsmall hStable hDOA hcdf
      hd hclock hEscape l u hwidth hl hu
    have hupper := hRate.2.eventually (gt_mem_nhds (by simpa only [hE, K] using hεD))
    have hcomparison := eventually_closedGrid_subset_enlargedPath lower upper hε scale
    filter_upwards [hupper, hcomparison, hRate.1, hκ.eventually_gt_atTop 0,
      eventually_gt_atTop (0 : ℕ)] with n hn hcomp hp hk hnpos
    intro initial hi
    let p := iidSequenceLaw ν {increment : ℕ → ℝ |
      terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ relativeContinuousBoundaryCorridorSet l u}
    have hr : 0 < stableScaleTime α ν (scale n) / (n : ℝ) :=
      div_pos hk (by exact_mod_cast hnpos)
    have hlog : Real.log p.toReal ≤ D * (n : ℝ) / stableScaleTime α ν (scale n) := by
      have hmul : Real.log p.toReal * (stableScaleTime α ν (scale n) / (n : ℝ)) ≤ D := by
        change stableScaleTime α ν (scale n) / (n : ℝ) * Real.log p.toReal < D at hn
        nlinarith
      have h := (le_div_iff₀ hr).2 hmul
      simpa only [div_div_eq_mul_div] using h
    have hreal := (Real.log_le_iff_le_exp hp).1 hlog
    have hpn : p ≠ ⊤ := measure_ne_top _ _
    have hdistance : |initial - (s : ℝ)| < ε := by
      rw [abs_lt]
      constructor <;> dsimp [U] at hi <;> linarith [hi.1, hi.2]
    refine (measure_mono (hcomp s initial hdistance)).trans ?_
    change p ≤ ENNReal.ofReal (Real.exp (D * (n : ℝ) / stableScaleTime α ν (scale n)))
    rw [← ENNReal.ofReal_toReal hpn]
    exact ENNReal.ofReal_le_ofReal hreal
  have hcommon := centers.eventually_all.2 (fun s _ => hlocal s)
  filter_upwards [hcommon] with n hn
  intro initial
  by_cases hi : initial ∈ I
  · obtain ⟨s, hs, hsi⟩ := Set.mem_iUnion₂.mp (hcover hi)
    exact hn s hs initial hsi
  · have he : closedGridCorridorEvent lower upper scale n initial = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro increment h
      exact hi (initial_mem_of_mem_closedGridCorridorEvent h)
    rw [he, measure_empty]
    exact bot_le

/-- Mallein v2 Corollary 2.5, with a derived raw-clock constant and the actual full grid. -/
theorem sup_closedGridLogRate_of_sourceScale
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α ν (B n) / (n : ℝ)) atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ (lower upper : C(unitInterval, ℝ)), (∀ t, lower t < upper t) →
          lower ⊥ < 0 → 0 < upper ⊥ →
          ∀ (scale : ℕ → ℝ), Asymptotics.IsSmallDeviationScale scale B →
          let probability := fun n => ⨆ x : ℝ,
            iidSequenceLaw ν (closedGridCorridorEvent lower upper scale n x)
          (∀ᶠ n : ℕ in atTop, 0 < (probability n).toReal) ∧
          Tendsto (fun n => stableScaleTime α ν (scale n) / (n : ℝ) *
            Real.log (probability n).toReal) atTop
            (𝓝 (d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper)) := by
  obtain ⟨d, hd, hclock, P, hP, C, hEscape, hLower⟩ :=
    exists_closedGridCorridorLowerRate_of_stableDomain ν hDOA hStable hcdf
  refine ⟨d, hd, hclock, P, hP, C, hEscape, ?_⟩
  intro lower upper hw hl hu scale hsmall
  dsimp only
  let κ := fun n => stableScaleTime α ν (scale n)
  let L := d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper
  let probability := fun n => ⨆ x : ℝ,
    iidSequenceLaw ν (closedGridCorridorEvent lower upper scale n x)
  have hκ : Tendsto κ atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos hStable.alpha_le_two
      (hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
        (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable))).comp hsmall.tendsto_atTop
  have hLowerBound : ∀ D < L, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (D / (κ n / (n : ℝ)))) ≤ probability n := by
    intro D hD
    have h := hLower lower upper 0 D hw hl hu hD scale hsmall.tendsto_atTop
      (tendsto_stableScaleTime_div_of_smallDeviationScale hsmall hStable hDOA)
    filter_upwards [h] with n hn
    refine le_trans ?_ (le_iSup (fun x : ℝ =>
      iidSequenceLaw ν (closedGridCorridorEvent lower upper scale n x)) (0 : ℝ))
    simpa only [div_div_eq_mul_div] using hn
  have hUpperBound : ∀ D > L, ∀ᶠ n : ℕ in atTop,
      probability n ≤ ENNReal.ofReal (Real.exp (D / (κ n / (n : ℝ)))) := by
    intro D hD
    have h := uniform_closedGrid_upper hsmall hStable hDOA hcdf
      hd hclock hEscape lower upper hw hD
    filter_upwards [h] with n hn
    apply iSup_le
    intro x
    simpa only [div_div_eq_mul_div] using hn x
  exact Asymptotics.tendsto_mul_log_of_eventually_exp_bounds
    (by filter_upwards [hκ.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hk hn
        exact div_pos hk (by exact_mod_cast hn)) hLowerBound hUpperBound

end LiteratureProofTest.Mallein2018Stable.UniformStart

#print axioms LiteratureProofTest.Mallein2018Stable.UniformStart.sup_closedGridLogRate_of_sourceScale
