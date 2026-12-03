/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import Results.NBranchingRandomWalk.ModelBridge
/-!
# Leftmost particle position and speed for the original N-BRW model

## Public declarations

- `BranchProc.Research.NBranchingRandomWalk.tendsto_eLpNorm_one_minimumPosition_sub_linear_drift`:
  `(M_H-vH)/log N → (-a+pi² sigma² t/2)/beta` in L¹, all `0≤a≤1`.
- `BranchProc.Research.NBranchingRandomWalk.exists_speed_with_drift_logSq_limit`:
  fixed-N a.s./L¹ speeds, with `(log N)²(v_N-v) → pi² sigma²/(2 beta)`.

The proof transfers the raw-law Core entries through ModelBridge. The centered
restart route is WANG Yiyang, *Asymptotic Speed of the N-Branching Random Walk
with Infinite Offspring* (March 2026 version, unpublished Fudan dissertation,
2026), Theorems 1.1 and 1.2. Later weak-moment extensions use Mallein's
Theorem 1.1 (1.9), arXiv:1503.03762v2. The positive
affine normalization is Jaffuel, AIHP 48 (2012), section 1, p. 990,
DOI 10.1214/11-AIHP453. No complete stable-spine theorem or novelty is asserted.
-/
namespace BranchProc.Research.NBranchingRandomWalk
@[expose] public section
open _root_.MeasureTheory _root_.Filter
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.Combinatorics.Branching
open Selection.NSelection.EndpointDeviation
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false

/-- At H/log³N→t, the drift-centered leftmost particle position divided by log N converges in L¹. -/
public theorem tendsto_eLpNorm_one_minimumPosition_sub_linear_drift
    (μ : Measure Offspring) [IsProbabilityMeasure μ]
    {beta drift sigma a t : ℝ} (hbeta : 0 < beta)
    (hnonempty : μ {ξ | ∃ i x, ξ i = some x} = 1)
    (hweight : (∫⁻ ξ, totalWeight beta ξ ∂μ) = ENNReal.ofReal (Real.exp (-beta * drift)))
    (htail : weakTail beta μ)
    (hfirst : Integrable (fun ξ => max (firstDisplacement ξ) 0) μ)
    (hsigma : 0 < sigma)
    (hspine : (∫ x, x ∂spineLaw beta drift μ) = 0 ∧
      (∫ x, x ^ 2 ∂spineLaw beta drift μ) = sigma ^ 2)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 < t)
    {N H : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun n => (H n : ℝ) / Real.log (N n : ℝ) ^ 3) atTop (𝓝 t)) :
    Tendsto (fun n => eLpNorm (fun field =>
      (zeroInitialMinimumPosition ⌊(N n : ℝ) ^ a⌋₊ (N n) (H n) field - drift * (H n : ℝ)) /
        Real.log (N n : ℝ) - (-a + (Real.pi ^ 2 / 2) * sigma ^ 2 * t) / beta)
      1 (fieldLaw (Root := ℕ) μ)) atTop (𝓝 0) := by
  have hw : _ := hweight
  simp only [totalWeight_eq] at hw
  have hf : _ := hfirst
  simp only [firstDisplacement_eq] at hf
  have hs : _ := hspine
  simp only [spineLaw_eq] at hs
  simpa only [zeroInitialMinimumPosition_eq, fieldLaw_eq] using
    (tendsto_eLpNorm_one_countableRootEndpointMinimum_sub_linear_drift
      μ hbeta hnonempty hw ((weakTail_iff beta μ).1 htail) hf hsigma hs ha ha1 ht hN hH)

private theorem minimumPosition_actual (m N n : ℕ) (initial : Fin m → ℝ) (field : Field (Fin m)) :
    minimumPosition m N n initial field =
      @RootIndexed.selectedPopulationEndpointWithParameter m N n
        (inferInstance : DecidableEq (Node (Fin m))) (nodeOrder (Fin m)) (initial,field) := by
  have hd : (nodeOrder (Fin m)).toDecidableEq =
    (inferInstance : DecidableEq (Node (Fin m))) := Subsingleton.elim _ _
  have he := minimumPosition_eq m N n initial field
  rw [hd] at he
  exact he

/-- Fixed-N a.s./L¹ speeds exist, and their log-squared correction has the stated limit. -/
public theorem exists_speed_with_drift_logSq_limit
    (μ : Measure Offspring) [IsProbabilityMeasure μ]
    {beta drift sigma : ℝ} (hbeta : 0 < beta)
    (hnonempty : μ {ξ | ∃ i x, ξ i = some x} = 1)
    (hweight : (∫⁻ ξ, totalWeight beta ξ ∂μ) = ENNReal.ofReal (Real.exp (-beta * drift)))
    (htail : weakTail beta μ)
    (hfirst : Integrable (fun ξ => max (firstDisplacement ξ) 0) μ)
    (hsigma : 0 < sigma)
    (hspine : (∫ x, x ∂spineLaw beta drift μ) = 0 ∧
      (∫ x, x ^ 2 ∂spineLaw beta drift μ) = sigma ^ 2) :
    ∃ speed : ℕ → ℝ,
      (∀ N m : ℕ, 0 < m → m ≤ N → ∀ initial : Fin m → ℝ,
        (∀ᵐ field ∂fieldLaw μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
          minimumPosition m N n initial field) atTop (𝓝 (speed N))) ∧
        Tendsto (fun n : ℕ => eLpNorm (fun field =>
          (n : ℝ)⁻¹ * minimumPosition m N n initial field - speed N) 1 (fieldLaw μ)) atTop (𝓝 0)) ∧
      Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ 2 * (speed N - drift)) atTop
        (𝓝 (((Real.pi ^ 2 / 2) * sigma ^ 2) / beta)) := by
  have hw : _ := hweight
  simp only [totalWeight_eq] at hw
  have hf : _ := hfirst
  simp only [firstDisplacement_eq] at hf
  have hs : _ := hspine
  simp only [spineLaw_eq] at hs
  simpa only [minimumPosition_actual, fieldLaw_eq, finiteRootStepFieldLaw,
    BranchProc.Asymptotics.HasAsymptoticSpeed,
    smul_eq_mul] using
    (Selection.NSelection.Frontier.AsymptoticSpeed.exists_speed_with_drift_logSq_limit
      μ hbeta hnonempty hw ((weakTail_iff beta μ).1 htail) hf hsigma hs)

#print axioms tendsto_eLpNorm_one_minimumPosition_sub_linear_drift
#print axioms exists_speed_with_drift_logSq_limit
end
end BranchProc.Research.NBranchingRandomWalk
