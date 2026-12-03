/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module

public import LiteratureProofTest.Mallein2018Stable.BarrierPrefix
public import LiteratureProofTest.Mallein2018Stable.BarrierSteps
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Shrinking-corridor energy and the finite crossing optimization

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.BarrierUpper.shrinking_prefix_upper_of_stable_attraction`:
  the original-clock prefix upper has explicit coefficient
  `d C 2^α width^(-α)(α+1)/τ [1−(1−τ)^(1/(α+1))]`, for 0<τ<1.
  It retains the original n spatial scale and the actual prefix horizon.
* `LiteratureProofTest.Mallein2018Stable.BarrierUpper.shrinking_prefix_upper_of_critical_scale`:
  the original critical balance `a_n κ_X(a_n)/n→1` derives clock smallness
  and converts the prefix bound to `exp(a_n(E(τ)+ε))` for every ε>0,
  with `E(τ)=d C 2^α width^(-α)(α+1)[1−(1−τ)^(1/(α+1))]`.
* `LiteratureProofTest.Mallein2018Stable.BarrierUpper.shrinking_crossing_sum_le`:
  the source critical-slope equation and a common endpoint-curve error ε
  bound the finite first-crossing exponential sum by
  `card(ι) exp(a(−width+ε+η))`, given each prefix probability bound
  with exponent error η and endpoint error ε.
* `LiteratureProofTest.Mallein2018Stable.BarrierUpper.measure_survival_le_of_shrinking_prefix_bounds`:
  combines that optimization with the independently reassembled actual-tree
  first-crossing estimate to give `P(survival)≤N exp(a(−width+ε+η))`.
  Prefix probability bounds, the finite mesh map and endpoint errors remain
  explicit; they are not replaced by a supplied asymptotic survival bound.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 3.3, p.9. Native Mathlib power integration
calculates the shrinking-width energy; native Bernoulli for real exponents
proves the critical-slope optimization, with finite weighted summation.
These are independent source-proof steps using the shared analytical
prefix estimate, not a call to a finished BRW survival theorem. No cross
moment, mark independence, finite variance or source-clock normalization is
added. BarrierSurvival supplies the actual-tree mesh instantiation, common
n threshold and logarithmic prefactor comparison to complete the raw-clock
upper. Lemma 3.4 and the printed source-clock identification are not asserted
here.
-/

@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.BarrierUpper
open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.RandomWalk
open LiteratureProofTest.Mallein2018Stable.BarrierPrefix
open BranchProc.Skorokhod.PathClass.StepCorridor
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw)
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal _root_.BigOperators
set_option backward.isDefEq.respectTransparency false

private lemma shrinking_integral {α τ : ℝ} (hα : 0 < α) :
    (∫ t in (0 : ℝ)..τ, (1 - t) ^ (-α / (α + 1))) =
      (α + 1) * (1 - (1 - τ) ^ (1 / (α + 1))) := by
  have hpos : 0 < α + 1 := by linarith
  have hp : -1 < -α / (α + 1) := by apply (lt_div_iff₀ hpos).2; linarith
  have he : -α / (α + 1) + 1 = 1 / (α + 1) := by field_simp; ring
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-α / (α + 1))) 1,
    integral_rpow (Or.inl hp), he]
  simp only [sub_zero, Real.one_rpow]
  field_simp

private lemma shrinking_width_energy {α τ width : ℝ} (hα : 0 < α) (hτ : 0 < τ) (hτ1 : τ < 1) (hwidth : 0 < width)
    (lower upper : C(unitInterval, ℝ))
    (hw : ∀ t : unitInterval, upper t - lower t =
      width * (1 - τ * (t : ℝ)) ^ (1 / (α + 1))) :
    continuousBoundaryRealEnergy α lower upper =
      width ^ (-α) * (α + 1) / τ * (1 - (1 - τ) ^ (1 / (α + 1))) := by
  let F : ℝ → ℝ := fun t => width ^ (-α) * (1 - τ * t) ^ (-α / (α + 1))
  have he (t : unitInterval) : continuousBoundaryDensity α lower upper t = F t := by
    unfold continuousBoundaryDensity
    rw [hw t, Real.mul_rpow hwidth.le (Real.rpow_nonneg (by nlinarith [t.property.2] : 0 ≤ 1 - τ * (t : ℝ)) _),
      ← Real.rpow_mul (by nlinarith [t.property.2] : 0 ≤ 1 - τ * (t : ℝ))]
    dsimp [F]
    congr 2
    ring
  have hI : (∫ t : unitInterval, F t) = ∫ x in (0 : ℝ)..1, F x := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype measurableSet_Icc F]
  unfold continuousBoundaryRealEnergy
  rw [integral_congr_ae (Filter.Eventually.of_forall he), hI]
  change (∫ x in (0 : ℝ)..1, width ^ (-α) * (1 - τ * x) ^ (-α / (α + 1))) = _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun t : ℝ => (1 - t) ^ (-α / (α + 1))) hτ.ne']
  simp only [mul_zero, mul_one, smul_eq_mul]
  rw [shrinking_integral hα]
  ring

/-- Explicit shrinking-prefix energy in Mallein v2 Lemma 3.3, p.9. -/
theorem shrinking_prefix_upper_of_stable_attraction
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α μ P C) (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α ν (B n) / (n : ℝ)) atTop (𝓝 d))
    (lower upper : C(unitInterval, ℝ)) (horizon : ℕ → ℕ)
    {τ width : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hw : 0 < width)
    (hratio : Tendsto (fun n => (horizon n : ℝ) / n) atTop (𝓝 τ))
    (hwidth : ∀ t : unitInterval, upper t - lower t =
      width * (1 - (t : ℝ)) ^ (1 / (α + 1)))
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hsmall : Tendsto (fun n => stableScaleTime α ν (scale n) / n) atTop (𝓝 0))
    {D : ℝ} (hD : d * C * 2 ^ α * width ^ (-α) * (α + 1) / τ *
      (1 - (1 - τ) ^ (1 / (α + 1))) < D) :
    ∀ᶠ n in atTop, ∀ initial : ℝ,
      iidSequenceLaw ν {increment : ℕ → ℝ | ∀ j : Fin (horizon n + 1),
        lower (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n)) ≤
          initial + (scale n)⁻¹ * AdditivePath.displacement j increment ∧
        initial + (scale n)⁻¹ * AdditivePath.displacement j increment ≤
          upper (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n))} ≤
        ENNReal.ofReal (Real.exp (D * (horizon n : ℝ) / stableScaleTime α ν (scale n))) := by
  have hα := hEscape.isStableClockProcessLaw.strictlyStable.isAlphaStable.alpha_pos
  let l : C(unitInterval, ℝ) :=
    ⟨fun t => lower (Set.projIcc 0 1 zero_le_one (τ * t)), by fun_prop⟩
  let u : C(unitInterval, ℝ) :=
    ⟨fun t => upper (Set.projIcc 0 1 zero_le_one (τ * t)), by fun_prop⟩
  have hwidth' (t : unitInterval) : u t - l t =
      width * (1 - τ * (t : ℝ)) ^ (1 / (α + 1)) := by
    have ht : τ * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact mul_nonneg hτ.le t.property.1
      · nlinarith [t.property.2]
    simpa only [l, u, ContinuousMap.coe_mk, Set.projIcc_of_mem zero_le_one ht] using
      hwidth (Set.projIcc 0 1 zero_le_one (τ * t))
  have hsep (t : unitInterval) : l t < u t := by
    have hb : 0 < 1 - τ * (t : ℝ) := by nlinarith [t.property.2]
    have hp := mul_pos hw (Real.rpow_pos_of_pos hb (1 / (α + 1)))
    rw [← hwidth' t] at hp
    linarith
  have he := shrinking_width_energy hα hτ hτ1 hw l u hwidth'
  apply prefix_upper_of_stable_attraction ν hDOA hEscape hd hclock lower upper horizon
    hτ hratio hsep scale hscale hsmall
  change d * C * 2 ^ α * continuousBoundaryRealEnergy α l u < D
  rw [he]
  convert hD using 1
  ring

/-- Critical norming converts the prefix estimate to the source survival scale. -/
theorem shrinking_prefix_upper_of_critical_scale
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α μ P C) (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α ν (B n) / (n : ℝ)) atTop (𝓝 d))
    (lower upper : C(unitInterval, ℝ)) (horizon : ℕ → ℕ)
    {τ width : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hw : 0 < width)
    (hratio : Tendsto (fun n => (horizon n : ℝ) / n) atTop (𝓝 τ))
    (hwidth : ∀ t : unitInterval, upper t - lower t =
      width * (1 - (t : ℝ)) ^ (1 / (α + 1)))
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hbalance : Tendsto (fun n => scale n * stableScaleTime α ν (scale n) / n)
      atTop (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ initial : ℝ,
      iidSequenceLaw ν {increment : ℕ → ℝ | ∀ j : Fin (horizon n + 1),
        lower (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n)) ≤
          initial + (scale n)⁻¹ * AdditivePath.displacement j increment ∧
        initial + (scale n)⁻¹ * AdditivePath.displacement j increment ≤
          upper (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n))} ≤
        ENNReal.ofReal (Real.exp (scale n *
          (d * C * 2 ^ α * width ^ (-α) * (α + 1) *
            (1 - (1 - τ) ^ (1 / (α + 1))) + ε))) := by
  intro ε hε
  let L := d * C * 2 ^ α * width ^ (-α) * (α + 1) *
    (1 - (1 - τ) ^ (1 / (α + 1)))
  let D := L / τ + ε / (2 * τ)
  have hD : d * C * 2 ^ α * width ^ (-α) * (α + 1) / τ *
      (1 - (1 - τ) ^ (1 / (α + 1))) < D := by
    have he : d * C * 2 ^ α * width ^ (-α) * (α + 1) / τ *
        (1 - (1 - τ) ^ (1 / (α + 1))) = L / τ := by dsimp [L]; ring
    rw [he]
    dsimp [D]
    linarith [div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 2) hτ)]
  have hsmall : Tendsto (fun n => stableScaleTime α ν (scale n) / n)
      atTop (𝓝 0) := by
    have h := hbalance.div_atTop hscale
    apply h.congr'
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn
    change (scale n * stableScaleTime α ν (scale n) / (n : ℝ)) / scale n =
      stableScaleTime α ν (scale n) / n
    field_simp
  have hbound := shrinking_prefix_upper_of_stable_attraction ν hDOA hEscape hd hclock
    lower upper horizon hτ hτ1 hw hratio hwidth scale hscale hsmall hD
  have hrate : Tendsto (fun n => (D * (horizon n : ℝ) /
      stableScaleTime α ν (scale n)) / scale n) atTop (𝓝 (L + ε / 2)) := by
    have h := (hratio.div hbalance (by norm_num : (1 : ℝ) ≠ 0)).const_mul D
    have hconst : D * (τ / 1) = L + ε / 2 := by dsimp [D]; field_simp
    rw [hconst] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change D * (((horizon n : ℝ) / n) /
      (scale n * stableScaleTime α ν (scale n) / n)) =
        (D * (horizon n : ℝ) / stableScaleTime α ν (scale n)) / scale n
    field_simp
  filter_upwards [hbound, hscale.eventually_gt_atTop 0,
    hrate.eventually (gt_mem_nhds (show L + ε / 2 < L + ε by linarith))] with n hn hs hr
  intro initial
  refine (hn initial).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hh := (div_lt_iff₀ hs).mp hr
  simpa only [L, mul_comm] using hh.le

private lemma critical_curve_cost_le {α θ width K t : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hcrit : θ = K * width ^ (-α) - width / (α + 1)) :
    θ * t - width * (1 - t) ^ (1 / (α + 1)) -
      K * width ^ (-α) * (α + 1) * (1 - (1 - t) ^ (1 / (α + 1))) ≤ -width := by
  have ha : 0 < α + 1 := by linarith
  have hr0 : 0 ≤ 1 / (α + 1) := by positivity
  have hr1 : 1 / (α + 1) ≤ 1 := (div_le_one ha).2 (by linarith)
  have h := rpow_one_add_le_one_add_mul_self (s := -t)
    (by linarith [ht.2]) hr0 hr1
  rw [show 1 + -t = 1 - t by ring] at h
  have hb : t ≤ (α + 1) * (1 - (1 - t) ^ (1 / (α + 1))) := by
    have hh := mul_le_mul_of_nonneg_left h ha.le
    have he : (α + 1) * (1 + 1 / (α + 1) * -t) = α + 1 - t := by field_simp; ring
    rw [he] at hh
    nlinarith
  have hc : K * width ^ (-α) * (α + 1) = θ * (α + 1) + width := by
    have hh := congrArg (fun x : ℝ => x * (α + 1)) hcrit
    field_simp at hh
    nlinarith [hh]
  have hp := mul_le_mul_of_nonneg_left hb hθ
  rw [hc]
  nlinarith [hp]

/-- The finite exponential optimization in Mallein v2 Lemma 3.3, p.9.
The supplied prefix probabilities are assembled separately from actual
small deviations; a near-by mesh endpoint incurs only the displayed error. -/
theorem shrinking_crossing_sum_le
    {ι : Type*} [Fintype ι] {α θ width K a ε η : ℝ}
    (hα : 0 < α) (hθ : 0 ≤ θ) (ha : 0 ≤ a)
    (hcrit : θ = K * width ^ (-α) - width / (α + 1))
    (time endpoint : ι → ℝ) (p : ι → ℝ≥0∞)
    (htime : ∀ i, time i ∈ Set.Icc (0 : ℝ) 1)
    (hnear : ∀ i, θ * endpoint i - width * (1 - endpoint i) ^ (1 / (α + 1)) ≤
      θ * time i - width * (1 - time i) ^ (1 / (α + 1)) + ε)
    (hp : ∀ i, p i ≤ ENNReal.ofReal (Real.exp
      (a * (η - K * width ^ (-α) * (α + 1) *
        (1 - (1 - time i) ^ (1 / (α + 1))))))) :
    (∑ i, ENNReal.ofReal (Real.exp
      (a * (θ * endpoint i - width * (1 - endpoint i) ^ (1 / (α + 1))))) * p i) ≤
      (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (a * (-width + ε + η))) := by
  calc
    _ ≤ ∑ _i : ι, ENNReal.ofReal (Real.exp (a * (-width + ε + η))) := by
      apply Finset.sum_le_sum
      intro i hi
      refine (mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp
        (a * (θ * endpoint i - width * (1 - endpoint i) ^ (1 / (α + 1)))))))
          (hp i)).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hc := critical_curve_cost_le hα hθ (htime i) hcrit
      have ht : θ * endpoint i - width * (1 - endpoint i) ^ (1 / (α + 1)) -
          K * width ^ (-α) * (α + 1) *
            (1 - (1 - time i) ^ (1 / (α + 1))) ≤ -width + ε := by
        linarith [hnear i]
      have hh := add_le_add_right (mul_le_mul_of_nonneg_left ht ha) (a * η)
      convert hh using 1 <;> ring
    _ = _ := by simp [nsmul_eq_mul]


/-- Actual-tree finite first-crossing bound in the proof of Mallein v2
Lemma 3.3, p.9, after obtaining the mesh-prefix probability bounds. -/
theorem measure_survival_le_of_shrinking_prefix_bounds
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (N : ℕ)
    (lower upper : ℕ → ℝ) (hstart : lower 0 < 0) (hend : upper N ≤ lower N)
    {α θ width K a ε η : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (ha : 0 ≤ a)
    (hcrit : θ = K * width ^ (-α) - width / (α + 1))
    (time : Fin N → ℝ) (htime : ∀ k, time k ∈ Set.Icc (0 : ℝ) 1)
    (hcurve : ∀ k : Fin N, lower (k + 1) =
      a * (θ * ((k + 1 : ℕ) : ℝ) / N -
        width * (1 - ((k + 1 : ℕ) : ℝ) / N) ^ (1 / (α + 1))))
    (hnear : ∀ k : Fin N,
      θ * ((k + 1 : ℕ) : ℝ) / N -
        width * (1 - ((k + 1 : ℕ) : ℝ) / N) ^ (1 / (α + 1)) ≤
      θ * time k - width * (1 - time k) ^ (1 / (α + 1)) + ε)
    (hp : ∀ k : Fin N, tiltedIncrementFieldLaw φ μ {increment |
        ∀ j : Fin (k + 1), lower j < history (k + 1) 0 increment j.castSucc ∧
          history (k + 1) 0 increment j.castSucc ≤ upper j} ≤
      ENNReal.ofReal (Real.exp (a * (η - K * width ^ (-α) * (α + 1) *
        (1 - (1 - time k) ^ (1 / (α + 1))))))) :
    offspringFieldLaw μ (hasPathHistoryIn (ι := ι) φ N 0
      {p | ∀ j : Fin (N + 1), p j ≤ upper j}) ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (a * (-width + ε + η))) := by
  have h := BarrierSteps.firstMoment_crossing_bound φ μ hboundary N 0 lower upper hstart hend
  refine h.trans ?_
  have hsum := shrinking_crossing_sum_le hα hθ ha hcrit time
    (fun k : Fin N => ((k + 1 : ℕ) : ℝ) / N)
    (fun k => tiltedIncrementFieldLaw φ μ {increment |
      ∀ j : Fin (k + 1), lower j < history (k + 1) 0 increment j.castSucc ∧
        history (k + 1) 0 increment j.castSucc ≤ upper j}) htime
    (by intro k; simpa only [mul_div_assoc] using hnear k) hp
  simpa only [sub_zero, hcurve, mul_div_assoc, Fintype.card_fin] using hsum

#print axioms shrinking_prefix_upper_of_critical_scale
#print axioms shrinking_prefix_upper_of_stable_attraction
#print axioms shrinking_crossing_sum_le
#print axioms measure_survival_le_of_shrinking_prefix_bounds
end LiteratureProofTest.Mallein2018Stable.BarrierUpper
