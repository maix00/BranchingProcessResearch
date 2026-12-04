/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import LiteratureProofTest.Mallein2018Stable.BarrierBounds
public import BranchProc.Analysis.Asymptotics.Scale.Power.Basic
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Critical
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility
public import BranchProc.Analysis.Asymptotics.Scale.Block.Length

/-!
# Remark 3.2 and the parameter gap in Lemma 4.7

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.RemarkScale.inverse_width_asymptotic`:
  the exact source root equation gives θ^(1/α)w→K^(1/α).
* `LiteratureProofTest.Mallein2018Stable.RemarkScale.critical_time_scale_ratio`:
  critical scale balance and H_n/n→t>0 give a_(H_n)/a_n→t^(1/(α+1)).
* `LiteratureProofTest.Mallein2018Stable.RemarkScale.polynomial_slack`:
  fixed slope slack d∈(0,1) permits an independent polynomial exponent η>0,
  with normalized root coefficient eventually above 1+2η.
* `LiteratureProofTest.Mallein2018Stable.RemarkScale.gaussian_unit_clock_forces_unit_variance`:
  the native Gaussian clock identification prevents silently keeping a
  non-unit Gaussian limit when the raw clock is reset to one.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Remark 3.2 p.8 and proof of Lemma 4.7 p.16.
The Lemma 4.7 parameter choice is repaired by separating slope and polynomial
slack. These deterministic steps do not claim the printed (1.6)–(1.7)
clock/tail calibration or the physical N-BRW conclusion of Lemma 4.7.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.RemarkScale
open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology
set_option backward.isDefEq.respectTransparency false

/-- The source inverse-width asymptotic without a continuity hypothesis on
any selected roots. -/
theorem inverse_width_asymptotic {I : Type*} {l : Filter I}
    {θ w : I → ℝ} {α K : ℝ} (hα : 0 < α)
    (hθ : Tendsto θ l atTop) (hw : ∀ᶠ i in l, 0 < w i)
    (hc : ∀ᶠ i in l, θ i=K*(w i)^(-α)-w i/(α+1)) :
    Tendsto (fun i => (θ i)^(1/α)*w i) l (𝓝 (K^(1/α))) := by
  apply (Asymptotics.tendsto_powerBalance_root hα
    (show 0 < α+1 by linarith) (show 0 ≤ 1/(α+1) by positivity) hθ hw ?_).2
  filter_upwards [hw,hc] with i hi hc
  rw [Real.rpow_neg hi.le] at hc
  rw [hc,Real.rpow_add hi,Real.rpow_one]
  field_simp
  ; ring

/-- Time changes, including floor(t*n), act on the actual critical scale.
There is no new regular-variation assumption on the chosen sequence a. -/
theorem critical_time_scale_ratio
    {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {α t : ℝ} {a : ℕ → ℝ} {H : ℕ → ℕ}
    (hα : 0 < α) (hα₂ : α ≤ 2) (ht : 0 < t)
    (hslow : Asymptotics.IsSlowlyVaryingAtTop (stableSlowVariation α ν))
    (ha : Tendsto a atTop atTop)
    (hbal : Tendsto (fun n => a n*stableScaleTime α ν (a n)/n) atTop (𝓝 1))
    (hH : Tendsto (fun n => (H n : ℝ)/n) atTop (𝓝 t)) :
    Tendsto (fun n => a (H n)/a n) atTop (𝓝 (t^(1/(α+1)))) := by
  have hprod := hH.pos_mul_atTop ht tendsto_natCast_atTop_atTop
  have hHtop : Tendsto H atTop atTop := tendsto_natCast_atTop_iff.mp (hprod.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change (H n : ℝ)/n*n=(H n : ℝ)
    exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')))
  have hratio : Tendsto (fun n => a (H n)*stableScaleTime α ν (a (H n)) /
      (a n*stableScaleTime α ν (a n))) atTop (𝓝 t) := by
    have h := ((hbal.comp hHtop).mul hH).div hbal one_ne_zero
    simp only [one_mul,div_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ),hHtop.eventually_gt_atTop 0] with n hn hHn
    change (a (H n)*stableScaleTime α ν (a (H n))/(H n) * ((H n : ℝ)/n)) /
      (a n*stableScaleTime α ν (a n)/n)=_
    field_simp
  exact StableScaleTime.tendsto_scale_div_of_criticalClock_ratio
    hα hα₂ ht hslow ha (ha.comp hHtop) hratio

/-- A separate polynomial slack is available for every fixed positive slope
slack. This does not assert the stronger same-epsilon claim in the source. -/
theorem polynomial_slack {I : Type*} {l : Filter I}
    {θ w : I → ℝ} {α K d : ℝ} (hα : 0 < α) (hK : 0 < K)
    (hd : 0 < d) (hd₁ : d < 1) (hθ : Tendsto θ l atTop)
    (hw : ∀ᶠ i in l, 0 < w i)
    (hc : ∀ᶠ i in l, θ i=K*(w i)^(-α)-w i/(α+1)) :
    ∃ η : ℝ, 0 < η ∧ 2*η < 1/(1-d)^(1/α)-1 ∧
      ∀ᶠ i in l, 1+2*η < (θ i)^(1/α)*w i /
        (K^(1/α)*(1-d)^(1/α)) := by
  have hp : 0 < (1-d)^(1/α) := Real.rpow_pos_of_pos (by linarith) _
  have hlt : (1-d)^(1/α) < 1 :=
    Real.rpow_lt_one (by linarith) (by linarith) (one_div_pos.mpr hα)
  have hq : 1 < 1/(1-d)^(1/α) := (one_lt_div hp).2 hlt
  let η := (1/(1-d)^(1/α)-1)/4
  have hη : 0 < η := by dsimp [η]; linarith
  have hgap : 2*η < 1/(1-d)^(1/α)-1 := by dsimp [η]; linarith
  refine ⟨η,hη,hgap,?_⟩
  have h := (inverse_width_asymptotic hα hθ hw hc).div_const
    (K^(1/α)*(1-d)^(1/α))
  have he : K^(1/α)/(K^(1/α)*(1-d)^(1/α))=1/(1-d)^(1/α) := by
    field_simp
  rw [he] at h
  exact h.eventually (lt_mem_nhds (by linarith : 1+2*η < 1/(1-d)^(1/α)))

/-- Resetting a raw Gaussian clock to one requires standardizing its limit. -/
theorem gaussian_unit_clock_forces_unit_variance
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {v : NNReal} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν (gaussianReal 0 v) B (fun _ => 0))
    (hv : v ≠ 0)
    (hclock : Tendsto (fun n => stableScaleTime 2 ν (B n)/(n : ℝ)) atTop (𝓝 1)) :
    v=1 := by
  have he := tendsto_nhds_unique
    (hDOA.tendsto_stableScaleTime_div_of_gaussian hv) hclock
  exact_mod_cast (inv_eq_one.mp he)

-- At alpha=1, slope slack d=1/4 leaves a limiting exponent 4/3,
-- below 1+2*d=3/2. The source's same-slack inference is not justified
-- by this limiting coefficient; the repaired eta above is independent.
example : 1/(1-(1/4 : ℝ))^(1/(1 : ℝ)) < 1+2*(1/4 : ℝ) := by
  norm_num

#print axioms inverse_width_asymptotic
#print axioms critical_time_scale_ratio
#print axioms polynomial_slack
#print axioms gaussian_unit_clock_forces_unit_variance
