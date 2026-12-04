/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import LiteratureProofTest.Mallein2018Stable.BarrierBounds
public import LiteratureProofTest.Mallein2018Stable.RemarkScale

/-!
# Actual barrier probabilities at a changed time

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.BarrierTimeChange.exists_eventually_largeTime_survival_bounds`:
  for every s>0, the actual raw BRW probability at H_n/n→h is ultimately
  between exp((−(K/s)^(1/α)−ε)a_n) and exp((−(K/s)^(1/α)+ε)a_n),
  for every sufficiently large fixed h. Here a_n κ_X(a_n)/n→1 and
  K=−d C 2^α uses one actual clock/escape tuple. No norming or time change
  of the random BRW itself is introduced.

The original BRW event, rather than a scalar walk or replacement tree, is
compared with the fixed-slope estimates at the actual integer horizon.
B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Remark 3.2, p.8, equations (3.5)–(3.6). The proof uses the same upper/lower barrier curves
and the exact critical-width equation. Explicit nearby widths choose the
rate error before the time factor; this replaces an unnecessary continuity
argument for an implicitly selected inverse, without changing the event or
probability proof. The source all-positive exact-root normalizer and literal
tail-prefactor calibration remain separate audited issues.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.BarrierTimeChange
open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.BranchingProcess
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

private theorem slope_mono {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) (n : ℕ) {s t : ℝ} (hst : s ≤ t) :
    offspringFieldLaw μ (hasPathHistoryIn φ n 0 {p | ∀ j : Fin (n+1), p j ≤ s*j}) ≤
      offspringFieldLaw μ (hasPathHistoryIn φ n 0 {p | ∀ j : Fin (n+1), p j ≤ t*j}) := by
  apply measure_mono
  rintro ω ⟨u,hu,hs,hp⟩
  exact ⟨u,hu,hs,fun j => (hp j).trans
    (mul_le_mul_of_nonneg_right hst (by positivity))⟩

private theorem changed_time_bounds {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E))
    {a : ℕ → ℝ} {H : ℕ → ℕ} {h b s lo up u w : ℝ}
    (ha : Tendsto a atTop atTop) (hHtop : Tendsto H atTop atTop)
    (hb : 0 < b) (hRatio : Tendsto (fun n => a (H n)/a n) atTop (𝓝 b))
    (hH : Tendsto (fun n => (H n : ℝ)/n) atTop (𝓝 h))
    (hlo : lo < s*h/b) (hup : s*h/b < up)
    (hLower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-(u+ε)*a n)) ≤
        offspringFieldLaw μ (hasPathHistoryIn φ n 0
          {p | ∀ j : Fin (n+1), p j ≤ (lo*a n/n)*j}))
    (hUpper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      offspringFieldLaw μ (hasPathHistoryIn φ n 0
          {p | ∀ j : Fin (n+1), p j ≤ (up*a n/n)*j}) ≤
        ENNReal.ofReal (Real.exp ((-w+ε)*a n)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp ((-u*b-ε)*a n)) ≤
        offspringFieldLaw μ (hasPathHistoryIn φ (H n) 0
          {p | ∀ j : Fin (H n+1), p j ≤ (s*a n/n)*j}) ∧
      offspringFieldLaw μ (hasPathHistoryIn φ (H n) 0
          {p | ∀ j : Fin (H n+1), p j ≤ (s*a n/n)*j}) ≤
        ENNReal.ofReal (Real.exp ((-w*b+ε)*a n)) := by
  let ζ := ε/(2*(b+1))
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζb : ζ*b < ε := by
    have hd : 0 < 2*(b+1) := by positivity
    dsimp [ζ]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hd).2
    nlinarith
  have hcoeff := (hH.const_mul s).div hRatio hb.ne'
  have hlowExp : Tendsto (fun n => (-(u+ζ))*(a (H n)/a n)) atTop
      (𝓝 ((-(u+ζ))*b)) := hRatio.const_mul (-(u+ζ))
  have hupExp : Tendsto (fun n => (-w+ζ)*(a (H n)/a n)) atTop
      (𝓝 ((-w+ζ)*b)) := hRatio.const_mul (-w+ζ)
  filter_upwards [hHtop.eventually (hLower ζ hζ),
    hHtop.eventually (hUpper ζ hζ),
    hcoeff.eventually (lt_mem_nhds hlo),hcoeff.eventually (gt_mem_nhds hup),
    hlowExp.eventually (lt_mem_nhds (show -u*b-ε < (-(u+ζ))*b by nlinarith)),
    hupExp.eventually (gt_mem_nhds (show (-w+ζ)*b < -w*b+ε by nlinarith)),
    ha.eventually_gt_atTop 0,(ha.comp hHtop).eventually_gt_atTop 0,
    hHtop.eventually_gt_atTop 0,eventually_gt_atTop (0 : ℕ)]
    with n hL hU hcL hcU heL heU han haH hHn hn
  change 0 < a (H n) at haH
  change lo < s*((H n : ℝ)/n)/(a (H n)/a n) at hcL
  change s*((H n : ℝ)/n)/(a (H n)/a n) < up at hcU
  have hHpos : (0 : ℝ)<H n := by exact_mod_cast hHn
  have hnpos : (0 : ℝ)<n := by exact_mod_cast hn
  have hform : (s*((H n : ℝ)/n)/(a (H n)/a n))*(a (H n)/(H n))=s*a n/n := by
    field_simp [haH.ne',han.ne',hHpos.ne',hnpos.ne']
  have hsL : lo*a (H n)/(H n) ≤ s*a n/n := by
    have h := mul_le_mul_of_nonneg_right hcL.le (div_nonneg haH.le hHpos.le)
    rw [hform] at h
    simpa only [mul_div_assoc] using h
  have hsU : s*a n/n ≤ up*a (H n)/(H n) := by
    have h := mul_le_mul_of_nonneg_right hcU.le (div_nonneg haH.le hHpos.le)
    rw [hform] at h
    simpa only [mul_div_assoc] using h
  constructor
  · apply le_trans ?_ (hL.trans (slope_mono φ μ (H n) hsL))
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right heL.le han.le
    simpa only [div_mul_cancel₀ _ han.ne',mul_assoc] using h
  · apply le_trans ((slope_mono φ μ (H n) hsU).trans hU)
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right heU.le han.le
    simpa only [div_mul_cancel₀ _ han.ne',mul_assoc] using h

private theorem slope_parameters {α K s e : ℝ} (hα : 0 < α) (hK : 0 < K) (hs : 0 < s)
    (he : 0 < e) (he₁ : e ≤ (K/s)^(1/α)) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, h₀ < h →
      let b := h^(1/(α+1))
      ∃ lo up w : ℝ, 0 < lo ∧ 0 < up ∧ 0 < w ∧
        lo < s*h/b ∧ s*h/b < up ∧
        up=K*w^(-α)-w/(α+1) ∧
        (K/lo)^(1/α)*b= (K/s)^(1/α)+e/2 ∧ w*b=(K/s)^(1/α)-e/2 := by
  let r := (K/s)^(1/α)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hK hs) _
  have hrpow : r^α=K/s := by
    dsimp [r]
    rw [← Real.rpow_mul (div_pos hK hs).le,mul_comm (1/α),
      mul_one_div_cancel hα.ne',Real.rpow_one]
  let γ := r-e/2
  let L := r+e/2
  change e ≤ r at he₁
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hγ₁ : γ < r := by dsimp [γ]; linarith
  have hL : r < L := by dsimp [L]; linarith
  have hpowγ : 0 < γ^α := Real.rpow_pos_of_pos hγ _
  have hpowγ₁ : γ^α < K/s := by
    rw [← hrpow]; exact Real.rpow_lt_rpow hγ.le hγ₁ hα
  let D := K/(γ^α)-s
  have hD : 0 < D := by
    dsimp [D]
    apply sub_pos.mpr
    apply (lt_div_iff₀ hpowγ).2
    have hh := (lt_div_iff₀ hs).1 hpowγ₁
    nlinarith
  let h₀ := γ/((α+1)*D)+1
  have hα₁ : 0 < α+1 := by linarith
  have hden : 0 < (α+1)*D := by positivity
  have hh₀ : 0 < h₀ := by dsimp [h₀]; positivity
  refine ⟨h₀,hh₀,?_⟩
  intro h hh
  have hhpos : 0 < h := hh₀.trans hh
  let b := h^(1/(α+1))
  have hb : 0 < b := Real.rpow_pos_of_pos hhpos _
  have hbpow : b^(α+1)=h := by
    dsimp [b]
    rw [← Real.rpow_mul hhpos.le,one_div_mul_cancel hα₁.ne',Real.rpow_one]
  have hbα : 0 < b^α := Real.rpow_pos_of_pos hb _
  have hhform : h/b=b^α := by
    rw [← hbpow,Real.rpow_add hb,Real.rpow_one,mul_div_cancel_right₀ _ hb.ne']
  have hdiv (c : ℝ) (hc : 0 < c) : (c/b)^(-α)=b^α/c^α := by
    rw [Real.rpow_neg (div_pos hc hb).le,Real.div_rpow hc.le hb.le,inv_div]
  let lo := K*(L/b)^(-α)
  let w := γ/b
  let up := K*w^(-α)-w/(α+1)
  have hlo : 0 < lo := mul_pos hK (Real.rpow_pos_of_pos (div_pos (by linarith) hb) _)
  have hw : 0 < w := div_pos hγ hb
  have hlow : lo < s*h/b := by
    have hLpos : 0 < L := hr.trans hL
    have hLpow : K/s < L^α := by
      rw [← hrpow]; exact Real.rpow_lt_rpow hr.le hL hα
    have hfactor : K/(L^α) < s := by
      apply (div_lt_iff₀ (Real.rpow_pos_of_pos hLpos α)).2
      have hh := (div_lt_iff₀ hs).1 hLpow
      nlinarith
    rw [mul_div_assoc,hhform]
    dsimp [lo]
    rw [hdiv L hLpos]
    have heq : K*(b^α/L^α)=(K/(L^α))*b^α := by ring
    rw [heq]
    exact mul_lt_mul_of_pos_right hfactor hbα
  have hbudget : γ/(α+1) < h*D := by
    have hthreshold : γ/((α+1)*D) < h := by dsimp [h₀] at hh; linarith
    have hm := (div_lt_iff₀ hden).1 hthreshold
    apply (div_lt_iff₀ hα₁).2
    nlinarith
  have hup : s*h/b < up := by
    have hid : (up-s*h/b)*b=h*D-γ/(α+1) := by
      dsimp [up,w]
      rw [hdiv γ hγ,← hbpow,Real.rpow_add hb,Real.rpow_one]
      dsimp [D]
      field_simp; ring
    have hp : 0 < (up-s*h/b)*b := by rw [hid]; linarith
    have hs := (mul_pos_iff_of_pos_right hb).1 hp
    linarith
  have hup₀ : 0 < up := (div_pos (mul_pos hs hhpos) hb).trans hup
  refine ⟨lo,up,w,hlo,hup₀,hw,hlow,hup,rfl,?_,?_⟩
  · have hid : K/lo=(L/b)^α := by
      dsimp [lo]
      rw [Real.rpow_neg (div_pos (by linarith : 0 < L) hb).le]
      field_simp
    rw [hid,← Real.rpow_mul (div_pos (by linarith : 0 < L) hb).le,
      mul_one_div_cancel hα.ne',Real.rpow_one,div_mul_cancel₀ _ hb.ne']
  · exact div_mul_cancel₀ _ hb.ne'

/-- Original-increment-clock, actual-BRW quantitative form of Mallein v2
Remark 3.2 (3.6). The outer large-time threshold is independent of the
chosen critical sequence and of the integer horizon approximation. -/
theorem exists_eventually_largeTime_survival_bounds
    {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ)
    {limit : Measure ℝ} [IsProbabilityMeasure limit] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : letI := tiltedPotentialLaw_isProbability φ μ hb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw φ (-1) μ) limit B (fun _ => 0))
    (hStable : IsAlphaStable α limit) (hcdf : 0 < cdf limit 0 ∧ cdf limit 0 < 1)
    (htail : Tendsto (fun R => stableScaleTime α (tiltedPotentialLaw φ (-1) μ) R *
      (∫⁻ ξ, ∑' i, realizedPotentialWeight φ (-1) ξ i *
        (if R < relativeSpinalWeight φ (ξ,i) then 1 else 0) ∂μ).toReal) atTop (𝓝 0)) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw φ (-1) μ) (B n)/(n : ℝ)) atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α limit unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α limit (P : Measure _) C ∧
          ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, h₀ < h →
            ∀ (scale : ℕ → ℝ), Tendsto scale atTop atTop →
              Tendsto (fun n => scale n*stableScaleTime α (tiltedPotentialLaw φ (-1) μ)
                (scale n)/n) atTop (𝓝 1) →
              ∀ H : ℕ → ℕ, Tendsto (fun n => (H n : ℝ)/n) atTop (𝓝 h) →
                ∀ᶠ n in atTop,
                  ENNReal.ofReal (Real.exp ((-(((-d*C*2^α)/s)^(1/α))-ε)*scale n)) ≤
                    offspringFieldLaw μ (hasPathHistoryIn φ (H n) 0
                      {p | ∀ j : Fin (H n+1), p j ≤ (s*scale n/n)*j}) ∧
                  offspringFieldLaw μ (hasPathHistoryIn φ (H n) 0
                      {p | ∀ j : Fin (H n+1), p j ≤ (s*scale n/n)*j}) ≤
                    ENNReal.ofReal (Real.exp ((-(((-d*C*2^α)/s)^(1/α))+ε)*scale n)) := by
  let := tiltedPotentialLaw_isProbability φ μ hb
  obtain ⟨d,hd,hclock,P,hP,C,hEscape,hLower⟩ :=
    BarrierLower.eventually_measure_survival_ge_exp_of_critical_scale φ μ hb hDOA hStable hcdf htail
  let K := -d*C*2^α
  have hK : 0 < K := by
    have h := mul_pos (mul_pos hd (neg_pos.mpr hEscape.negative))
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) α)
    simpa only [K,neg_mul,mul_neg] using h
  have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
    (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable)
  refine ⟨d,hd,hclock,P,hP,C,hEscape,?_⟩
  intro s hs ε hε
  let r := (K/s)^(1/α)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hK hs) _
  let e := min ε r
  have he : 0 < e := lt_min hε hr
  have he₁ : e ≤ r := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  obtain ⟨h₀,hh₀,hParams⟩ := slope_parameters hStable.alpha_pos hK hs he he₁
  refine ⟨h₀,hh₀,?_⟩
  intro h hh scale hscale hbalance H hH
  have hhpos : 0 < h := hh₀.trans hh
  let b := h^(1/(α+1))
  have hbpos : 0 < b := Real.rpow_pos_of_pos hhpos _
  obtain ⟨lo,up,w,hlo,hup,hw,hloθ,hθup,hroot,hlcoef,hwcoef⟩ := hParams h hh
  have hRatio := RemarkScale.critical_time_scale_ratio hStable.alpha_pos
    hStable.alpha_le_two hhpos hslow hscale hbalance hH
  have hHprod := hH.pos_mul_atTop hhpos tendsto_natCast_atTop_atTop
  have hHtop : Tendsto H atTop atTop := tendsto_natCast_atTop_iff.mp (hHprod.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change (H n : ℝ)/n*n=(H n : ℝ)
    exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')))
  have hL := hLower lo hlo scale hscale hbalance
  have hU := BarrierSurvival.eventually_measure_survival_le_exp_of_critical_scale
    φ μ hb hDOA hEscape hd hclock hup.le hw hroot scale hscale hbalance
  have hU' (ζ : ℝ) (hζ : 0 < ζ) : ∀ᶠ n in atTop,
      offspringFieldLaw μ (hasPathHistoryIn φ n 0
          {p | ∀ j : Fin (n+1), p j ≤ (up*scale n/n)*j}) ≤
        ENNReal.ofReal (Real.exp ((-w+ζ)*scale n)) := by
    have hh := hU ζ hζ
    have hform (n : ℕ) (j : Fin (n+1)) :
        (up*scale n/n)*(j : ℝ)=scale n*(up*((j : ℝ)/n)) := by ring
    simp_rw [hform]
    simpa only [mul_comm] using hh
  have hbound := changed_time_bounds φ μ hscale hHtop hbpos hRatio hH
    hloθ hθup hL hU' (show 0 < e/2 by positivity)
  filter_upwards [hbound,hscale.eventually_gt_atTop 0] with n hn han
  constructor
  · apply le_trans ?_ hn.1
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ han.le
    change -r-ε ≤ -((K/lo)^(1/α))*b-e/2
    change (K/lo)^(1/α)*b=r+e/2 at hlcoef
    nlinarith
  · apply le_trans hn.2
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ han.le
    change -w*b+e/2 ≤ -r+ε
    change w*b=r-e/2 at hwcoef
    nlinarith

#print axioms exists_eventually_largeTime_survival_bounds
