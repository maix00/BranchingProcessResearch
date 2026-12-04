/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Analysis.Asymptotics.Scale.Block.Length
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Critical
import Mathlib.Tactic

/-!
# Logarithmic windows inside polynomial selection horizons

## Internal proof declarations

* `LiteratureProofTest.Mallein2018Stable.Lemmas.Selection.exists_clock_logarithmic_square_bound`:
  divergence of the actual truncated-moment clock implies κ(log N)≤C(log N)²
  eventually, with no finite variance assumption.
* `LiteratureProofTest.Mallein2018Stable.Lemmas.Selection.eventually_selected_window_margin`:
  if κ_N→∞ and κ_N≤C(log N)² eventually, then for h,s,η,d>0,
  d<1, m=floor(h log N κ_N), n=floor(N^η), R=(1+2η)log N,
  ν=s/κ_N eventually satisfy 1≤m≤n, -ν≤R and m(R+ν)<dνn.

* `LiteratureProofTest.Mallein2018Stable.Lemmas.Selection.tendsto_clock_log_div_polynomial_floor`:
  the same derived clock bound gives κ_N(log N+1)/floor(N^η)→0,
  for the expected endpoint error.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.7 pp.16–17. This retains an independent
slope margin d and polynomial time exponent η. Native logarithm/power
asymptotics and floor ratios provide the deterministic window remainder.
-/
public section
namespace LiteratureProofTest.Mallein2018Stable.Lemmas.Selection
open BranchProc BranchProc.ProbabilityTheory _root_.Filter _root_.MeasureTheory
open scoped _root_.Topology

theorem exists_clock_logarithmic_square_bound
    {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {α : ℝ}
    (ht : Tendsto (fun N : ℕ => stableScaleTime α ν (Real.log (N : ℝ))) atTop atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      stableScaleTime α ν (Real.log (N : ℝ)) ≤ C*Real.log (N : ℝ)^2 := by
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hR,hκ⟩ := ((hL.eventually_gt_atTop 0).and (ht.eventually_gt_atTop 0)).exists
  let R := Real.log (N : ℝ)
  have hV : 0 < truncatedSecondMoment ν R := by
    have hn : 0 ≤ truncatedSecondMoment ν R := integral_nonneg (fun x => sq_nonneg x)
    have hz : truncatedSecondMoment ν R ≠ 0 := by
      intro hz
      simp [stableScaleTime,stableSlowVariation,show truncatedSecondMoment ν (Real.log (N : ℝ))=0 from hz] at hκ
    exact lt_of_le_of_ne hn (Ne.symm hz)
  refine ⟨1/truncatedSecondMoment ν R,by positivity,?_⟩
  filter_upwards [hL.eventually_ge_atTop R] with k hk
  have hp : 0 < Real.log (k : ℝ) := hR.trans_le hk
  have hm := truncatedSecondMoment_mono ν hR.le hk
  rw [stableScaleTime_eq_square_div_truncatedSecondMoment hp (hV.trans_le hm)]
  have h := div_le_div_of_nonneg_left (sq_nonneg (Real.log (k : ℝ))) hV hm
  simpa [div_eq_mul_inv,mul_comm] using h

theorem eventually_selected_window_margin {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop atTop) {C h s η d : ℝ}
    (hC : 0 < C) (hh : 0 < h) (hs : 0 < s) (hη : 0 < η)
    (hd : 0 < d) (hd₁ : d < 1)
    (hbound : ∀ᶠ N : ℕ in atTop, κ N ≤ C*Real.log (N : ℝ)^2) :
    ∀ᶠ N : ℕ in atTop,
      let m := ⌊h*(Real.log (N : ℝ)*κ N)⌋₊
      let n := ⌊(N : ℝ)^η⌋₊
      let R := (1+2*η)*Real.log (N : ℝ)
      0 < m ∧ m ≤ n ∧ -(s/κ N) ≤ R ∧
        (m : ℝ)*(R+s/κ N) < d*(s/κ N)*n := by
  let L := fun N : ℕ => Real.log (N : ℝ)
  let Q := fun N : ℕ => (N : ℝ)^η
  let m := fun N : ℕ => ⌊h*(L N*κ N)⌋₊
  let n := fun N : ℕ => ⌊Q N⌋₊
  let D := (1+2*η)*C+s
  let A := h*C*D
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hQ : Tendsto Q atTop atTop := (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  have hmpos : ∀ᶠ N in atTop, 0 < m N :=
    Asymptotics.eventually_floorBlockLength_pos
      ((hL.atTop_mul_atTop₀ hκ).const_mul_atTop hh)
  have hfloor := Asymptotics.tendsto_floorBlockLength_div_argument hQ
  have hnlarge : ∀ᶠ N in atTop, Q N/2 < (n N : ℝ) := by
    filter_upwards [hfloor.eventually (Ioi_mem_nhds (by norm_num : (1/2 : ℝ)<1)),
      hQ.eventually_gt_atTop 0] with N hn hp
    change (1/2 : ℝ)<(n N : ℝ)/Q N at hn
    have := (lt_div_iff₀ hp).mp hn
    linarith
  have hlittle : Tendsto (fun N => L N^6/Q N) atTop (𝓝 0) := by
    have ht := (_root_.isLittleO_log_rpow_rpow_atTop (6 : ℝ) hη).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    convert ht using 1
    funext N
    norm_num [L,Q,Function.comp_def]
  have hsmall : ∀ᶠ N in atTop, A*L N^6 < d*s*(Q N/2) := by
    have ht : Tendsto (fun N => A*(L N^6/Q N)) atTop (𝓝 0) := by
      simpa using hlittle.const_mul A
    filter_upwards [ht.eventually (Iio_mem_nhds (by positivity : (0 : ℝ)<d*s/2)),
      hQ.eventually_gt_atTop 0] with N hn hp
    change A*(L N^6/Q N)<d*s/2 at hn
    have := (div_lt_iff₀ hp).mp (show (A*L N^6)/Q N<d*s/2 by simpa [mul_div_assoc] using hn)
    nlinarith
  filter_upwards [hmpos,hnlarge,hsmall,hbound,hL.eventually_ge_atTop 1,
    hκ.eventually_gt_atTop 0] with N hm hn hsm hb hLone hk
  have hLpos : 0 < L N := by linarith
  have hL3 : 1 ≤ L N^3 := one_le_pow₀ hLone
  have hR : 0 ≤ (1+2*η)*L N := by positivity
  have hmle : (m N : ℝ) ≤ h*C*L N^3 := by
    calc
      _ ≤ h*(L N*κ N) := Nat.floor_le (by positivity)
      _ ≤ h*(L N*(C*L N^2)) := by gcongr
      _ = _ := by ring
  have hBle : (1+2*η)*L N*κ N+s ≤ D*L N^3 := by
    calc
      _ ≤ (1+2*η)*L N*(C*L N^2)+s := by gcongr
      _ ≤ (1+2*η)*C*L N^3+s*L N^3 := by nlinarith
      _ = _ := by dsimp [D]; ring
  have hf : (m N : ℝ)*((1+2*η)*L N*κ N+s) < d*s*n N := by
    calc
      _ ≤ (h*C*L N^3)*(D*L N^3) :=
        mul_le_mul hmle hBle (by positivity) (by positivity)
      _ = A*L N^6 := by dsimp [A]; ring
      _ < d*s*(Q N/2) := hsm
      _ < d*s*n N := by gcongr
  have hmargin : (m N : ℝ)*((1+2*η)*L N+s/κ N) < d*(s/κ N)*n N := by
    apply (mul_lt_mul_iff_left₀ hk).mp
    convert hf using 1 <;> field_simp
  have hmn : m N ≤ n N := by
    have hν : 0 < s/κ N := div_pos hs hk
    have hmν : (m N : ℝ)*(s/κ N) ≤ (m N : ℝ)*((1+2*η)*L N+s/κ N) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (m N)) hR]
    have hnν : d*(s/κ N)*n N ≤ (s/κ N)*n N := by
      have ha := mul_le_mul_of_nonneg_right hd₁.le hν.le
      simpa using mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (n N))
    have hmnR : (m N : ℝ) < n N := (mul_lt_mul_iff_right₀ hν).mp (by nlinarith)
    exact_mod_cast hmnR.le
  exact ⟨hm,hmn,by have := div_pos hs hk; linarith,hmargin⟩

theorem tendsto_clock_log_div_polynomial_floor {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop atTop) {C η : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hbound : ∀ᶠ N : ℕ in atTop, κ N ≤ C*Real.log (N : ℝ)^2) :
    Tendsto (fun N : ℕ => κ N*(Real.log (N : ℝ)+1)/⌊(N : ℝ)^η⌋₊) atTop (𝓝 0) := by
  let L := fun N : ℕ => Real.log (N : ℝ)
  let Q := fun N : ℕ => (N : ℝ)^η
  let n := fun N : ℕ => ⌊Q N⌋₊
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hQ : Tendsto Q atTop atTop := (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  have hfloor := Asymptotics.tendsto_floorBlockLength_div_argument hQ
  have hsmall : Tendsto (fun N => 4*C*(L N^3/Q N)) atTop (𝓝 0) := by
    have ht := ((_root_.isLittleO_log_rpow_rpow_atTop (3 : ℝ) hη).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (4*C)
    convert ht using 1
    · funext N; norm_num [L,Q,Function.comp_def]
    · ring
  apply squeeze_zero' ?_ ?_ hsmall
  · filter_upwards [hκ.eventually_ge_atTop 0,hL.eventually_ge_atTop 1] with N hk hl
    exact div_nonneg (mul_nonneg hk (by dsimp [L] at hl; linarith)) (Nat.cast_nonneg _)
  · filter_upwards [hκ.eventually_ge_atTop 0,hL.eventually_ge_atTop 1,hbound,
      hQ.eventually_gt_atTop 0,
      hfloor.eventually (Ioi_mem_nhds (by norm_num : (1/2 : ℝ)<1))] with N hk hl hb hq hn
    have hn' : Q N/2 ≤ (n N : ℝ) := by
      change (1/2 : ℝ)<(n N : ℝ)/Q N at hn
      have h := (lt_div_iff₀ hq).mp hn
      linarith
    have hln : 0 ≤ L N := by linarith
    change κ N*(L N+1)/(n N) ≤ _
    calc
      _ ≤ (C*L N^2)*(2*L N)/(Q N/2) :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hn').trans
          (div_le_div_of_nonneg_right (mul_le_mul hb (by linarith) (by linarith) (by positivity)) (by positivity))
      _ = _ := by field_simp; ring

end LiteratureProofTest.Mallein2018Stable.Lemmas.Selection
