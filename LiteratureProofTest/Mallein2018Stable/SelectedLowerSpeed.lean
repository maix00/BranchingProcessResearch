/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import LiteratureProofTest.Mallein2018Stable.SelectedCycleSpeed
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.InitialPopulation.Speed.Transport
import LiteratureProofTest.Mallein2018Stable.Lemmas.Selection.Scales

/-!
# Original square-moment restart lower speed in the raw stable clock

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2 §4.4 pp.18–19, reflected to minimum selection.

## Public declarations

* `exists_speeds_with_upper_rawClock_rate`: actual original-field endpoint speeds from every deterministic
  full-capacity initial population exist almost surely, with eventual κ(log N)v_N<c for every c>K. It retains
  the source extreme-child square moment (1.10), and the certificate
  K=-b C 2^α. Only a sufficiently large fixed deadline multiplier is used.
  The source right-selection speed has the opposite sign and hence a lower bound.

No absolute-root printed norming or first-moment weakening is assumed.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.SelectedLowerSpeed
open BranchProc BranchProc.ProbabilityTheory BranchProc.Asymptotics
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

theorem exists_speeds_with_upper_rawClock_rate
    (μ : Measure (Step ℕ ℝ)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization realPotential μ)
    (hne : μ nonemptySupport=1) (ho : μ (orderedBySteps realPotential)=1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ)
    (hs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ)
    {limit : Measure ℝ} [IsProbabilityMeasure limit] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : letI := tiltedPotentialLaw_isProbability realPotential μ hb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw realPotential (-1) μ) limit B (fun _ => 0))
    (hStable : IsAlphaStable α limit) (hcdf : 0 < cdf limit 0 ∧ cdf limit 0 < 1)
    (htail : Tendsto (fun R => stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ) R *
      (∫⁻ ξ, ∑' i, realizedPotentialWeight realPotential (-1) ξ i *
        (if R < relativeSpinalWeight realPotential (ξ,i) then 1 else 0) ∂μ).toReal)
      atTop (𝓝 0))
    (horder : ∀ N, LinearOrder (RootIndexed.TreeNode (Fin N) ℕ)) :
    ∃ K : ℝ, 0 < K ∧ (∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ)
        (B n)/(n : ℝ)) atTop (𝓝 b) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α limit unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α limit (P : Measure _) C ∧ K = -b*C*2^α) ∧
      ∃ speed : ℕ → ℝ,
        (∀ N, 0 < N → letI := horder N
          ∀ initial : Fin N → ℝ, ∀ᵐ field ∂finiteRootStepFieldLaw μ N,
            HasAsymptoticSpeed (𝕜 := ℝ)
              (selectedPopulationEndpointTrajectoryWithParameter N (initial,field)) (speed N)) ∧
        ∀ c : ℝ, K < c → ∀ᶠ N : ℕ in atTop,
          stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ)
            (Real.log (N : ℝ))*speed N < c := by
  classical
  let _ := tiltedPotentialLaw_isProbability realPotential μ hb
  obtain ⟨K,hK,hcert,hprob⟩ := SelectedLower.exists_stretchedExponential_noCrossing_bound
    μ hb hne hsuper hDOA hStable hcdf htail horder
  have hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ := by
    have htwo := (memLp_two_iff_integrable_sq (value'_measurable 0).aestronglyMeasurable).mpr hs
    exact (htwo.integrable (by norm_num)).abs
  have hex (N : ℕ) : ∃ v : ℝ, ∀ hN : 0 < N,
      ∀ᵐ rows ∂generationEnvironmentLaw μ N,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * SelectedCycleLaw.run n rows ⟨0,hN⟩)
          atTop (𝓝 v) := by
    by_cases hN : 0 < N
    · obtain ⟨v,hv,_⟩ := SelectedCycleSpeed.exists_speed_le hN μ hb hne ho hs 1
        (by omega) 0 (by norm_num)
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun h => False.elim (hN h)⟩
  choose speed hspeed using hex
  refine ⟨K,hK,hcert,speed,?_,?_⟩
  · intro N hN
    let _ := horder N
    intro initial
    let rows := fun field t => selectedRootBatch (selectedPopulationRankRoots N initial) t field
    have hlaw := selectedPopulationRankBatch_hasLaw_generationEnvironment N initial μ
    have hr : ∀ᵐ field ∂finiteRootStepFieldLaw μ N,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * SelectedCycleLaw.run n (rows field) ⟨0,hN⟩)
          atTop (𝓝 (speed N)) :=
      ae_of_ae_map hlaw.aemeasurable (hlaw.map_eq.symm ▸ hspeed N hN)
    have hg : ∀ᵐ field ∂finiteRootStepFieldLaw μ N,
        ∀ t, IsGoodInfiniteOffspringBatch (rows field t) :=
      ae_of_ae_map hlaw.aemeasurable
        (hlaw.map_eq.symm ▸ generationEnvironmentLaw_ae_allGood μ (by
      simpa [totalPotentialWeight_real_neg_one] using
        hb.ae_totalPotentialWeight_ne_top realPotential μ) hne N)
    filter_upwards [hr,hg] with field hr hg
    have horigin : HasAsymptoticSpeed (𝕜 := ℝ)
        (fun n => infiniteOffspringRun (rows field) hg (fun _ => 0) n ⟨0,hN⟩)
        (speed N) := by
      change Tendsto _ atTop (𝓝 (speed N))
      simpa only [SelectedCycleLaw.run_eq_infiniteOffspringRun (rows field) hg,smul_eq_mul] using hr
    have hpos := selectedPopulationRankPosition_hasAsymptoticSpeed_of_originRun
      hN initial field hg (speed N) horigin
    have hcards := selectedPopulationTotalized_card_eq_of_rankedBatches_good N initial field hg
    apply hpos.congr'
    filter_upwards [] with n
    change (n : ℝ)⁻¹ * selectedPopulationRankPosition N n initial field ⟨0,hN⟩ =
      (n : ℝ)⁻¹ * selectedPopulationEndpointWithParameter N N n (initial,field)
    rw [selectedPopulationEndpointWithParameter_eq_rankZero N n hN initial field (hcards n)]
  · intro c hc
    let ε := (c-K)/(4*K)
    have hε : 0 < ε := div_pos (sub_pos.mpr hc) (by positivity)
    have hgap : (1+2*ε)*K < c := by dsimp [ε]; field_simp; nlinarith
    obtain ⟨δ,lam0,hδ,hlam0,hpr⟩ := hprob ε hε
    let lam := lam0+1
    have hlam : 0 < lam := by dsimp [lam]; linarith
    have hlam0' : lam0 < lam := by dsimp [lam]; linarith
    let κ := fun N : ℕ => stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ)
      (Real.log (N : ℝ))
    let H := fun N : ℕ => ⌊lam*(Real.log (N : ℝ)*κ N)⌋₊
    let I := ∫ ξ, (value' ξ 0)^2 ∂μ
    have hslow := hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
      (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable)
    have hκ : Tendsto κ atTop atTop :=
      (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos
        hStable.alpha_le_two hslow).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨C,hC,hκbound⟩ := Lemmas.Selection.exists_clock_logarithmic_square_bound hκ
    have herror := Lemmas.Selection.tendsto_clock_restart_square_error hκ hC hlam hδ
      (I := I) hκbound
    have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hHpos : ∀ᶠ N in atTop, 0 < H N :=
      Asymptotics.eventually_floorBlockLength_pos
        ((hL.atTop_mul_atTop₀ hκ).const_mul_atTop hlam)
    filter_upwards [hpr lam hlam0',hκ.eventually_gt_atTop 0,hHpos,
      eventually_gt_atTop (0 : ℕ),herror.eventually (Iio_mem_nhds (by linarith : (0 : ℝ)<c-(1+2*ε)*K))]
      with N hp hk hH hN he
    let _ := horder N
    let slope := (1+2*ε)*(K/κ N)
    have hmean := SelectedCycleMoment.cycle_mean_ratio_le hN μ hb hne ho hs (H N) hH slope
      (by dsimp [slope]; positivity)
    have hv := SelectedCycleSpeed.speed_le_cycle_mean hN μ hb hne ho hslot (H N) hH slope
      (speed N) (hspeed N hN)
    have hp' : (generationEnvironmentLaw μ N).real (SelectedFailure.failure hN (H N) slope) ≤
        Real.exp (-(N : ℝ)^δ) := by
      rw [measureReal_def,SelectedFailure.measure_failure_eq_noCrossing hN μ hb hne]
      exact (ENNReal.toReal_mono (by simp) hp).trans_eq (ENNReal.toReal_ofReal (Real.exp_nonneg _))
    have hsqrt : Real.sqrt ((generationEnvironmentLaw μ N).real
        (SelectedFailure.failure hN (H N) slope)) ≤ Real.exp (-(N : ℝ)^δ/2) := by
      apply (Real.sqrt_le_sqrt hp').trans_eq
      have heq : Real.exp (-(N : ℝ)^δ) = (Real.exp (-(N : ℝ)^δ/2))^2 := by
        rw [pow_two,← Real.exp_add]
        congr 1
        ring
      rw [heq,Real.sqrt_sq (Real.exp_nonneg _)]
    have hbnd := mul_le_mul_of_nonneg_left (hv.trans hmean) hk.le
    have herr : κ N*(Real.sqrt ((H N : ℝ)^2*N*I)*
        Real.sqrt ((generationEnvironmentLaw μ N).real (SelectedFailure.failure hN (H N) slope))) ≤
        κ N*Real.sqrt ((H N : ℝ)^2*N*I)*Real.exp (-(N : ℝ)^δ/2) := by
      nlinarith [mul_le_mul_of_nonneg_left hsqrt
        (mul_nonneg hk.le (Real.sqrt_nonneg ((H N : ℝ)^2*N*I)))]
    have hprincipal : κ N*slope = (1+2*ε)*K := by dsimp [slope]; field_simp
    change κ N*speed N < c
    dsimp only [I] at herr he
    rw [mul_add,hprincipal] at hbnd
    linarith

#print axioms exists_speeds_with_upper_rawClock_rate
end LiteratureProofTest.Mallein2018Stable.SelectedLowerSpeed
