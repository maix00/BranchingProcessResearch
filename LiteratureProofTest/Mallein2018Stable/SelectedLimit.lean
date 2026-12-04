/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import LiteratureProofTest.Mallein2018Stable.SelectedSpeed
public import LiteratureProofTest.Mallein2018Stable.SelectedLowerSpeed
public import BranchProc.Probability.Process.Stable.PathLaw.SelfSimilarity
import LiteratureProofTest.Mallein2018Stable.Lemmas.Selection.Law

/-!
# Two-sided actual selected-speed limit at the original increment clock

## Public declarations

* `exists_speeds_with_rawClock_limit` combines the source upper and restart
  lower directions under the original extreme square moment (1.10). Actual
  endpoint speeds have fixed-N a.s./L1 convergence for every deterministic
  full-capacity initial vector, and κ_X(log N)v_N tends to one certified K>0.
  The reflected source sign gives κ_X(log N)(-v_N) -> -K. Here v_N
  denotes this header's minimum-selected speed; the paper denotes its actual
  maximum-selected speed by v_N and reserves ν_N for a positive comparison scale.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2 Theorem 1.1, §4.3–4.4. The two clock constants agree by
uniqueness of a scalar limit; the stable path laws agree by their existing
dense-coordinate uniqueness theorem, hence the escape-rate constants agree.
Actual fixed-N speeds agree by uniqueness on the same original field law.
K=-b*C*2^α retains the actual clock and escape-rate certificates. No printed
limiting-law/absolute-root calibration is assumed or asserted by this raw-clock
statement, and no first-moment weakening of (1.10) is claimed.
Fixed-N L1 convergence concerns the minimum endpoint divided by n as n -> infinity.
It is not a joint N/n scaling limit or an all-rank assertion from source Lemma 4.4.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.SelectedLimit
open BranchProc BranchProc.ProbabilityTheory BranchProc.Asymptotics
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

private theorem coefficient_unique {ν limit : Measure ℝ} [IsProbabilityMeasure limit]
    {α : ℝ} {B : ℕ → ℝ} {K J : ℝ}
    (hK : ∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => stableScaleTime α ν (B n)/(n : ℝ)) atTop (𝓝 b) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α limit unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α limit (P : Measure _) C ∧ K=-b*C*2^α)
    (hJ : ∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => stableScaleTime α ν (B n)/(n : ℝ)) atTop (𝓝 b) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α limit unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α limit (P : Measure _) C ∧ J=-b*C*2^α) :
    K=J := by
  obtain ⟨b,hb,hclock,P,hP,C,hC,rfl⟩ := hK
  obtain ⟨d,hd,hclock',Q,hQ,D,hD,rfl⟩ := hJ
  have hbd : b=d := tendsto_nhds_unique hclock hclock'
  have hpq : (P : Measure (CadlagPath unitInterval ℝ))=(Q : Measure (CadlagPath unitInterval ℝ)) := hP.unitInterval_measure_eq hQ
  have hD' : HasStableProcessEscapeRate α limit (P : Measure _) D := by
    simpa only [hpq] using hD
  have hcd : C=D := tendsto_nhds_unique hC.2.2.2.2 hD'.2.2.2.2
  rw [hbd,hcd]

theorem exists_speeds_with_rawClock_limit
    {E : Type*} [MeasurableSpace E]
    (L : StepLaw ℕ ℕ E) [IsProbabilityMeasure L.raw]
    (hb : HasBoundaryNormalization L.potential L.raw)
    (hne : L.raw nonemptySupport=1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂L.raw)
    (hs : Integrable (fun ξ => (L.displacement 0 ξ)^2) L.raw)
    {limit : Measure ℝ} [IsProbabilityMeasure limit] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : letI := tiltedPotentialLaw_isProbability L.potential L.raw hb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw L.potential (-1) L.raw) limit B (fun _ => 0))
    (hStable : IsAlphaStable α limit) (hcdf : 0 < cdf limit 0 ∧ cdf limit 0 < 1)
    (htail : Tendsto (fun R => stableScaleTime α (tiltedPotentialLaw L.potential (-1) L.raw) R *
      (∫⁻ ξ, ∑' i, realizedPotentialWeight L.potential (-1) ξ i *
        (if R < relativeSpinalWeight L.potential (ξ,i) then 1 else 0) ∂L.raw).toReal) atTop (𝓝 0))

    (horder : ∀ N, LinearOrder (RootIndexed.TreeNode (Fin N) ℕ)) :
    ∃ K : ℝ, 0 < K ∧ (∃ b : ℝ, 0 < b ∧
      Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw L.potential (-1) L.raw) (B n)/(n : ℝ)) atTop (𝓝 b) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α limit unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α limit (P : Measure _) C ∧ K = -b*C*2^α) ∧ ∃ speed : ℕ → ℝ,
      (∀ N, 0 < N → letI := horder N
        ∀ initial : Fin N → ℝ, (∀ᵐ field ∂finiteRootStepFieldLaw L.sortedPotentialImage N,
          HasAsymptoticSpeed (𝕜 := ℝ)
            (selectedPopulationEndpointTrajectoryWithParameter N (initial,field)) (speed N)) ∧
        Tendsto (fun n : ℕ => eLpNorm (fun field => (n : ℝ)⁻¹*
          selectedPopulationEndpointTrajectoryWithParameter N (initial,field) n-speed N) 1
          (finiteRootStepFieldLaw L.sortedPotentialImage N)) atTop (𝓝 0)) ∧
      Tendsto (fun N : ℕ => stableScaleTime α (tiltedPotentialLaw L.potential (-1) L.raw)
        (Real.log (N : ℝ))*speed N) atTop (𝓝 K) ∧
      Tendsto (fun N : ℕ => stableScaleTime α (tiltedPotentialLaw L.potential (-1) L.raw)
        (Real.log (N : ℝ))*(-speed N)) atTop (𝓝 (-K)) := by
  classical
  have htwo : MemLp (L.displacement 0) 2 L.raw :=
    (memLp_two_iff_integrable_sq (L.displacement_measurable 0).aestronglyMeasurable).mpr hs
  have hfirst : HasLeftmostFirstMoment L := by
    change Integrable (fun ξ => max (L.displacement 0 ξ) 0) L.raw
    exact (htwo.integrable (by norm_num)).pos_part
  let _ := tiltedPotentialLaw_isProbability L.potential L.raw hb
  let μ := L.sortedPotentialImage
  have hμb := L.sortedPotentialImage_hasBoundaryNormalization hb
  have hμne : μ nonemptySupport=1 := by
    rw [StepLaw.sortedPotentialImage_nonemptySupport,L.sorted_nonemptySupport,hne]
  have hμo : μ (orderedBySteps realPotential)=1 := by
    rw [StepLaw.sortedPotentialImage_orderedBy]
    exact measure_univ
  have hμsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ := by
    rw [L.lintegral_childCount_sortedPotentialImage]
    exact hsuper
  have hμs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ := by
    let f := fun ξ : Step ℕ ℝ => (value' ξ 0)^2
    have hf : Measurable f := (value'_measurable 0).pow_const 2
    have hmap := (Step.map_measurable L.potential.measurable_toFun).comp
      L.ordering.measurable_ordered
    change Integrable f ((L.raw.map L.ordering).map (fun ξ => ξ.map L.potential))
    rw [Measure.map_map (Step.map_measurable L.potential.measurable_toFun)
      L.ordering.measurable_ordered]
    apply (integrable_map_measure hf.aestronglyMeasurable hmap.aemeasurable).mpr
    convert hs using 1
    funext ξ
    change (value' ((L.ordering ξ).map L.potential) 0)^2 = (L.displacement 0 ξ)^2
    rfl
  have hν : tiltedPotentialLaw realPotential (-1) μ =
      tiltedPotentialLaw L.potential (-1) L.raw := L.tiltedPotentialLaw_sortedPotentialImage (-1)
  have hDOAμ : letI := tiltedPotentialLaw_isProbability realPotential μ hμb
      IsInDomainOfAttractionAlong (tiltedPotentialLaw realPotential (-1) μ) limit B (fun _ => 0) := by
    simpa only [hν] using hDOA
  have htailμ : Tendsto (fun R => stableScaleTime α (tiltedPotentialLaw realPotential (-1) μ) R *
      (∫⁻ ξ, ∑' i, realizedPotentialWeight realPotential (-1) ξ i *
        (if R < relativeSpinalWeight realPotential (ξ,i) then 1 else 0) ∂μ).toReal)
      atTop (𝓝 0) := by
    simpa only [μ,hν,Lemmas.Selection.relativeSpinalWeight_tail_integral_sortedPotentialImage L] using htail
  obtain ⟨K,hK,hcert,speed,hspeed,hlo⟩ := SelectedSpeed.exists_speeds_with_lower_rawClock_rate
    L hb hne hfirst hDOA hStable hcdf htail horder
  obtain ⟨J,hJ,hcert',speed',hspeed',hhi⟩ := SelectedLowerSpeed.exists_speeds_with_upper_rawClock_rate
    μ hμb hμne hμo hμsuper hμs hDOAμ hStable hcdf htailμ horder
  have hJK : K=J := coefficient_unique hcert (by simpa only [hν] using hcert')
  subst J
  have hspeedEq (N : ℕ) (hN : 0 < N) : speed N=speed' N := by
    let _ := horder N
    let _ : IsProbabilityMeasure (finiteRootStepFieldLaw μ N) := inferInstance
    obtain ⟨field,ha,hb⟩ := (((hspeed N hN (fun _ => 0)).1).and
      (hspeed' N hN (fun _ => 0))).exists
    exact tendsto_nhds_unique ha hb
  have hlim : Tendsto (fun N : ℕ => stableScaleTime α (tiltedPotentialLaw L.potential (-1) L.raw)
      (Real.log (N : ℝ))*speed N) atTop (𝓝 K) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have hm : a < (a+K)/2 := by linarith
      have hmK : (a+K)/2<K := by linarith
      filter_upwards [hlo ((a+K)/2) hmK] with N hn
      exact hm.trans_le hn
    · intro a ha
      filter_upwards [hhi a ha,eventually_gt_atTop (0 : ℕ)] with N hn hN
      rw [← hspeedEq N hN] at hn
      simpa only [hν] using hn
  refine ⟨K,hK,hcert,speed,hspeed,hlim,?_⟩
  simpa only [mul_neg] using hlim.neg

#print axioms exists_speeds_with_rawClock_limit
end LiteratureProofTest.Mallein2018Stable.SelectedLimit
