module
public import LiteratureProofTest.Mallein2018Stable.Speed.Challenge
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Stable.Speed
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.UnitClock
import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.InitialPopulation.Speed.Variational
import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.PathLaw.Transfer
import BranchProc.Probability.Process.Stable.SmallDeviation.EscapeRate.LongTime

/-!
# Core specialization of the original-clock first-moment stable-speed target

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.Speed.rawClockSpeed`: verifies the
  independently stated target against the general countable-slot Core theorem.

Mallein, arXiv:1503.03762v2 Theorem 1.1 and §4, with the explicitly documented
one-sided first-moment strengthening and original-increment clock. This
specialization is separate from the retained independent source proof route.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.Speed

open BranchProc BranchProc.ProbabilityTheory
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Topology _root_.NNReal

theorem rawClockSpeed : RawClockSpeed := by
  intro ι E hι hE L hμ hb hne hsuper hfirst limit hlimit α B hDOA hStable hcdf htail horder
  letI := tiltedPotentialLaw_isProbability L.potential L.raw hb
  obtain ⟨K,hK,⟨b,hbpos,hclock,P,hP,C,hEsc,hKform⟩,speed,hspeed⟩ :=
    BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_speeds_with_rawClock_limit
      L hb hne hsuper hfirst hDOA hStable hcdf htail horder
  obtain ⟨b₀,hb₀,hclock₀,A,hA,hunit,hDOA₀,hstrict₀,hcdf₀⟩ :=
    hDOA.exists_unitClock_attraction hStable
  have hbeq : b₀ = b := tendsto_nhds_unique hclock₀ hclock
  subst b₀
  let η : ProbabilityMeasure ℝ := ⟨limit.map (fun x => b^(1/α)*x),inferInstance⟩
  let P₀ := P.map (Skorokhod.scalePath (b^(1/α)))
  have hq : 0 < b^(1/α) := Real.rpow_pos_of_pos hbpos _
  have hqpow : (b^(1/α))^α = b := by
    rw [← Real.rpow_mul hbpos.le,one_div_mul_cancel hStable.alpha_pos.ne',Real.rpow_one]
  have hEsc₀ : HasStableProcessEscapeRate α (η : Measure ℝ) (P₀ : Measure _) (b*C) := by
    simpa only [P₀,η,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.coe_mk,hqpow] using
      hEsc.spatialScale hq
  have hcdfη : 0 < cdf (η : Measure ℝ) 0 ∧ cdf (η : Measure ℝ) 0 < 1 := by
    simpa only [η,ProbabilityMeasure.coe_mk,hcdf₀] using hcdf
  have hcent := hEsc₀.centeredCorridor hcdfη
  let hY := iidUnitPathBlockProcess_isStableLevyProcess hEsc₀.1
  have heq := iidUnitPathBlockProcess_isStableLevyProcess_unitIntervalPathLaw_eq hEsc₀.1
  have hcentY : HasStableCenteredCorridorEscapeRate α (η : Measure ℝ)
      (hY.unitIntervalPathLaw : Measure _) (b*C) := by
    simpa only [hY,heq,ProbabilityMeasure.coe_mk] using hcent
  have hlong := (hY.tendsto_log_closedCorridor_div_time hcentY
    (r := (1 : ℝ)/2) (by norm_num)).neg
  have hcoef : -((b*C)/((1 : ℝ)/2)^α) = K := by
    rw [one_div,Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),div_inv_eq_mul,hKform]
    ring
  rw [hcoef] at hlong
  refine ⟨K,hK,⟨A,hA,hunit,η,hstrict₀,hcdfη,hDOA₀,P₀,hEsc₀.1,?_⟩,speed,
    hspeed.1,?_,hspeed.2.1,hspeed.2.2⟩
  · simpa only [neg_mul] using hlong
  · intro N hN
    letI := horder N
    have hv := BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.speed_eq_sSup_normalizedEndpointMean
      hN L hb hne hfirst ((hspeed.1 N hN (fun _ => 0)).2)
    refine ⟨hv,?_⟩
    simp_rw [integral_neg,neg_div]
    rw [← Set.neg_range,Real.sInf_neg]
    exact congrArg Neg.neg hv

end LiteratureProofTest.Mallein2018Stable.Speed
