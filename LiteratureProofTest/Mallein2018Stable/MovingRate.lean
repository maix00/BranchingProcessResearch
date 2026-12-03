/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import LiteratureProofTest.Mallein2018Stable.EndpointWindows
import all LiteratureProofTest.Mallein2018Stable.Lemmas.Clock
public import LiteratureProofTest.Mallein2018Stable.FunctionalBlocks
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.ContinuousBoundary
public import BranchProc.Topology.ContinuousMap.Corridor.Partition
public import BranchProc.MeasureTheory.Integral.Interval.UniformGrid
public import BranchProc.Analysis.Asymptotics.Scale.Block.Partition.Floor
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete.FromIncrementLaw.Path.ContinuousBoundary
import BranchProc.Analysis.Asymptotics.Sequence.Exponential.LogRate
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility

/-!
# Mallein v2 Lemma 2.6: the continuous marked-corridor rate

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.MovingRate.continuousLogRate_of_sourceScale`:
  the actual closed grid, all n marks under the global cutoff n, uniform
  compact initial interval, and the continuous inverse-width energy rate.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 2.6, pp.6–7, (2.5) and after (2.10).
The lower proof independently reassembles EndpointWindows and FunctionalBlocks,
then chooses contained cells and endpoint cores, exact floor cuts and the
reciprocal-width Riemann limit. The upper proof discards marks and enlarges
continuous boundaries before using the shared unmarked small-deviation rate.
Core's complete marked partition/lower/log-rate theorems are not imported or
called. Deterministic geometry, measure identification, scalar functional
limits and the unmarked rate remain shared analytical dependencies.

The divergent scale convention is explicit, as in source Theorem 2.3.
The original non-strict tail (2.5) implies the strict discarded-mark bound.
The raw increment clock and its factor d are retained: no unidentified
limiting-law normalization is substituted. See the source audit for the
printed Y/X norming convention and published numbering. This is not a
completion claim for the branching barriers or speed theorem.
-/

@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.MovingRate
open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open BranchProc.Skorokhod.PathClass.StepCorridor
open BranchProc.Combinatorics.Sequence
open BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Mogulskii.Stable.Discrete
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter _root_.BranchProc.MeasureTheory
open scoped _root_.Topology _root_.ENNReal _root_.BigOperators
set_option backward.isDefEq.respectTransparency false

private theorem source_partition_product
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (allowed : ℕ → Set ℝ) (ha : ∀ k, MeasurableSet (allowed k))
    (drift threshold : ℝ) (length : ℕ → ℕ)
    (lower upper : ℕ → ℝ) (core : ℕ → Set ℝ) (c : ℕ → ℝ≥0∞) (m : ℕ)
    (hcore : ∀ j ≤ m, MeasurableSet (core j))
    (hcell : ∀ j < m, ∀ i < length j,
      Set.Icc (lower j) (upper j) ⊆ allowed (blockStart length j + (i + 1)))
    (hlocal : ∀ j < m, ∀ x ∈ core j,
      c j ≤ iidSequenceLaw ν
        (corridorEndpointEvent (lower j) (upper j) drift threshold (length j)
          x (core (j + 1)))) :
    ∀ initial ∈ core 0, (∏ j ∈ Finset.range m, c j) ≤
      iidSequenceLaw ν (movingCorridorEndpointEvent allowed drift threshold
        0 (blockStart length m) initial (core m)) := by
  let K := Kernel.ofPartialStep ν (movingMarkedStep allowed drift threshold)
    (movingMarkedStep_measurable allowed ha drift threshold)
  let timeCore (j : ℕ) : Set (ℕ × ℝ) := {blockStart length j} ×ˢ core j
  have ht : ∀ j ≤ m, MeasurableSet (timeCore j) :=
    fun j hj => (measurableSet_singleton _).prod (hcore j hj)
  have hl : ∀ j < m, ∀ p ∈ timeCore j,
      c j ≤ (K ^ length j) p (timeCore (j + 1)) := by
    intro j hj p hp
    rcases hp with ⟨hp, hx⟩
    have hp' : p.1 = blockStart length j := hp
    have hbound := (hlocal j hj p.2 hx).trans
      (measure_corridorEndpointEvent_le_movingMarkedStep ν allowed ha
        (lower j) (upper j) drift threshold (blockStart length j) (length j)
        p.2 (core (j + 1)) (hcore (j + 1) (by omega)) (hcell j hj))
    simpa only [K, timeCore, blockStart_succ, ← hp', Prod.mk.eta] using hbound
  intro initial hi
  have hp := FunctionalBlocks.finitePartition_product_of_uniform_transitions K length timeCore c m ht hl
    (0, initial) (by simpa only [timeCore, blockStart_zero, Set.mem_prod,
      Set.mem_singleton_iff, true_and] using hi)
  have heq := pow_movingMarkedStep_apply ν allowed ha drift threshold
    0 (blockStart length m) initial (core m) (hcore m le_rfl)
  have heq' : (K ^ (∑ j ∈ Finset.range m, length j)) (0, initial) (timeCore m) =
      iidSequenceLaw ν (movingCorridorEndpointEvent allowed drift threshold
        0 (blockStart length m) initial (core m)) := by
    simpa only [K, timeCore, blockStart, zero_add] using heq
  exact hp.trans_eq heq'


private theorem source_partition_lower
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ))
        atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ (m : ℕ) (lower upper center radius rate : ℕ → ℝ),
          (∀ j < m, 0 ≤ radius j ∧ 0 < radius (j + 1) ∧
            lower j < center j - radius j ∧ center j + radius j < upper j ∧
            lower j < center (j + 1) ∧ center (j + 1) < upper j) →
          (∀ j < m, rate j < d * (C / (((upper j - lower j) / 2) ^ α))) →
          ∀ (scale threshold : ℕ → ℝ) (length : ℕ → ℕ → ℕ)
            (allowed : ℕ → ℕ → Set ℝ),
          (∀ n k, MeasurableSet (allowed n k)) →
          Tendsto scale atTop atTop →
          (∀ j < m, ∀ᶠ n in atTop, 0 < length n j) →
          (∀ j < m, Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) /
            (length n j : ℝ)) atTop (𝓝 0)) →
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
            ν.real {z | threshold n < z.2}) atTop (𝓝 0) →
          (∀ᶠ n in atTop, ∀ j < m, ∀ i < length n j,
            Set.Icc (lower j * scale n) (upper j * scale n) ⊆
              allowed n (blockStart (length n) j + (i + 1))) →
          ∀ᶠ n in atTop,
            ∀ x ∈ Set.Icc ((center 0 - radius 0) * scale n) ((center 0 + radius 0) * scale n),
            ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range m,
              rate j * (length n j : ℝ) / stableScaleTime α (ν.map Prod.fst) (scale n))) ≤
              iidSequenceLaw ν (movingCorridorEndpointEvent (allowed n) 0 (threshold n)
                0 (blockStart (length n) m) x
                (Set.Icc ((center m - radius m) * scale n)
                  ((center m + radius m) * scale n))) := by
  obtain ⟨d, hd, hclock, P, hP, C, hEscape, hwindow⟩ :=
    EndpointWindows.exists_endpointLowerRate_of_stableDomain ν hDOA hStable hcdf
  refine ⟨d, hd, hclock, P, hP, C, hEscape, ?_⟩
  intro m lower upper center radius rate hcores hrates scale threshold length allowed
    ha hscale hpositive hsmall htail hcell
  have hlocal : ∀ᶠ n in atTop, ∀ j ∈ Finset.range m,
      ∀ x ∈ Set.Icc ((center j - radius j) * scale n) ((center j + radius j) * scale n),
      ENNReal.ofReal (Real.exp (rate j * (length n j : ℝ) /
        stableScaleTime α (ν.map Prod.fst) (scale n))) ≤
        iidSequenceLaw ν (corridorEndpointEvent (lower j * scale n) (upper j * scale n)
          0 (threshold n) (length n j) x
          (Set.Icc ((center (j + 1) - radius (j + 1)) * scale n)
            ((center (j + 1) + radius (j + 1)) * scale n))) := by
    apply (Finset.range m).eventually_all.2
    intro j hj
    have hj' := Finset.mem_range.1 hj
    obtain ⟨hr, hrnext, hl, hu, htl, htu⟩ := hcores j hj'
    exact hwindow (lower j) (upper j) (center j - radius j) (center j + radius j)
      (center (j + 1)) (radius (j + 1)) (rate j) hl (by linarith) hu htl htu hrnext
      (hrates j hj') scale threshold (fun n => length n j) hscale
      (hpositive j hj') (hsmall j hj') htail
  filter_upwards [hlocal, hcell] with n hn hc
  intro x hx
  have hprod := source_partition_product ν (allowed n) (ha n)
    0 (threshold n) (length n) (fun j => lower j * scale n) (fun j => upper j * scale n)
    (fun j => Set.Icc ((center j - radius j) * scale n) ((center j + radius j) * scale n))
    (fun j => ENNReal.ofReal (Real.exp (rate j * (length n j : ℝ) /
      stableScaleTime α (ν.map Prod.fst) (scale n)))) m
    (fun _ _ => measurableSet_Icc) hc (fun j hj => hn j (Finset.mem_range.2 hj)) x hx
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum] at hprod
  exact hprod


private theorem source_continuous_lower
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ))
        atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ (lower upper : C(unitInterval, ℝ)) (left right D : ℝ),
          (∀ t, lower t < upper t) → lower ⊥ < left → left ≤ right → right < upper ⊥ →
          D < d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper →
          ∀ (scale threshold : ℕ → ℝ), Tendsto scale atTop atTop →
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) / (n : ℝ))
            atTop (𝓝 0) →
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
            ν.real {z | threshold n < z.2}) atTop (𝓝 0) →
          ∀ᶠ n : ℕ in atTop, ∀ x ∈ Set.Icc left right,
            ENNReal.ofReal (Real.exp (D * (n : ℝ) /
              stableScaleTime α (ν.map Prod.fst) (scale n))) ≤
              iidSequenceLaw ν (continuousCorridorEvent lower upper scale threshold n x) := by
  classical
  obtain ⟨d, hd, hclock, P, hP, C, hEscape, hpartition⟩ :=
    source_partition_lower ν hDOA hStable hcdf
  refine ⟨d, hd, hclock, P, hP, C, hEscape, ?_⟩
  intro lower upper left right D hw hl hlr hu hD scale threshold hscale hsmall htail
  let κ := fun n => stableScaleTime α (ν.map Prod.fst) (scale n)
  let K := d * C * 2 ^ α
  obtain ⟨ε₀, hε₀, hwidth₀, hcores⟩ :=
    ContinuousMap.exists_uniformCorridor_partition_margin lower upper hw hl hlr hu
      (terminal := (lower ⊤+upper ⊤)/2) (by linarith [hw ⊤]) (by linarith [hw ⊤])
  have hecont : ContinuousAt (fun ε : ℝ => K * continuousBoundaryRealEnergy α lower
      (upper + ContinuousMap.const unitInterval (-2 * ε))) 0 := by
    have h := (continuousAt_continuousBoundaryRealEnergy_shift α lower upper hw).comp_of_eq
      (show ContinuousAt (fun ε : ℝ => -2 * ε) 0 by fun_prop) (by ring : -2 * (0 : ℝ) = 0)
    exact h.const_mul K
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0,
      ε < ε₀ ∧ D < K * continuousBoundaryRealEnergy α lower
        (upper + ContinuousMap.const unitInterval (-2 * ε)) := by
    filter_upwards [gt_mem_nhds hε₀,
      hecont.tendsto.eventually (Ioi_mem_nhds (by simpa [K] using hD))] with ε hε hrate
    exact ⟨hε, hrate⟩
  obtain ⟨ε, hε, hεsmall, hDε⟩ := hnear.exists_gt
  have hwidth (t : unitInterval) : 0 < upper t - lower t - 2 * ε := by
    have h := hwidth₀ t
    linarith
  let q : C(unitInterval, ℝ) :=
    ⟨fun t => (upper t - lower t - 2 * ε) ^ (-α),
      ((upper.continuous.sub lower.continuous).sub continuous_const).rpow_const
        (fun t => Or.inl (hwidth t).ne')⟩
  have hIq : (∫ t : unitInterval, q t ∂volume) = continuousBoundaryRealEnergy α lower
      (upper + ContinuousMap.const unitInterval (-2 * ε)) := by
    unfold continuousBoundaryRealEnergy continuousBoundaryDensity
    congr 1
    funext t
    change (_ - _ - 2 * ε) ^ (-α) = (_ + -2 * ε - _) ^ (-α)
    congr 1
    ring
  have hAvg := (BranchProc.MeasureTheory.tendsto_uniformGrid_average q).const_mul K
  have hAvgNear : ∀ᶠ m : ℕ in atTop, D < K *
      ((∑ j ∈ Finset.range m, q (Set.projIcc 0 1 zero_le_one ((j : ℝ) / m))) / m) := by
    exact hAvg.eventually (Ioi_mem_nhds (by simpa only [hIq] using hDε))
  obtain ⟨m, hmGeom, hmRate⟩ := ((hcores ε hε hεsmall).and hAvgNear).exists
  obtain ⟨hm, hmCore, hmCores, hmContain⟩ := hmGeom
  let grid := fun j : ℕ => Set.projIcc 0 1 zero_le_one ((j : ℝ) / m)
  let center := fun j : ℕ => if j = 0 then (left + right) / 2
    else if j = m then (lower ⊤+upper ⊤)/2 else (lower (grid j) + upper (grid j)) / 2
  let radius := fun j : ℕ => if j = 0 then (right - left) / 2 else ε
  let l := fun j => lower (grid j) + ε
  let u := fun j => upper (grid j) - ε
  have hfirst : center 0 - radius 0 = left ∧ center 0 + radius 0 = right := hmCore
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hcrit (j : ℕ) : d * (C / (((u j - l j) / 2) ^ α)) = K * q (grid j) := by
    have heq : u j - l j = upper (grid j) - lower (grid j) - 2 * ε := by dsimp [u, l]; ring
    rw [heq, Real.div_rpow (hwidth _).le (by norm_num : (0 : ℝ) ≤ 2) α]
    change d * (C / (_ / _)) = K * (_ ^ (-α))
    rw [Real.rpow_neg (hwidth _).le α]
    dsimp [K]
    field_simp [(Real.rpow_pos_of_pos (hwidth (grid j)) α).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α).ne']
  let A := (∑ j ∈ Finset.range m, K * q (grid j)) / m
  have hDA : D < A := by
    simpa only [A, grid, ← Finset.mul_sum, mul_div_assoc] using hmRate
  let η := (A - D) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  let rate := fun j => K * q (grid j) - η
  have hrates : ∀ j < m, rate j < d * (C / (((u j - l j) / 2) ^ α)) := by
    intro j hj
    rw [hcrit]
    dsimp [rate]
    linarith
  have hRateSum : (∑ j ∈ Finset.range m, rate j) / m = A - η := by
    dsimp [rate, A]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hCoef : Tendsto (fun n => ∑ j ∈ Finset.range m,
      rate j * (Asymptotics.FloorPartition.length m n j : ℝ) / n)
      atTop (𝓝 (A - η)) := by
    have h := tendsto_finsetSum (Finset.range m) (fun j _ =>
      (Asymptotics.FloorPartition.tendsto_length_div_nat hm j).const_mul (rate j))
    simpa only [mul_div_assoc, mul_one_div, ← Finset.sum_div, hRateSum] using h
  have hCoefNear : ∀ᶠ n : ℕ in atTop, D < ∑ j ∈ Finset.range m,
      rate j * (Asymptotics.FloorPartition.length m n j : ℝ) / n :=
    hCoef.eventually (Ioi_mem_nhds (by dsimp [η]; linarith))
  let length := fun n => Asymptotics.FloorPartition.length m n
  let allowed := fun (n k : ℕ) => Set.Icc
    (lower (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)) * scale n)
    (upper (Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)) * scale n)
  have hpositive : ∀ j < m, ∀ᶠ n : ℕ in atTop, 0 < length n j := by
    intro j hj
    filter_upwards [(Asymptotics.FloorPartition.tendsto_length_div_nat hm j).eventually
      (Ioi_mem_nhds (one_div_pos.mpr hmR))] with n hn
    by_contra h
    have hz : length n j = 0 := Nat.eq_zero_of_not_pos h
    change 0 < (length n j : ℝ) / (n : ℝ) at hn
    rw [hz] at hn
    norm_num at hn
  have hsmallCell : ∀ j < m, Tendsto (fun n => κ n / (length n j : ℝ)) atTop (𝓝 0) := by
    intro j hj
    have h : Tendsto (fun n => (κ n / (n : ℝ)) / ((length n j : ℝ) / n))
        atTop (𝓝 0) := by
      convert hsmall.div (Asymptotics.FloorPartition.tendsto_length_div_nat hm j)
        (one_div_ne_zero hmR.ne') using 1; simp only [zero_div]
    apply (show Tendsto (fun n => (κ n / (n : ℝ)) /
      ((length n j : ℝ) / n)) atTop (𝓝 0) from h).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ), hpositive j hj] with n hn hlen
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hlenR : (length n j : ℝ) ≠ 0 := by exact_mod_cast hlen.ne'
    field_simp
  have hcell : ∀ᶠ n : ℕ in atTop, ∀ j < m, ∀ i < length n j,
      Set.Icc (l j * scale n) (u j * scale n) ⊆
        allowed n (blockStart (length n) j + (i + 1)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hscale.eventually_gt_atTop 0] with n hn hs
    intro j hj i hi z hz
    have hd := Asymptotics.FloorPartition.dist_grid_le_of_mem_cell hm hn j i hi
    have hd' : dist (Set.projIcc 0 1 zero_le_one
        (((blockStart (length n) j + (i + 1) : ℕ) : ℝ) / n)) (grid j) ≤ 2 / (m : ℝ) :=
      hd.trans (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hmR.le)
    have hcontain := hmContain j hj _ hd'
      ⟨(le_div_iff₀ hs).2 hz.1, (div_le_iff₀ hs).2 hz.2⟩
    exact ⟨(le_div_iff₀ hs).1 hcontain.1, (div_le_iff₀ hs).1 hcontain.2⟩
  have hraw := hpartition m l u center radius rate hmCores hrates scale threshold
    length allowed (fun _ _ => measurableSet_Icc) hscale hpositive hsmallCell htail hcell
  have hκ : Tendsto κ atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos hStable.alpha_le_two
      (hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
        (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable))).comp hscale
  filter_upwards [hraw, hCoefNear, hscale.eventually_gt_atTop 0,
    hκ.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hn hc hs hk hnpos
  intro x hx
  have hstart : x * scale n ∈ Set.Icc ((center 0 - radius 0) * scale n)
      ((center 0 + radius 0) * scale n) := by
    rw [hfirst.1, hfirst.2]
    exact ⟨mul_le_mul_of_nonneg_right hx.1 hs.le, mul_le_mul_of_nonneg_right hx.2 hs.le⟩
  have hbound := hn (x * scale n) hstart
  have htotal : blockStart (length n) m = n := by
    rw [Asymptotics.FloorPartition.blockStart_eq_cut, Asymptotics.FloorPartition.cut_last hm]
  rw [htotal] at hbound
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hexp : D * (n : ℝ) / κ n ≤ ∑ j ∈ Finset.range m,
      rate j * (length n j : ℝ) / κ n := by
    have h := mul_le_mul_of_nonneg_right hc.le (div_nonneg (Nat.cast_nonneg n) hk.le)
    have heq : (∑ j ∈ Finset.range m, rate j * (length n j : ℝ) / n) *
        ((n : ℝ) / κ n) = ∑ j ∈ Finset.range m, rate j * (length n j : ℝ) / κ n := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      field_simp
    change D * ((n : ℝ) / κ n) ≤
      (∑ j ∈ Finset.range m, rate j * (length n j : ℝ) / n) * ((n : ℝ) / κ n) at h
    rw [heq] at h
    simpa only [mul_div_assoc] using h
  exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp)).trans
    (hbound.trans (measure_mono
      (movingCorridorEndpointEvent_subset_continuousCorridorEvent lower upper scale threshold n
        x _ hs ⟨(hl.trans_le hx.1).le, (hx.2.trans_lt hu).le⟩)))


private lemma eventually_continuousCorridor_probability_le_exp
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α d C : ℝ} {B scale : ℕ → ℝ}
    {R : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure R]
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    (hd : 0 < d)
    (hclock : Tendsto (fun n : ℕ => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ))
      atTop (𝓝 d)) (hEscape : HasStableProcessEscapeRate α μ R C)
    (lower upper : C(unitInterval, ℝ)) (hw : ∀ t, lower t < upper t)
    (initial D : ℝ) (hl : lower ⊥ < initial) (hu : initial < upper ⊥)
    (hD : d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper < D)
    (hsmall : Asymptotics.IsSmallDeviationScale scale B) (threshold : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      iidSequenceLaw ν (continuousCorridorEvent lower upper scale threshold n initial) ≤
        ENNReal.ofReal (Real.exp (D * (n : ℝ) /
          stableScaleTime α (ν.map Prod.fst) (scale n))) := by
  let K := d * C * 2 ^ α
  have hc : ContinuousAt (fun ε : ℝ => K * continuousBoundaryRealEnergy α lower
      (upper + ContinuousMap.const unitInterval (2 * ε))) 0 := by
    have h := (continuousAt_continuousBoundaryRealEnergy_shift α lower upper hw).comp_of_eq
      (show ContinuousAt (fun ε : ℝ => 2 * ε) 0 by fun_prop) (by ring : 2 * (0 : ℝ) = 0)
    exact h.const_mul K
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0, K * continuousBoundaryRealEnergy α lower
      (upper + ContinuousMap.const unitInterval (2 * ε)) < D :=
    hc.tendsto.eventually (gt_mem_nhds (by simpa [K] using hD))
  obtain ⟨ε, hε, hεD⟩ := hnear.exists_gt
  let l := lower - ContinuousMap.const unitInterval (initial + ε)
  let u := upper - ContinuousMap.const unitInterval (initial - ε)
  have hwidth : ∀ t, l t < u t := by intro t; dsimp [l, u]; linarith [hw t]
  have hl0 : l ⊥ < 0 := by dsimp [l]; linarith
  have hu0 : 0 < u ⊥ := by dsimp [u]; linarith
  have hE : continuousBoundaryRealEnergy α l u = continuousBoundaryRealEnergy α lower
      (upper + ContinuousMap.const unitInterval (2 * ε)) := by
    unfold continuousBoundaryRealEnergy continuousBoundaryDensity
    congr 1
    funext t
    dsimp [l, u]
    congr 1
    ring
  have hRate := continuousBoundary_logRate_of_stableDomain hsmall hStable hDOA hcdf
    hd hclock hEscape l u hwidth hl0 hu0
  have hupper := hRate.2.eventually (gt_mem_nhds (by simpa only [hE, K] using hεD))
  have hcomparison := eventually_measure_continuousCorridorEvent_le_enlargedPath
    ν lower upper initial hε scale threshold
  have hκ : Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n)) atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos hStable.alpha_le_two
      (hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
        (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable))).comp hsmall.tendsto_atTop
  filter_upwards [hupper, hcomparison, hRate.1, hκ.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ)] with n hn hcomp hp hk hnpos
  let p := iidSequenceLaw (ν.map Prod.fst) {increment : ℕ → ℝ |
    terminalLeftNormalizedStepCadlagPathIcc scale n increment ∈ relativeContinuousBoundaryCorridorSet l u}
  have hr : 0 < stableScaleTime α (ν.map Prod.fst) (scale n) / (n : ℝ) :=
    div_pos hk (by exact_mod_cast hnpos)
  have hlog : Real.log p.toReal ≤ D * (n : ℝ) /
      stableScaleTime α (ν.map Prod.fst) (scale n) := by
    have hmul : Real.log p.toReal *
        (stableScaleTime α (ν.map Prod.fst) (scale n) / (n : ℝ)) ≤ D := by
      change stableScaleTime α (ν.map Prod.fst) (scale n) / (n : ℝ) * Real.log p.toReal < D at hn
      nlinarith
    have h := (le_div_iff₀ hr).2 hmul
    simpa only [div_div_eq_mul_div] using h
  have hreal := (Real.log_le_iff_le_exp hp).1 hlog
  have hpn : p ≠ ⊤ := measure_ne_top _ _
  exact hcomp.trans (by
    change p ≤ ENNReal.ofReal (Real.exp (D * (n : ℝ) /
      stableScaleTime α (ν.map Prod.fst) (scale n)))
    rw [← ENNReal.ofReal_toReal hpn]
    exact ENNReal.ofReal_le_ofReal hreal)

/-- The complete continuous marked full-grid rate, uniform over the initial
interval, with its original stable-law constant and identified raw clock. -/
private theorem source_continuous_rate
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ)) atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ (lower upper : C(unitInterval, ℝ)) (left right : ℝ),
          (∀ t, lower t < upper t) → lower ⊥ < left → left ≤ right → right < upper ⊥ →
          ∀ (scale threshold : ℕ → ℝ), Asymptotics.IsSmallDeviationScale scale B →
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
            ν.real {z | threshold n < z.2}) atTop (𝓝 0) →
          let probability := fun n => ⨅ x : Set.Icc left right,
            iidSequenceLaw ν (continuousCorridorEvent lower upper scale threshold n x)
          (∀ᶠ n : ℕ in atTop, 0 < (probability n).toReal) ∧
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) / (n : ℝ) *
            Real.log (probability n).toReal) atTop
            (𝓝 (d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper)) := by
  obtain ⟨d, hd, hclock, P, hP, C, hEscape, hLower⟩ :=
    source_continuous_lower ν hDOA hStable hcdf
  refine ⟨d, hd, hclock, P, hP, C, hEscape, ?_⟩
  intro lower upper left right hw hl hlr hu scale threshold hsmall htail
  dsimp only
  let κ := fun n => stableScaleTime α (ν.map Prod.fst) (scale n)
  let L := d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper
  let probability := fun n => ⨅ x : Set.Icc left right,
    iidSequenceLaw ν (continuousCorridorEvent lower upper scale threshold n x)
  have hκ : Tendsto κ atTop atTop :=
    (stableScaleTime_tendsto_atTop_of_stableSlowVariation hStable.alpha_pos hStable.alpha_le_two
      (hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
        (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable))).comp hsmall.tendsto_atTop
  have hLowerBound : ∀ D < L, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (D / (κ n / (n : ℝ)))) ≤ probability n := by
    intro D hD
    have h := hLower lower upper left right D hw hl hlr hu hD scale threshold hsmall.tendsto_atTop
      (tendsto_stableScaleTime_div_of_smallDeviationScale hsmall hStable hDOA) htail
    filter_upwards [h] with n hn
    apply le_iInf
    intro x
    simpa only [div_div_eq_mul_div] using hn x x.property
  have hUpperBound : ∀ D > L, ∀ᶠ n : ℕ in atTop,
      probability n ≤ ENNReal.ofReal (Real.exp (D / (κ n / (n : ℝ)))) := by
    intro D hD
    have h := eventually_continuousCorridor_probability_le_exp ν hDOA hStable hcdf hd hclock
      hEscape lower upper hw left D hl (hlr.trans_lt hu) hD hsmall threshold
    filter_upwards [h] with n hn
    refine (iInf_le _ (⟨left, le_rfl, hlr⟩ : Set.Icc left right)).trans ?_
    simpa only [div_div_eq_mul_div] using hn
  exact Asymptotics.tendsto_mul_log_of_eventually_exp_bounds
    (by filter_upwards [hκ.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hk hn
        exact div_pos hk (by exact_mod_cast hn)) hLowerBound hUpperBound


/-- The source-scale form retains v2 (2.5) and the same cutoff n in every cell. -/
theorem continuousLogRate_of_sourceScale
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ)) atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ (lower upper : C(unitInterval, ℝ)) (left right : ℝ),
          (∀ t, lower t < upper t) → lower ⊥ < left → left ≤ right → right < upper ⊥ →
          ∀ (scale : ℕ → ℝ), Asymptotics.IsSmallDeviationScale scale B →
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
            ν.real {z | (n : ℝ) ≤ z.2}) atTop (𝓝 0) →
          let probability := fun n => ⨅ x : Set.Icc left right,
            iidSequenceLaw ν (continuousCorridorEvent lower upper scale (fun n => (n : ℝ)) n x)
          (∀ᶠ n : ℕ in atTop, 0 < (probability n).toReal) ∧
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) / (n : ℝ) *
            Real.log (probability n).toReal) atTop
            (𝓝 (d * C * 2 ^ α * continuousBoundaryRealEnergy α lower upper)) := by
  obtain ⟨d, hd, hclock, P, hP, C, hEscape, hRate⟩ :=
    source_continuous_rate ν hDOA hStable hcdf
  refine ⟨d, hd, hclock, P, hP, C, hEscape, ?_⟩
  intro lower upper left right hw hl hlr hu scale hsmall htail
  exact hRate lower upper left right hw hl hlr hu scale (fun n => (n : ℝ)) hsmall
    (clock_and_strictTail_of_sourceScale ν hDOA hStable hsmall htail).2

end LiteratureProofTest.Mallein2018Stable.MovingRate

#print axioms LiteratureProofTest.Mallein2018Stable.MovingRate.continuousLogRate_of_sourceScale
