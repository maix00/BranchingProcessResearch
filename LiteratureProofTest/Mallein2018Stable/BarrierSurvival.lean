/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import LiteratureProofTest.Mallein2018Stable.BarrierUpper
public import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Critical

/-!
# Complete first-crossing upper at the stable critical scale

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.BarrierSurvival.eventually_measure_survival_le_exp_of_critical_scale`:
  with the actual clock K=−d C 2^α and positive w satisfying
  `θ=K w^(−α)−w/(α+1)`, critical balance and original spinal attraction
  give `P(∃|u|=n: V(u_j)≤θ a_n j/n)≤exp(a_n(−w+ε))` eventually,
  for every ε>0. No finite cross moment, variance or finite family is required.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 3.3 and proof, pp.8–9. The original shrinking
corridor/finite prefix mesh route is reassembled, using this reference's
BarrierPrefix and BarrierUpper, its independently reconstructed first-moment
crossing sum, and shared Core floor rounding and logarithmic prefactor tools.
It neither imports nor calls Core's complete Spine.Barrier.StableUpper.
Every prefix is placed on one fixed finite mesh with a common threshold;
the zero-time prefix is bounded directly by probability one. The observation
before the crossing is retained, and the spatial normalization stays a_n.
The n factor is removed by the general truncated-moment lower-balance lemma.

This is the original-increment-clock statement, reflected to exp(−X).
The positive root is specified by its exact equation; printed limiting-law
normalization remains separately audited. The exponential formulation covers
zero survival probabilities without misusing Real.log(0). Lemma 3.4 and the
full article are not asserted by this upper-bound entry.
-/

@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.BarrierSurvival
open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.RandomWalk
open LiteratureProofTest.Mallein2018Stable.BarrierUpper
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

private lemma exists_uniform_prefix_mesh (f : C(unitInterval, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ n : ℕ in atTop, ∀ k : Fin n,
      ∃ j : Fin m, Asymptotics.FloorPartition.cut m n j ≤ k ∧
        f (Set.projIcc 0 1 zero_le_one (((k + 1 : ℕ) : ℝ) / n)) ≤
          f (Set.projIcc 0 1 zero_le_one ((j : ℝ) / m)) + ε := by
  obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  have hlim : Tendsto (fun m : ℕ => (2 : ℝ) / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨m, hm, hmesh⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hlim.eventually (gt_mem_nhds hδ))).exists
  refine ⟨m, hm, ?_⟩
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop (0 : ℕ)] with n hnm hn
  intro k
  obtain ⟨j, hj, hlo, hhi⟩ := Asymptotics.FloorPartition.exists_prefix_cut hm hn k.isLt
  refine ⟨j, hj, ?_⟩
  have hinv : 1 / (n : ℝ) ≤ 1 / (m : ℝ) := by
    apply one_div_le_one_div_of_le (by exact_mod_cast hm)
    exact_mod_cast hnm
  have hdist : dist
      (Set.projIcc 0 1 zero_le_one (((k + 1 : ℕ) : ℝ) / n))
      (Set.projIcc 0 1 zero_le_one ((j : ℝ) / m)) < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    apply lt_of_le_of_lt (Set.abs_projIcc_sub_projIcc zero_le_one) ?_
    rw [abs_of_nonneg hlo]
    have he : (2 : ℝ) / m = 1 / (m : ℝ) + 1 / (m : ℝ) := by ring
    rw [he] at hmesh
    linarith
  have hh := (abs_lt.mp (by simpa only [Real.dist_eq] using hf hdist)).2
  linarith

private lemma eventually_uniform_grid_prefix_upper
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α μ P C) (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α ν (B n) / (n : ℝ)) atTop (𝓝 d))
    (lower upper : C(unitInterval, ℝ)) {width : ℝ} (hw : 0 < width)
    (hwidth : ∀ t : unitInterval, upper t - lower t =
      width * (1 - (t : ℝ)) ^ (1 / (α + 1)))
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hbalance : Tendsto (fun n => scale n * stableScaleTime α ν (scale n) / n)
      atTop (𝓝 1)) {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ j : Fin m,
      iidSequenceLaw ν {increment : ℕ → ℝ |
        ∀ i : Fin (Asymptotics.FloorPartition.cut m n j + 1),
          lower (Set.projIcc 0 1 zero_le_one ((i : ℝ) / n)) ≤
            (scale n)⁻¹ * AdditivePath.displacement i increment ∧
          (scale n)⁻¹ * AdditivePath.displacement i increment ≤
            upper (Set.projIcc 0 1 zero_le_one ((i : ℝ) / n))} ≤
        ENNReal.ofReal (Real.exp (scale n *
          (d * C * 2 ^ α * width ^ (-α) * (α + 1) *
            (1 - (1 - (j : ℝ) / m) ^ (1 / (α + 1))) + η))) := by
  have hall : ∀ j : Fin m, ∀ᶠ n : ℕ in atTop,
      iidSequenceLaw ν {increment : ℕ → ℝ |
        ∀ i : Fin (Asymptotics.FloorPartition.cut m n j + 1),
          lower (Set.projIcc 0 1 zero_le_one ((i : ℝ) / n)) ≤
            (scale n)⁻¹ * AdditivePath.displacement i increment ∧
          (scale n)⁻¹ * AdditivePath.displacement i increment ≤
            upper (Set.projIcc 0 1 zero_le_one ((i : ℝ) / n))} ≤
        ENNReal.ofReal (Real.exp (scale n *
          (d * C * 2 ^ α * width ^ (-α) * (α + 1) *
            (1 - (1 - (j : ℝ) / m) ^ (1 / (α + 1))) + η))) := by
    intro j
    by_cases hj : (j : ℕ) = 0
    · filter_upwards [hscale.eventually_gt_atTop 0] with n hn
      apply (prob_le_one).trans
      have hp : 1 ≤ ENNReal.ofReal (Real.exp (scale n * η)) := by
        have h := ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (mul_nonneg hn.le hη.le))
        simpa only [ENNReal.ofReal_one] using h
      simpa only [hj, Nat.cast_zero, zero_div, sub_zero, Real.one_rpow, sub_self,
        mul_zero, zero_add] using hp
    · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have ht : 0 < (j : ℝ) / m := by
        apply div_pos _ hmR
        exact_mod_cast Nat.pos_of_ne_zero hj
      have ht1 : (j : ℝ) / m < 1 := (div_lt_one hmR).2 (by exact_mod_cast j.isLt)
      have hratio : Tendsto (fun n => (Asymptotics.FloorPartition.cut m n j : ℝ) / n)
          atTop (𝓝 ((j : ℝ) / m)) :=
        Asymptotics.tendsto_floorTime_div_nat ht.le
      have h := shrinking_prefix_upper_of_critical_scale ν hDOA hEscape hd hclock lower upper
        (fun n => Asymptotics.FloorPartition.cut m n j) ht ht1 hw hratio hwidth
        scale hscale hbalance η hη
      filter_upwards [h] with n hn
      simpa only [zero_add] using hn 0
  simpa only [Finset.mem_univ, forall_const] using Finset.univ.eventually_all.2
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => hall j)


open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw)

private lemma strict_prefix_subset_grid_prefix
    (lower upper : C(unitInterval, ℝ)) {a : ℝ} (ha : 0 < a)
    (n k H : ℕ) (hH : H ≤ k) :
    {increment : ℕ → ℝ | ∀ j : Fin (k + 1),
      a * lower (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n)) <
        history (k + 1) 0 increment j.castSucc ∧
      history (k + 1) 0 increment j.castSucc ≤
        a * upper (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n))} ⊆
    {increment : ℕ → ℝ | ∀ i : Fin (H + 1),
      lower (Set.projIcc 0 1 zero_le_one ((i : ℝ) / n)) ≤
        a⁻¹ * AdditivePath.displacement i increment ∧
      a⁻¹ * AdditivePath.displacement i increment ≤
        upper (Set.projIcc 0 1 zero_le_one ((i : ℝ) / n))} := by
  intro increment hi i
  have h := hi ⟨i, by omega⟩
  simp only [history_eq_fromIncrements, AdditivePath.fromIncrements, zero_add] at h
  change a * lower (Set.projIcc 0 1 zero_le_one ((i : ℝ) / n)) <
      AdditivePath.displacement i increment ∧ AdditivePath.displacement i increment ≤
        a * upper (Set.projIcc 0 1 zero_le_one ((i : ℝ) / n)) at h
  rw [← div_eq_inv_mul]
  constructor
  · apply (le_div_iff₀ ha).2
    simpa only [mul_comm] using h.1.le
  · exact (div_le_iff₀ ha).2 (by simpa only [mul_comm] using h.2)

/-- Original-time, original-law reassembly of Mallein v2 Lemma 3.3, pp.8–9. -/
theorem eventually_measure_survival_le_exp_of_critical_scale
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (ν : Measure (Step ι X)) [IsProbabilityMeasure ν]
    (hboundary : HasBoundaryNormalization φ ν)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : letI := tiltedPotentialLaw_isProbability φ ν hboundary
      IsInDomainOfAttractionAlong (tiltedPotentialLaw φ (-1) ν) μ B (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α μ P C) (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α (tiltedPotentialLaw φ (-1) ν) (B n) /
      (n : ℝ)) atTop (𝓝 d))
    {θ width : ℝ} (hθ : 0 ≤ θ) (hw : 0 < width)
    (hcrit : θ = (-d * C * 2 ^ α) * width ^ (-α) - width / (α + 1))
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hbalance : Tendsto (fun n => scale n *
      stableScaleTime α (tiltedPotentialLaw φ (-1) ν) (scale n) / n) atTop (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      offspringFieldLaw ν (hasPathHistoryIn (ι := ι) φ n 0
        {p | ∀ j : Fin (n + 1), p j ≤ scale n * (θ * ((j : ℝ) / n))}) ≤
        ENNReal.ofReal (Real.exp (scale n * (-width + ε))) := by
  intro ε hε
  let law := tiltedPotentialLaw φ (-1) ν
  let : IsProbabilityMeasure law := tiltedPotentialLaw_isProbability φ ν hboundary
  have hα := hEscape.isStableClockProcessLaw.strictlyStable.isAlphaStable.alpha_pos
  have hr : 0 < 1 / (α + 1) := by positivity
  let lower : C(unitInterval, ℝ) :=
    ⟨fun t => θ * (t : ℝ) - width * (1 - (t : ℝ)) ^ (1 / (α + 1)), by
      fun_prop (disch := exact Or.inr hr.le)⟩
  let upper : C(unitInterval, ℝ) := ⟨fun t => θ * (t : ℝ), by fun_prop⟩
  have hwidth (t : unitInterval) : upper t - lower t =
      width * (1 - (t : ℝ)) ^ (1 / (α + 1)) := by dsimp [lower, upper]; ring
  let η := ε / 4
  have hη : 0 < η := div_pos hε (by norm_num)
  obtain ⟨m, hm, hmesh⟩ := exists_uniform_prefix_mesh lower hη
  have hpref := eventually_uniform_grid_prefix_upper law hDOA hEscape hd hclock
    lower upper hw hwidth scale hscale hbalance hm hη
  have hlog := StableScaleTime.tendsto_log_nat_div (b := 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) hscale
    (hbalance.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  filter_upwards [hmesh, hpref, hscale.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ), hlog.eventually
      (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with n hn hp hs hn0 hlogn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let l := fun j : ℕ => scale n * lower (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n))
  let u := fun j : ℕ => scale n * upper (Set.projIcc 0 1 zero_le_one ((j : ℝ) / n))
  choose slot hslot hnear using hn
  let time := fun k : Fin n => (slot k : ℝ) / m
  have htime (k : Fin n) : time k ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hmR.le, ?_⟩
    exact (div_le_one hmR).2 (by exact_mod_cast (slot k).isLt.le)
  have hpoint (k : Fin n) : ((k + 1 : ℕ) : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    exact (div_le_one hnR).2 (by exact_mod_cast Nat.succ_le_of_lt k.isLt)
  have hstart : l 0 < 0 := by
    dsimp only [l]
    simp only [Nat.cast_zero, zero_div, Set.projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)]
    dsimp [lower]
    simp only [mul_zero, sub_zero, Real.one_rpow, mul_one, zero_sub]
    exact mul_neg_of_pos_of_neg hs (neg_neg_of_pos hw)
  have hend : u n ≤ l n := by
    dsimp [u, l, upper, lower]
    rw [div_self hnR.ne', Set.projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)]
    simp only [sub_self, Real.zero_rpow hr.ne', mul_zero, sub_zero]
    exact le_rfl
  have hcurve (k : Fin n) : l (k + 1) =
      scale n * (θ * ((k + 1 : ℕ) : ℝ) / n -
        width * (1 - ((k + 1 : ℕ) : ℝ) / n) ^ (1 / (α + 1))) := by
    dsimp [l, lower]
    rw [Set.projIcc_of_mem zero_le_one (hpoint k)]
    simp only [mul_div_assoc]
  have hnear' (k : Fin n) :
      θ * ((k + 1 : ℕ) : ℝ) / n -
        width * (1 - ((k + 1 : ℕ) : ℝ) / n) ^ (1 / (α + 1)) ≤
      θ * time k - width * (1 - time k) ^ (1 / (α + 1)) + η := by
    have ht : (slot k : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 := htime k
    simpa only [lower, ContinuousMap.coe_mk, Set.projIcc_of_mem zero_le_one (hpoint k),
      Set.projIcc_of_mem zero_le_one ht, mul_div_assoc, time] using hnear k
  have hprefix (k : Fin n) : tiltedIncrementFieldLaw φ ν {increment |
      ∀ j : Fin (k + 1), l j < history (k + 1) 0 increment j.castSucc ∧
        history (k + 1) 0 increment j.castSucc ≤ u j} ≤
      ENNReal.ofReal (Real.exp (scale n * (η - (-d * C * 2 ^ α) * width ^ (-α) *
        (α + 1) * (1 - (1 - time k) ^ (1 / (α + 1)))))) := by
    have hb := (measure_mono (strict_prefix_subset_grid_prefix lower upper hs n k
      (Asymptotics.FloorPartition.cut m n (slot k)) (hslot k))).trans (hp (slot k))
    change iidSequenceLaw law _ ≤ _
    have he : scale n * (η - (-d * C * 2 ^ α) * width ^ (-α) *
        (α + 1) * (1 - (1 - time k) ^ (1 / (α + 1)))) =
      scale n * (d * C * 2 ^ α * width ^ (-α) * (α + 1) *
        (1 - (1 - time k) ^ (1 / (α + 1))) + η) := by ring
    rw [he]
    exact hb
  have hfinite := measure_survival_le_of_shrinking_prefix_bounds φ ν hboundary n l u hstart hend
    hα hθ hs.le hcrit time htime hcurve hnear' hprefix
  have hevent : hasPathHistoryIn (ι := ι) φ n 0
      {p | ∀ j : Fin (n + 1), p j ≤ scale n * (θ * ((j : ℝ) / n))} ⊆
      hasPathHistoryIn (ι := ι) φ n 0 {p | ∀ j : Fin (n + 1), p j ≤ u j} := by
    rintro field ⟨v, hv, hs', hpath⟩
    refine ⟨v, hv, hs', ?_⟩
    intro j
    have ht : (j : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      exact (div_le_one hnR).2 (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
    simpa only [u, upper, ContinuousMap.coe_mk, Set.projIcc_of_mem zero_le_one ht] using hpath j
  refine (measure_mono hevent).trans (hfinite.trans ?_)
  have hnexp : (n : ℝ≥0∞) = ENNReal.ofReal (Real.exp (Real.log (n : ℝ))) := by
    rw [Real.exp_log hnR]
    simp
  rw [hnexp, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hlog' := (div_lt_iff₀ hs).mp hlogn
  dsimp [η]
  nlinarith [hlog']

#print axioms eventually_measure_survival_le_exp_of_critical_scale
end LiteratureProofTest.Mallein2018Stable.BarrierSurvival
