/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Spine.Additive.MarkedPaths
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Basic
public import BranchProc.Probability.Kernel.Survival.Basic
public import BranchProc.Probability.Kernel.Step.Endpoint
public import BranchProc.Probability.Sequence.IID.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import BranchProc.Probability.Distributions.DomainOfAttraction.Support
public import BranchProc.MeasureTheory.Measure.Windows.Marked
public import BranchProc.Probability.Distributions.Stable.Attraction.Strictness
public import BranchProc.Probability.Distributions.Stable.Support.Sign

/-!
# The actual marked-count first moment and the boundary entrance

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.SpinalFirstMoment.exists_entrance_box_of_stable_attraction`:
  two-sided stable attraction of the original marginal implies a positive
  entrance box for the correlated original joint law.
* `LiteratureProofTest.Mallein2018Stable.SpinalFirstMoment.markedCount_firstMoment_lower`:
  E[C] ≥ exp(b) P(tube, relative family cutoff, S_n≥b), for the existing
  state-tree count C and the original joint marked increment law.
* `LiteratureProofTest.Mallein2018Stable.SpinalFirstMoment.corridor_endpoint_firstMoment_lower`:
  the same bound for the actual drifted marked corridor with an explicit
  terminal interval, including the terminal observation.
* `LiteratureProofTest.Mallein2018Stable.SpinalFirstMoment.floor_entrance_window`:
  the exact floor entrance lies in a fixed scaled compact interval and stays
  inside the prescribed tube under explicit parameter inequalities.
* `LiteratureProofTest.Mallein2018Stable.SpinalFirstMoment.floor_entrance_firstMoment_lower`:
  combines the original count, exp(endpoint), forced floor-prefix mass and
  uniform remaining-horizon endpoint bound, retaining one global cutoff.
* `LiteratureProofTest.Mallein2018Stable.SpinalFirstMoment.floor_entrance_log_cost`:
  log(r^floor(εa_n))/a_n → ε log r for a_n→∞ and r>0.
* `LiteratureProofTest.Mallein2018Stable.SpinalFirstMoment.entrance_endpoint_lower`:
  forcing p increments into [−y,−x] with marks≤A, then using a uniform
  endpoint probability q, gives the actual marked tube/endpoint probability
  lower bound ν([−y,−x]×(−∞,A])^p q. The entrance range is exactly
  [−(y+drift)p,−(x+drift)p] in drifted coordinates.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 3.4, p.10. Positions are reflected from that
article. The first estimate retains the final window; the entrance uses
p=floor(ε a_n) without replacing the actual prefix displacement by ε a_n.
The original marked law, global threshold, and terminal event are unchanged
on the remaining horizon. These are finite-n steps, not the full asymptotic
lower bound or a proof of Theorem 3.1. The count is the existing markedPathCount;
Core's general first-moment law identification and native kernel composition
are reused, not a completed survival estimate.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.SpinalFirstMoment
open BranchProc BranchProc.ProbabilityTheory
open _root_.ProbabilityTheory _root_.MeasureTheory
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Additive
open BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open scoped _root_.ENNReal _root_.Classical
set_option backward.isDefEq.respectTransparency false

/-- Mallein v2 Lemma 3.4, p.10: the positive entrance box follows
from the original marked law and its two-sided stable attraction; no box
probability or independence between the coordinates is an extra premise. -/
theorem exists_entrance_box_of_stable_attraction
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ x y A : ℝ, 0 < x ∧ x < y ∧ 0 < A ∧
      0 < ν {z | z.1 ∈ Set.Icc (-y) (-x) ∧ z.2 ≤ A} := by
  have hstrict := hDOA.isStrictlyAlphaStable_of_zeroCenter hStable
  have hm := hDOA.measure_Iio_pos_of_limit (hstrict.twoSidedMass_of_cdfAtZero hcdf).1
  have hneg : 0 < ν {z | z.1 < 0} := by
    rw [Measure.map_apply measurable_fst measurableSet_Iio] at hm
    exact hm
  exact BranchProc.MeasureTheory.Measure.exists_negativeWindow_with_bounded_mark ν hneg

/-- Mallein v2 Lemma 3.4, p.10: the endpoint restriction is retained when
extracting the exponential weight from the actual first moment. -/
theorem markedCount_firstMoment_lower {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ)
    (lower upper : Fin (n+1) → ℝ) (R b : ℝ) :
    let G : Set ((Fin (n+1) → ℝ) × (Fin n → ℝ)) :=
      {p | (∀ j, lower j ≤ p.1 j ∧ p.1 j ≤ upper j) ∧
        ∀ j, p.2 j ≤ Real.log (1 + Real.exp R)}
    ENNReal.ofReal (Real.exp b) *
      iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
        {s | (AdditivePath.finitePrefix 0 (fun j => (s j).1),
            fun j : Fin n => (s j).2) ∈ G ∧ b ≤ ∑ j : Fin n, (s j).1} ≤
      ∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι := ℕ) realPotential)
        n (G.indicator (fun _ => 1)) t
        ∂State.treeKernel (offspringKernel φ μ) (some 0) := by
  intro G
  have hG : MeasurableSet G := by
    change MeasurableSet
      ({p : (Fin (n+1) → ℝ) × (Fin n → ℝ) | ∀ j, lower j ≤ p.1 j ∧ p.1 j ≤ upper j} ∩
        {p : (Fin (n+1) → ℝ) × (Fin n → ℝ) | ∀ j, p.2 j ≤ Real.log (1 + Real.exp R)})
    apply MeasurableSet.inter
    · simp only [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro j
      have hp : Measurable (fun p : (Fin (n+1) → ℝ) × (Fin n → ℝ) => p.1 j) := by
        fun_prop
      exact (measurableSet_le measurable_const hp).inter
        (measurableSet_le hp measurable_const)
    · simp only [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro j
      exact measurableSet_le
        (show Measurable (fun p : (Fin (n+1) → ℝ) × (Fin n → ℝ) => p.2 j) by fun_prop)
        measurable_const
  rw [lintegral_relativeMarkedPathCount φ μ hb 0 0 n (measurable_const.indicator hG)]
  let A : Set (ℕ → ℝ × ℝ) := {s | (AdditivePath.finitePrefix 0 (fun j => (s j).1),
      fun j : Fin n => (s j).2) ∈ G ∧ b ≤ ∑ j : Fin n, (s j).1}
  have hread : Measurable (fun s : ℕ → ℝ × ℝ =>
      (AdditivePath.finitePrefix 0 (fun j : Fin n => (s j).1),
        fun j : Fin n => (s j).2)) := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro j
      induction j using Fin.induction with
      | zero => simp
      | succ j ih =>
        simp only [AdditivePath.finitePrefix_succ]
        exact ih.add (measurable_fst.comp (measurable_pi_apply j.val))
    · fun_prop
  have hA : MeasurableSet A := by
    change MeasurableSet
      ((fun s : ℕ → ℝ × ℝ => (AdditivePath.finitePrefix 0 (fun j : Fin n => (s j).1),
        fun j : Fin n => (s j).2)) ⁻¹' G ∩ {s | b ≤ ∑ j : Fin n, (s j).1})
    exact (hG.preimage hread).inter (measurableSet_le measurable_const (by fun_prop))
  calc
    _ = ∫⁻ s, A.indicator (fun _ => ENNReal.ofReal (Real.exp b)) s
        ∂iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)) := by
      exact (lintegral_indicator_const hA _).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro s
      dsimp only
      by_cases hs : s ∈ A
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs.1, mul_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hs.2)
      · rw [Set.indicator_of_notMem hs]
        exact bot_le

/-- The lower first-moment estimate in Mallein v2 Lemma 3.4, p.10,
written as an actual marked-walk endpoint probability. The final interval is
retained when passing from the walk event to the existing tree count. -/
theorem corridor_endpoint_firstMoment_lower {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ)
    (lower upper drift R targetLower targetUpper : ℝ)
    (hinit : 0 ∈ Set.Icc lower upper) :
    let G : Set ((Fin (n+1) → ℝ) × (Fin n → ℝ)) :=
      {p | (∀ j, lower + drift*j ≤ p.1 j ∧ p.1 j ≤ upper + drift*j) ∧
        ∀ j, p.2 j ≤ Real.log (1 + Real.exp R)}
    ENNReal.ofReal (Real.exp (drift*n + targetLower)) *
      iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
        (corridorEndpointEvent lower upper drift (Real.log (1+Real.exp R)) n 0
          (Set.Icc targetLower targetUpper)) ≤
      ∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι := ℕ) realPotential)
        n (G.indicator (fun _ => 1)) t
        ∂State.treeKernel (offspringKernel φ μ) (some 0) := by
  intro G
  have hmean := markedCount_firstMoment_lower φ μ hb n
    (fun j => lower + drift*j) (fun j => upper + drift*j) R (drift*n+targetLower)
  apply le_trans (mul_le_mul' le_rfl (measure_mono ?_)) hmean
  intro s hs
  have hshift (k : ℕ) : AdditivePath.displacement k (fun j => (s j).1-drift) =
      AdditivePath.displacement k (fun j => (s j).1) - (k : ℝ)*drift := by
    simp [AdditivePath.displacement, Finset.sum_sub_distrib]
  have hpos (j : Fin (n+1)) :
      AdditivePath.finitePrefix 0 (fun j : Fin n => (s j).1) j =
        AdditivePath.displacement j (fun j => (s j).1) := by
    simpa only [AdditivePath.finitePrefix, zero_add] using
      AdditivePath.partialSum_eq_displacement (fun k : ℕ => (s k).1) j
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j
    dsimp only
    rw [hpos]
    by_cases hj : j.val = 0
    · simpa only [hj, AdditivePath.displacement_zero, Nat.cast_zero, mul_zero, add_zero, Set.mem_Icc]
        using hinit
    · have hp := hs.1.1 ⟨j.val-1, by omega⟩
      have he : j.val-1+1=j.val := by omega
      change lower ≤ 0 + AdditivePath.displacement (j.val-1+1)
        (fun k => (s k).1-drift) ∧
        0 + AdditivePath.displacement (j.val-1+1) (fun k => (s k).1-drift) ≤ upper at hp
      rw [he, zero_add, hshift] at hp
      constructor <;> nlinarith [hp.1, hp.2]
  · intro j
    exact hs.1.2 j j.isLt
  · have hend := hs.2.1
    change targetLower ≤ 0 + AdditivePath.displacement n (fun j => (s j).1-drift) at hend
    rw [zero_add, hshift] at hend
    have hsum : AdditivePath.displacement n (fun j => (s j).1) =
        ∑ j : Fin n, (s j).1 := by
      exact (_root_.Fin.sum_univ_eq_sum_range (fun j : ℕ => (s j).1) n).symm
    rw [hsum] at hend
    nlinarith

private theorem prefix_endpoint_mem (p : ℕ) (x y A threshold drift width : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hdrift : 0 ≤ drift) (hA : A ≤ threshold)
    (hfit : (y + drift) * p ≤ width)
    {s : ℕ → ℝ × ℝ}
    (hs : ∀ j < p, (s j).1 ∈ Set.Icc (-y) (-x) ∧ (s j).2 ≤ A) :
    s ∈ corridorEndpointEvent (-width) 0 drift threshold p 0
      (Set.Icc (-(y+drift)*p) (-(x+drift)*p)) := by
  have hsum (k : ℕ) (hk : k ≤ p) :
      -(y+drift)*k ≤ AdditivePath.displacement k (fun j => (s j).1-drift) ∧
        AdditivePath.displacement k (fun j => (s j).1-drift) ≤ -(x+drift)*k := by
    constructor
    · calc
        _ = ∑ j ∈ Finset.range k, (-(y+drift)) := by simp; ring
        _ ≤ _ := Finset.sum_le_sum (fun j hj => by
          have h := (hs j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)).1.1
          linarith)
    · calc
        _ ≤ ∑ j ∈ Finset.range k, (-(x+drift)) :=
          Finset.sum_le_sum (fun j hj => by
            have h := (hs j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)).1.2
            linarith)
        _ = _ := by simp; ring
  have hyd : 0 ≤ y + drift := add_nonneg (hx.trans hxy) hdrift
  refine ⟨⟨?_, fun j hj => (hs j hj).2.trans hA⟩, ?_⟩
  · intro j
    have h := hsum (j.val+1) (by omega)
    push_cast at h
    have hj : (j.val+1 : ℝ) ≤ p := by exact_mod_cast (show j.val+1 ≤ p by omega)
    have hmul := mul_le_mul_of_nonneg_left hj hyd
    simp only [zero_add, Set.mem_Icc]
    constructor
    · linarith
    · have hh : 0 ≤ (x+drift)*(j.val+1) := mul_nonneg (by positivity) (by positivity)
      exact h.2.trans (by linarith)
  · change 0 + AdditivePath.displacement p (fun j => (s j).1-drift) ∈
      Set.Icc (-(y+drift)*p) (-(x+drift)*p)
    simpa only [zero_add, Set.mem_Icc] using hsum p le_rfl

/-- The deterministic-prefix Markov step of Mallein v2 Lemma 3.4, p.10.
The statement permits p=floor(ε a_n), retains the exact prefix endpoint
interval, and uses the same cutoff on both parts of the path. -/
theorem entrance_endpoint_lower (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (p remaining : ℕ) (x y A threshold drift width : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hdrift : 0 ≤ drift) (hA : A ≤ threshold)
    (hfit : (y+drift)*p ≤ width) (target : Set ℝ) (htarget : MeasurableSet target)
    (q : ℝ≥0∞)
    (hsuffix : ∀ z ∈ Set.Icc (-(y+drift)*p) (-(x+drift)*p), q ≤
      iidSequenceLaw ν (corridorEndpointEvent (-width) 0 drift threshold remaining z target)) :
    ν {z | z.1 ∈ Set.Icc (-y) (-x) ∧ z.2 ≤ A} ^ p * q ≤
      iidSequenceLaw ν
        (corridorEndpointEvent (-width) 0 drift threshold (p+remaining) 0 target) := by
  let step := Kernel.restrictNoise (killedMarkedStep (-width) 0 drift) {z | z.2 ≤ threshold}
  have hm : Measurable (Function.uncurry step) :=
    Kernel.measurable_restrictNoise _ (killedMarkedStep_measurable _ _ _)
      (measurableSet_le measurable_snd measurable_const)
  let K := Kernel.ofPartialStep ν step hm
  have hkernel (r : ℕ) (z : ℝ) (D : Set ℝ) (hD : MeasurableSet D) :
      (K ^ r) z D = iidSequenceLaw ν
        (corridorEndpointEvent (-width) 0 drift threshold r z D) := by
    rw [Kernel.pow_apply_ofPartialStep_eq_iidSequenceLaw ν step hm hD]
    simp only [step, endsInPrefix_restrictNoise_killedMarkedStep_iff, Set.ofPred_mem_eq]
  have hprefix : ν {z | z.1 ∈ Set.Icc (-y) (-x) ∧ z.2 ≤ A} ^ p ≤
      (K ^ p) 0 (Set.Icc (-(y+drift)*p) (-(x+drift)*p)) := by
    rw [hkernel _ _ _ measurableSet_Icc]
    have hbox : MeasurableSet {z : ℝ × ℝ | z.1 ∈ Set.Icc (-y) (-x) ∧ z.2 ≤ A} :=
      (measurableSet_Icc.preimage measurable_fst).inter
        (measurableSet_le measurable_snd measurable_const)
    rw [← iidSequenceLaw_measure_forall_lt ν _ hbox p]
    apply measure_mono
    intro s hs
    exact prefix_endpoint_mem p x y A threshold drift width hx hxy hdrift hA hfit hs
  have hglue := Kernel.mul_pow_apply_le_pow_add_apply_of_mem K p remaining 0
    (Set.Icc (-(y+drift)*p) (-(x+drift)*p)) target measurableSet_Icc htarget q
    (by intro z hz; rw [hkernel _ _ _ htarget]; exact hsuffix z hz)
  rw [hkernel _ _ _ htarget] at hglue
  calc
    _ ≤ q * (K ^ p) 0 (Set.Icc (-(y+drift)*p) (-(x+drift)*p)) := by
      simpa only [mul_comm] using mul_le_mul_left hprefix q
    _ ≤ _ := hglue

/-- Exact floor entrance geometry in Mallein v2 Lemma 3.4, p.10.
The raw prefix position is not replaced by εa: the compact interval is a
proved enclosure of the actual drifted [−yp,−xp] interval. -/
theorem floor_entrance_window (a ε x y drift width : ℝ)
    (ha : 0 < a) (hε : 0 < ε) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hdrift : 0 ≤ drift) (hdriftY : drift ≤ y)
    (hsize : 2 ≤ ε*a) (hfit : (y+drift)*ε ≤ width) :
    let p := ⌊ε*a⌋₊
    ε*a/2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ ε*a ∧
      (y+drift)*(p : ℝ) ≤ width*a ∧
      Set.Icc (-(y+drift)*(p : ℝ)) (-(x+drift)*(p : ℝ)) ⊆
        Set.Icc (-2*y*ε*a) (-x*ε*a/2) := by
  intro p
  have hp : (p : ℝ) ≤ ε*a := Nat.floor_le (mul_nonneg hε.le ha.le)
  have hp' : ε*a < (p : ℝ)+1 := Nat.lt_floor_add_one _
  have hpHalf : ε*a/2 ≤ (p : ℝ) := by linarith
  have hy : 0 ≤ y := hx.trans hxy
  have hmul := mul_le_mul_of_nonneg_left hp (add_nonneg hy hdrift)
  have hfit' := mul_le_mul_of_nonneg_right hfit ha.le
  refine ⟨hpHalf, hp, by nlinarith, ?_⟩
  intro z hz
  constructor
  · have hdy := mul_le_mul_of_nonneg_right hdriftY (mul_nonneg hε.le ha.le)
    nlinarith [hz.1]
  · have hxp := mul_le_mul_of_nonneg_left hpHalf hx
    have hdp := mul_nonneg hdrift (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
    nlinarith [hz.2]

/-- The actual first-moment entrance product in Mallein v2 Lemma 3.4,
p.10, with the exact floor prefix and a uniform compact suffix window.
The terminal target and the original global cutoff are retained throughout. -/
theorem floor_entrance_firstMoment_lower {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hb : HasBoundaryNormalization φ μ) (n : ℕ)
    (a ε x y drift width A R targetLower targetUpper : ℝ)
    (ha : 0 < a) (hε : 0 < ε) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hdrift : 0 ≤ drift) (hdriftY : drift ≤ y)
    (hsize : 2 ≤ ε*a) (hfit : (y+drift)*ε ≤ width) (horizon : ε*a ≤ n)
    (hA : A ≤ Real.log (1+Real.exp R)) (q : ℝ≥0∞)
    (hsuffix : ∀ z ∈ Set.Icc (-2*y*ε*a) (-x*ε*a/2), q ≤
      iidSequenceLaw (tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
        (corridorEndpointEvent (-(width*a)) 0 drift (Real.log (1+Real.exp R))
          (n-⌊ε*a⌋₊) z (Set.Icc targetLower targetUpper))) :
    let G : Set ((Fin (n+1) → ℝ) × (Fin n → ℝ)) :=
      {p | (∀ j, -(width*a) + drift*j ≤ p.1 j ∧ p.1 j ≤ drift*j) ∧
        ∀ j, p.2 j ≤ Real.log (1+Real.exp R)}
    ENNReal.ofReal (Real.exp (drift*n+targetLower)) *
      ((tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ))
        {z | z.1 ∈ Set.Icc (-y) (-x) ∧ z.2 ≤ A} ^ ⌊ε*a⌋₊ * q) ≤
      ∫⁻ t, State.markedPathCount 0 (relativeSpinalWeight (ι := ℕ) realPotential)
        n (G.indicator (fun _ => 1)) t
        ∂State.treeKernel (offspringKernel φ μ) (some 0) := by
  intro G
  let ν := tiltedMarkedPotentialLaw φ (-1) μ (relativeSpinalWeight φ)
  let : IsProbabilityMeasure ν :=
    tiltedMarkedPotentialLaw_isProbability φ μ hb (relativeSpinalWeight_measurable φ)
  obtain ⟨_, hp, hfitP, hwindow⟩ :=
    floor_entrance_window a ε x y drift width ha hε hx hxy hdrift hdriftY hsize hfit
  have hpn : ⌊ε*a⌋₊ ≤ n := by
    exact_mod_cast hp.trans horizon
  have hwidth : 0 ≤ width*a :=
    (mul_nonneg (add_nonneg (hx.trans hxy) hdrift) (Nat.cast_nonneg _)).trans hfitP
  have hprefix := entrance_endpoint_lower ν ⌊ε*a⌋₊ (n-⌊ε*a⌋₊)
    x y A (Real.log (1+Real.exp R)) drift (width*a) hx hxy hdrift hA hfitP
    (Set.Icc targetLower targetUpper) measurableSet_Icc q
    (fun z hz => hsuffix z (hwindow hz))
  rw [Nat.add_sub_of_le hpn] at hprefix
  have hmean := corridor_endpoint_firstMoment_lower φ μ hb n
    (-(width*a)) 0 drift R targetLower targetUpper
    (show (0 : ℝ) ∈ Set.Icc (-(width*a)) 0 from ⟨neg_nonpos.mpr hwidth, le_rfl⟩)
  simpa only [zero_add] using (mul_le_mul' le_rfl hprefix).trans hmean

/-- The floor prefix contributes precisely ε log r to the normalized
logarithmic cost; this is Mallein v2 Lemma 3.4's entrance cost on p.10.
This is an identity/limit, not a claim that a positive box mass exists. -/
theorem floor_entrance_log_cost {scale : ℕ → ℝ}
    (hscale : _root_.Filter.Tendsto scale _root_.Filter.atTop _root_.Filter.atTop)
    {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) :
    (∀ n, 0 < r ^ ⌊ε * scale n⌋₊) ∧ _root_.Filter.Tendsto
      (fun n => Real.log (r ^ ⌊ε * scale n⌋₊) / scale n)
      _root_.Filter.atTop (nhds (ε * Real.log r)) := by
  refine ⟨fun n => pow_pos hr _, ?_⟩
  have h := ((tendsto_nat_floor_mul_div_atTop hε).comp hscale).mul_const (Real.log r)
  simpa only [Real.log_pow, Function.comp_def, div_mul_eq_mul_div] using h

#print axioms exists_entrance_box_of_stable_attraction
#print axioms floor_entrance_firstMoment_lower
#print axioms corridor_endpoint_firstMoment_lower
#print axioms markedCount_firstMoment_lower
#print axioms entrance_endpoint_lower
#print axioms floor_entrance_window
#print axioms floor_entrance_log_cost

end LiteratureProofTest.Mallein2018Stable.SpinalFirstMoment
