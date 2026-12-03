/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.Crossing
public import BranchProc.Probability.BranchingRandomWalk.Spine.Path.SecondMoment.ChildContinuation

/-!
# Finite branching-barrier moment steps in Mallein v2 §3

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.BarrierSteps.firstMoment_crossing_bound`:
  `P(survival)≤∑_(k=1)^N exp(l_k−x) P(l_j<S_j≤u_j,j<k)` when
  l_0<x and the terminal corridor collapses, u_N≤l_N.
* `LiteratureProofTest.Mallein2018Stable.BarrierSteps.siblingMean_of_relativeWeight`:
  conditional on a realized parent family and distinguished child i,
  `∑_(j≠i) E Z_j≤exp(U−x) q exp(T) w_i` if log W+X_i≤T.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 3.3 pp.8–9 and Lemma 3.4 pp.10–11.
The source's exp(+position) convention is reflected. This entry reassembles
finite unions and the existing many-to-one first moment, then sums the
original-law child means against the actual relative sibling-weight budget.
It does not call the corresponding finished Core crossing-probability or
sibling-mean bound. Deterministic ancestral inclusion, general child moment
bounds, field independence and the deterministic relative-weight identity
are shared dependencies.

The relative mark here includes the distinguished child's own weight:
log(W/w_i), exactly the quantity in (1.9), instead of log((W−w_i)/w_i)
in the source count. The former is nonnegative and controls the latter;
its cutoff counts a subset and directly retains the assumed tail, including
one-child families without a log-zero real mark, and the nonnegative mark
convention of Lemma 2.6 even when the sibling-only logarithm is negative. This uses the same source
truncation/first-moment/MRCA route. No finite cross moment, finite variance
or total-family-weight tail is substituted. The finite-weight condition at
the realized family follows almost surely from original normalization; it
is not a new reproductive-moment condition. No (1.10) consequence is used.

These are finite quantitative steps, not the complete asymptotics in
Lemmas 3.3–3.4: variable prefix/suffix horizons, the boundary-start entrance,
full spine MRCA conditional decomposition and stable energy optimization
remain to be assembled.
-/

@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.BarrierSteps
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingProcess (offspringFieldLaw)
open BranchProc.ProbabilityTheory.RandomWalk
open _root_.ProbabilityTheory _root_.MeasureTheory
open scoped _root_.ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem firstMoment_crossing_bound
    {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ) (N : ℕ)
    (initial : ℝ) (lower upper : ℕ → ℝ) (hstart : lower 0 < initial)
    (hend : upper N ≤ lower N) :
    offspringFieldLaw μ
      (hasPathHistoryIn (ι := ι) φ N initial {p | ∀ j : Fin (N + 1), p j ≤ upper j}) ≤
      ∑ k : Fin N, ENNReal.ofReal (Real.exp (lower (k + 1) - initial)) *
        tiltedIncrementFieldLaw φ μ {increment |
          ∀ j : Fin (k + 1), lower j < history (k + 1) initial increment j.castSucc ∧
            history (k + 1) initial increment j.castSucc ≤ upper j} := by
  refine (measure_mono
    (hasPathHistoryIn_upper_subset_iUnion_firstDownCrossing φ N initial lower upper hstart hend)).trans ?_
  refine (measure_iUnion_fintype_le (offspringFieldLaw μ) _).trans ?_
  apply Finset.sum_le_sum
  intro k hk
  refine (measure_hasPathHistoryIn_le_exp_mul_spineProbability φ μ hboundary (k + 1)
    initial (lower (k + 1)) (firstDownCrossingHistory lower upper (k + 1))
    (measurableSet_firstDownCrossingHistory lower upper (k + 1)) (fun _ h => h.1)).trans ?_
  apply mul_le_mul_right
  apply measure_mono
  intro increment h
  exact h.2


private lemma sibling_mean_of_budget
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (n : ℕ) (x U : ℝ) (corridor : Set (Fin (n + 2) → ℝ))
    (hc : MeasurableSet corridor)
    (ht : ∀ p ∈ corridor, p ⟨n + 1, by omega⟩ ≤ U)
    (window : Set ℝ) (q : ℝ≥0∞)
    (hw : ∀ p ∈ corridor, p ⟨1, by omega⟩ ∈ window)
    (hp : ∀ y : ℝ, x + y ∈ window → tiltedIncrementFieldLaw φ μ
      {increment | prependHistory x (history n (x + y) increment) ∈ corridor} ≤ q)
    (ξ : Step ℕ X) (i : ℕ) (K : ℝ≥0∞)
    (hK : (∑' j : ℕ, if j ≠ i then realizedPotentialWeight φ (-1) ξ j else 0) ≤
      K * realizedPotentialWeight φ (-1) ξ i) :
    (∑' j : ℕ, if j ≠ i then ∫⁻ η, pathGenerationChildObservable φ n
      (corridor.indicator fun _ => (1 : ℝ≥0∞)) x j ξ η ∂offspringFieldLaw μ else 0) ≤
      (ENNReal.ofReal (Real.exp (U - x)) * q) *
        (K * realizedPotentialWeight φ (-1) ξ i) := by
  have hchild := lintegral_pathGenerationChildObservable_le_firstWindowProbability_mul_weight
    φ μ hboundary n x U corridor hc ht window q hw hp
  have hsum :
      (∑' j : ℕ, if j ≠ i then ∫⁻ η, pathGenerationChildObservable φ n
        (corridor.indicator fun _ => (1 : ℝ≥0∞)) x j ξ η ∂offspringFieldLaw μ else 0) ≤
      ∑' j : ℕ, (ENNReal.ofReal (Real.exp (U - x)) * q) *
        (if j ≠ i then realizedPotentialWeight φ (-1) ξ j else 0) := by
    apply tsum_le_tsum
    intro j
    dsimp only
    split_ifs with hji
    · exact hchild j ξ
    · simp
  rw [ENNReal.tsum_mul_left] at hsum
  exact hsum.trans (mul_le_mul_right hK _)



theorem siblingMean_of_relativeWeight
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (n : ℕ) (x U : ℝ) (corridor : Set (Fin (n + 2) → ℝ))
    (hc : MeasurableSet corridor)
    (ht : ∀ p ∈ corridor, p ⟨n + 1, by omega⟩ ≤ U)
    (window : Set ℝ) (q : ℝ≥0∞)
    (hw : ∀ p ∈ corridor, p ⟨1, by omega⟩ ∈ window)
    (hp : ∀ y : ℝ, x + y ∈ window → tiltedIncrementFieldLaw φ μ
      {increment | prependHistory x (history n (x + y) increment) ∈ corridor} ≤ q)
    (ξ : Step ℕ X) (i : ℕ) (hi : survive ξ i)
    (hf : totalPotentialWeight φ (-1) ξ ≠ ∞) {T : ℝ}
    (hT : logTotalPotentialWeight φ ξ + ξ.potentialValue' φ i ≤ T) :
    (∑' j : ℕ, if j ≠ i then ∫⁻ η, pathGenerationChildObservable φ n
      (corridor.indicator fun _ => (1 : ℝ≥0∞)) x j ξ η ∂offspringFieldLaw μ else 0) ≤
      (ENNReal.ofReal (Real.exp (U - x)) * q) *
        (ENNReal.ofReal (Real.exp T) * realizedPotentialWeight φ (-1) ξ i) := by
  apply sibling_mean_of_budget φ μ hboundary n x U corridor hc ht window q hw hp
    ξ i (ENNReal.ofReal (Real.exp T))
  have hsum : (∑' j : ℕ, if j ≠ i then realizedPotentialWeight φ (-1) ξ j else 0) ≤
      totalPotentialWeight φ (-1) ξ := by
    apply tsum_le_tsum
    intro j
    dsimp only
    split_ifs <;> simp_all
  exact hsum.trans (totalPotentialWeight_le_of_relative_log_le φ (-1) ξ i hi hf
    (by simpa only [neg_one_mul, sub_neg_eq_add, logTotalPotentialWeight] using hT))

end LiteratureProofTest.Mallein2018Stable.BarrierSteps

#print axioms LiteratureProofTest.Mallein2018Stable.BarrierSteps.firstMoment_crossing_bound
#print axioms LiteratureProofTest.Mallein2018Stable.BarrierSteps.siblingMean_of_relativeWeight
