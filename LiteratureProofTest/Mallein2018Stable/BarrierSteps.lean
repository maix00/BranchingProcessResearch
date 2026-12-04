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
  `∑_(j≠i) E Z_j≤exp(U−x) q exp(T) w_i` if the siblings-only
  relative sum S≤exp(T).
* `LiteratureProofTest.Mallein2018Stable.BarrierSteps.integrated_siblingMean_of_relativeWeight`:
  integrates these actual child means over the joint spinal law on a measurable
  event, retaining its probability and a lower bound for the chosen child's position.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 3.3 pp.8–9 and Lemma 3.4 pp.10–11.
The source's exp(+position) convention is reflected. This entry reassembles
finite unions and the existing many-to-one first moment, then sums the
original-law child means against the actual relative sibling-weight budget.
It does not call the corresponding finished Core crossing-probability or
sibling-mean bound. Deterministic ancestral inclusion, general child moment
bounds, field independence and the deterministic relative-weight identity
are shared dependencies.

The exact source siblings-only budget is used, including S=0 when there are
no siblings. SpinalEvent expresses log S≤T through the existing all-family
mark B using B≤log(1+exp T); ReproductiveTail proves the (1.9) tail implication
without equating the two marks. No finite cross moment, finite variance or
(1.10) consequence is used. The integration is reconstructed directly from
the pointwise source estimate and monotonicity of the nonnegative integral;
it does not call Core's completed integrated bound.

These are finite quantitative moment steps. BarrierSurvival assembles the
raw-clock Lemma 3.3 upper bound. For Lemma 3.4, the full ancestral-generation
MRCA sum and the marked boundary entrance with its final endpoint window
remain to be assembled; the integrated bound here is for one actual family.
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
    {T : ℝ} (hT : relativeSiblingWeight φ (ξ, i) ≤ ENNReal.ofReal (Real.exp T)) :
    (∑' j : ℕ, if j ≠ i then ∫⁻ η, pathGenerationChildObservable φ n
      (corridor.indicator fun _ => (1 : ℝ≥0∞)) x j ξ η ∂offspringFieldLaw μ else 0) ≤
      (ENNReal.ofReal (Real.exp (U - x)) * q) *
        (ENNReal.ofReal (Real.exp T) * realizedPotentialWeight φ (-1) ξ i) := by
  apply sibling_mean_of_budget φ μ hboundary n x U corridor hc ht window q hw hp
    ξ i (ENNReal.ofReal (Real.exp T))
  simpa only [ne_eq, ite_not] using siblingPotentialWeight_le_of_cutoff φ (ξ, i) hi hT

/-- Integrating the actual sibling continuation means on a measurable family/child
 event requires only its sibling budget and the selected child's lower position.
 No cross moment or independence of the event and family is assumed. -/
theorem integrated_siblingMean_of_relativeWeight
    {X : Type*} [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ℕ X)) [IsProbabilityMeasure μ]
    (hboundary : HasBoundaryNormalization φ μ)
    (n : ℕ) (x U L : ℝ) (corridor : Set (Fin (n + 2) → ℝ))
    (hc : MeasurableSet corridor)
    (ht : ∀ p ∈ corridor, p ⟨n + 1, by omega⟩ ≤ U)
    (window : Set ℝ) (q : ℝ≥0∞)
    (hw : ∀ p ∈ corridor, p ⟨1, by omega⟩ ∈ window)
    (hp : ∀ y : ℝ, x + y ∈ window → tiltedIncrementFieldLaw φ μ
      {increment | prependHistory x (history n (x + y) increment) ∈ corridor} ≤ q)
    (A : Set (Step ℕ X × ℕ)) (hA : MeasurableSet A) (T : ℝ)
    (ha : ∀ p ∈ A, survive p.1 p.2 ∧ relativeSiblingWeight φ p ≤ ENNReal.ofReal (Real.exp T) ∧
      L ≤ x + p.1.potentialValue' φ p.2) :
    (∫⁻ p, A.indicator (fun p => ∑' j : ℕ, if j ≠ p.2 then
        ∫⁻ η, pathGenerationChildObservable φ n
          (corridor.indicator fun _ => (1 : ℝ≥0∞)) x j p.1 η ∂offspringFieldLaw μ
        else 0) p ∂tiltedFamilyChildLaw φ (-1) μ) ≤
      ((ENNReal.ofReal (Real.exp (U - x)) * q) *
        (ENNReal.ofReal (Real.exp T) * ENNReal.ofReal (Real.exp (x - L)))) *
          (tiltedFamilyChildLaw φ (-1) μ) A := by
  classical
  calc
    _ ≤ ∫⁻ p, A.indicator (fun _ =>
        (ENNReal.ofReal (Real.exp (U - x)) * q) *
          (ENNReal.ofReal (Real.exp T) * ENNReal.ofReal (Real.exp (x - L)))) p
          ∂tiltedFamilyChildLaw φ (-1) μ := by
      apply lintegral_mono
      intro p
      by_cases h : p ∈ A
      · simp only [Set.indicator_of_mem h]
        obtain ⟨hs, hK, hL⟩ := ha p h
        have hweight : realizedPotentialWeight φ (-1) p.1 p.2 ≤
            ENNReal.ofReal (Real.exp (x - L)) := by
          simp only [realizedPotentialWeight, hs, ite_true]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          linarith
        exact (siblingMean_of_relativeWeight φ μ hboundary n x U
          corridor hc ht window q hw hp p.1 p.2 hs hK).trans
            (mul_le_mul' le_rfl (mul_le_mul' le_rfl hweight))
      · simp only [Set.indicator_of_notMem h, le_refl]
    _ = _ := by
      rw [lintegral_indicator hA, lintegral_const]
      simp only [Measure.restrict_apply_univ, mul_comm]

end LiteratureProofTest.Mallein2018Stable.BarrierSteps

#print axioms LiteratureProofTest.Mallein2018Stable.BarrierSteps.firstMoment_crossing_bound
#print axioms LiteratureProofTest.Mallein2018Stable.BarrierSteps.siblingMean_of_relativeWeight

#print axioms LiteratureProofTest.Mallein2018Stable.BarrierSteps.integrated_siblingMean_of_relativeWeight
