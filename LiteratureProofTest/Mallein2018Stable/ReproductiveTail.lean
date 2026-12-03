/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Spine.Tilted.RelativeWeight
public import BranchProc.Probability.BranchingRandomWalk.Assumptions.Structural

/-!
# From the source reproductive tail to the siblings-only cutoff

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.ReproductiveTail.sibling_tail_of_weighted_family_tail`
  transfers the original weighted all-family tail to the siblings-only tail
  under the actual joint spinal law, for any eventually nonnegative prefactor.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, (1.9), (3.7) and the proof of Lemma 3.4, pp.10–11.
In the reflected convention, B=log W+X_i, S=Σ_(j≠i) exp(X_i−X_j)
and 1+S=exp B. The source uses log S, including −∞ if S=0.
The non-strict source tail is bounded by the strict (1.9) tail. The implication
uses S<exp B, not equality of the two marks or tails.
The arbitrary prefactor includes the source x^α/L*(x); no cross moment,
finite variance, or extra integrability hypothesis is used. The weighted
probability is reconstructed from the one-generation spinal law below.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.ReproductiveTail
open BranchProc BranchProc.ProbabilityTheory
open _root_.MeasureTheory Filter
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open scoped _root_.ENNReal _root_.Classical Topology

private theorem weighted_tail_eq {ι X : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X)) (R : ℝ) :
    (∫⁻ ξ, ∑' i, realizedPotentialWeight φ (-1) ξ i *
      (if R < relativeSpinalWeight φ (ξ, i) then 1 else 0) ∂μ) =
      (tiltedFamilyChildLaw φ (-1) μ) {p | R < relativeSpinalWeight φ p} := by
  have hm : MeasurableSet {p : Step ι X × ι | R < relativeSpinalWeight φ p} :=
    measurableSet_lt measurable_const (relativeSpinalWeight_measurable φ)
  rw [← lintegral_indicator_one hm]
  have h := lintegral_tiltedFamilyChildLaw φ (-1) μ
    (F := {p | R < relativeSpinalWeight φ p}.indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator hm)
  simpa only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply] using h.symm

theorem sibling_tail_of_weighted_family_tail {ι X : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace X]
    (φ : Potential X) (μ : Measure (Step ι X))
    (hb : HasBoundaryNormalization φ μ) (c : ℝ → ℝ)
    (hc : ∀ᶠ R in atTop, 0 ≤ c R)
    (ht : Tendsto (fun R => c R * (∫⁻ ξ, ∑' i,
      realizedPotentialWeight φ (-1) ξ i *
        (if R < relativeSpinalWeight φ (ξ, i) then 1 else 0) ∂μ).toReal)
      atTop (𝓝 0)) :
    Tendsto (fun R => c R * ((tiltedFamilyChildLaw φ (-1) μ)
      {p | (R : EReal) ≤ ENNReal.log (relativeSiblingWeight φ p)}).toReal)
      atTop (𝓝 0) := by
  let := tiltedFamilyChildLaw_isProbability φ μ hb
  have ht' : Tendsto (fun R => c R * ((tiltedFamilyChildLaw φ (-1) μ)
      {p | R < relativeSpinalWeight φ p}).toReal) atTop (𝓝 0) := by
    simpa only [weighted_tail_eq] using ht
  have he (R : ℝ) : {p : Step ι X × ι |
      (R : EReal) ≤ ENNReal.log (relativeSiblingWeight φ p)} =
      {p | ENNReal.ofReal (Real.exp R) ≤ relativeSiblingWeight φ p} := by
    ext p
    have hlog : ENNReal.log (ENNReal.ofReal (Real.exp R)) = (R : EReal) := by
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos R), Real.log_exp]
    simp only [Set.mem_ofPred_eq, ← hlog, ENNReal.log_le_log_iff]
  simp_rw [he]
  apply squeeze_zero' _ _ ht'
  · filter_upwards [hc] with R hR
    exact mul_nonneg hR ENNReal.toReal_nonneg
  · filter_upwards [hc] with R hR
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_relativeSiblingWeight_tail_le φ μ
        (hb.ae_totalPotentialWeight_ne_top φ μ) R)) hR

#print axioms sibling_tail_of_weighted_family_tail
end LiteratureProofTest.Mallein2018Stable.ReproductiveTail
