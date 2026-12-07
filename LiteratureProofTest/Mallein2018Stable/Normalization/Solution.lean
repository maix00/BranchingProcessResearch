module
public import LiteratureProofTest.Mallein2018Stable.Normalization.Challenge
public import BranchProc.Probability.Distributions.Stable.Gaussian.Norming
import BranchProc.Probability.Distributions.Stable.Domain.SelfAttraction

/-!
# Verification of the literal normalizer obstruction

## Public declarations

- `LiteratureProofTest.Mallein2018Stable.Normalization.literalGaussianObstruction`:
  verifies the independent literal (1.7) target using Core's general
  small-cutoff and Gaussian results. The sign condition is checked explicitly.

This is a negative diagnosis of the printed normalizer assertion, not an
assertion that the corrected N-BRW speed theorem is false.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.Normalization
open BranchProc.ProbabilityTheory
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter _root_.Set
open scoped _root_.Topology _root_.NNReal

private theorem gaussianCDF_admissible (v : ℝ≥0) (hv : v ≠ 0) :
    0 < cdf (gaussianReal 0 v) 0 ∧ cdf (gaussianReal 0 v) 0 < 1 := by
  let μ := gaussianReal 0 v
  have hp (a b : ℝ) (hab : a < b) : 0 < μ (Ioo a b) := by
    apply pos_iff_ne_zero.mpr
    intro hz
    have hvol : (volume : Measure ℝ) (Ioo a b) ≠ 0 := by
      simp [Real.volume_Ioo, hab]
    exact hvol (gaussianReal_absolutelyContinuous' 0 hv hz)
  have hl : 0 < μ (Iic 0) := (hp (-1) 0 (by norm_num)).trans_le
    (measure_mono (fun x hx => hx.2.le))
  have hr : 0 < μ (Ioi 0) := (hp 0 1 (by norm_num)).trans_le
    (measure_mono (fun x hx => hx.1))
  have hlt : μ (Iic 0) < 1 := by
    apply lt_of_le_of_ne (by simpa using
      (measure_mono (subset_univ (Iic (0 : ℝ))) : μ (Iic 0) ≤ μ univ))
    intro heq
    have hz : μ (Ioi 0) = 0 := by
      rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, ← heq]
      simp
    exact hr.ne' hz
  simp only [cdf_eq_real, measureReal_def]
  change 0 < (μ (Iic 0)).toReal ∧ (μ (Iic 0)).toReal < 1
  exact ⟨ENNReal.toReal_pos hl.ne' (measure_ne_top _ _),
    by simpa using (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hlt⟩

theorem literalGaussianObstruction : GaussianObstruction := by
  intro v hv
  have hs := isStrictlyAlphaStable_gaussianReal_zero hv
  refine ⟨hs.isAlphaStable,gaussianCDF_admissible v hv,
    (strictStable_self_attraction hs).isInDomainOfAttraction,?_,?_⟩
  · exact (gaussianReal_sInf_scaleTime_fiber_tendsto_zero (α := 2) 0 v hv).comp
      tendsto_natCast_atTop_atTop
  · exact not_gaussianReal_attraction_along_sInf_scaleTime_fiber v hv

end LiteratureProofTest.Mallein2018Stable.Normalization
