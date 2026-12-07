/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import LiteratureProofTest.Mallein2018Stable.SelectedFailure
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Selection.InfiniteOffspring.Envelope
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Original square-moment budget for the actual restart displacement

## Public declarations

In `LiteratureProofTest.Mallein2018Stable.SelectedCycleMoment`:
* `displacement_memLp` proves the actual cycle reset displacement D is in L2
  from the original leftmost-child square moment on an ordered lawful law.
* `integral_sq_displacement_le` proves E[D^2]<=H^2*N E[Xi_0^2].
* `mean_displacement_le` combines success and true failure in E[D].
* `cycle_mean_ratio_le` bounds E[D]/E[T] by c plus the failure square budget,
  deriving E[T]>=1 for H>0.
* `bad_event_integral_le` applies native Cauchy–Schwarz on the true failure
  A={tau>H}, giving E[|D|1_A]<=sqrt(H^2*N E[Xi_0^2])*sqrt(P(A)).

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2 §4.4 pp.18–19 and assumption (1.10). Left reflection
turns max(L) into -min(Xi); its square is the same original extreme moment.
Ordered slots are a representation condition identifying slot zero, not a
cross moment. The H*sqrt(N) envelope bound is sufficient; no sqrt(H*N)
bound or first-moment replacement is presumed.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.SelectedCycleMoment
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.ProbabilityTheory
variable {N : ℕ}

private theorem displacement_measurable (hN : 0 < N) (H : ℕ) (c : ℝ) :
    Measurable (fun rows => (SelectedCycleLaw.mark hN H c rows).2) :=
  measurable_snd.comp ((SelectedCycleLaw.mark_measurable_stopped hN H c).mono
    (SelectedCycleLaw.duration_isStoppingTime hN H c).measurableSpace_le le_rfl)

private theorem ae_envelope (hN : 0 < N) (μ : Measure (Step ℕ ℝ))
    [IsProbabilityMeasure μ] (hb : HasBoundaryNormalization realPotential μ)
    (hn : μ nonemptySupport=1) (ho : μ (orderedBySteps realPotential)=1)
    (H : ℕ) (c : ℝ) :
    ∀ᵐ rows ∂generationEnvironmentLaw μ N, |(SelectedCycleLaw.mark hN H c rows).2| ≤
      ∑ t ∈ Finset.range H, infiniteOffspringBatchSlotZeroNorm hN (rows t) := by
  filter_upwards [generationEnvironmentLaw_ae_allGood μ (by
      simpa [totalPotentialWeight_real_neg_one] using
        hb.ae_totalPotentialWeight_ne_top realPotential μ) hn N,
    generationEnvironmentLaw_ae_allOrderedFirst μ ho hn N] with rows hg hf
  exact SelectedCycleLaw.abs_mark_snd_le hN H c rows hg
    (fun t i => (hf t i).1) (fun t i => (hf t i).2)

theorem displacement_memLp (hN : 0 < N) (μ : Measure (Step ℕ ℝ))
    [IsProbabilityMeasure μ] (hb : HasBoundaryNormalization realPotential μ)
    (hn : μ nonemptySupport=1) (ho : μ (orderedBySteps realPotential)=1)
    (hs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ) (H : ℕ) (c : ℝ) :
    MemLp (fun rows => (SelectedCycleLaw.mark hN H c rows).2) 2
      (generationEnvironmentLaw μ N) := by
  apply (memLp_two_iff_integrable_sq (displacement_measurable hN H c).aestronglyMeasurable).mpr
  apply (integrable_sq_sum_infiniteOffspringBatchSlotZeroNorm hN μ hs H).mono'
    ((displacement_measurable hN H c).pow_const 2).aestronglyMeasurable
  filter_upwards [ae_envelope hN μ hb hn ho H c] with rows hr
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  simpa only [← pow_two,sq_abs] using
    mul_self_le_mul_self (abs_nonneg (SelectedCycleLaw.mark hN H c rows).2) hr

theorem integral_sq_displacement_le (hN : 0 < N) (μ : Measure (Step ℕ ℝ))
    [IsProbabilityMeasure μ] (hb : HasBoundaryNormalization realPotential μ)
    (hn : μ nonemptySupport=1) (ho : μ (orderedBySteps realPotential)=1)
    (hs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ) (H : ℕ) (c : ℝ) :
    (∫ rows, (SelectedCycleLaw.mark hN H c rows).2^2 ∂generationEnvironmentLaw μ N) ≤
      (H : ℝ)^2*N * ∫ ξ, (value' ξ 0)^2 ∂μ := by
  apply le_trans (integral_mono_ae (displacement_memLp hN μ hb hn ho hs H c).integrable_sq
    (integrable_sq_sum_infiniteOffspringBatchSlotZeroNorm hN μ hs H) ?_)
    (integral_sq_sum_infiniteOffspringBatchSlotZeroNorm_le hN μ hs H)
  filter_upwards [ae_envelope hN μ hb hn ho H c] with rows hr
  simpa only [← pow_two,sq_abs] using
    mul_self_le_mul_self (abs_nonneg (SelectedCycleLaw.mark hN H c rows).2) hr

theorem bad_event_integral_le (hN : 0 < N) (μ : Measure (Step ℕ ℝ))
    [IsProbabilityMeasure μ] (hb : HasBoundaryNormalization realPotential μ)
    (hn : μ nonemptySupport=1) (ho : μ (orderedBySteps realPotential)=1)
    (hs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ) (H : ℕ) (c : ℝ) :
    (∫ rows in SelectedFailure.failure hN H c, |(SelectedCycleLaw.mark hN H c rows).2|
      ∂generationEnvironmentLaw μ N) ≤
      Real.sqrt ((H : ℝ)^2*N * ∫ ξ, (value' ξ 0)^2 ∂μ) *
        Real.sqrt ((generationEnvironmentLaw μ N).real (SelectedFailure.failure hN H c)) := by
  let P := generationEnvironmentLaw μ N
  let _ : IsProbabilityMeasure P := generationEnvironmentLaw_isProbability μ N
  let A := SelectedFailure.failure hN H c
  let D := fun rows => (SelectedCycleLaw.mark hN H c rows).2
  have hD := displacement_memLp hN μ hb hn ho hs H c
  have hDA : MemLp (fun rows => |D rows|) 2 (P.restrict A) := by
    simpa only [Real.norm_eq_abs] using hD.norm.mono_measure (Measure.restrict_le_self (μ := P) (s := A))
  have hOne : MemLp (fun _ : GenerationEnvironment N => (1 : ℝ)) 2 (P.restrict A) := memLp_const _
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P.restrict A)
    Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun rows => abs_nonneg (D rows)))
    (Filter.Eventually.of_forall (fun _ => (by norm_num : (0 : ℝ) ≤ 1)))
    (by simpa using hDA) (by simpa using hOne)
  have hh : (∫ rows in A, |D rows| ∂P) ≤
      Real.sqrt (∫ rows in A, (D rows)^2 ∂P) * Real.sqrt (P.real A) := by
    simpa [Real.sqrt_eq_rpow,Real.rpow_two,integral_const,smul_eq_mul] using hHolder
  have hsq : (∫ rows in A, (D rows)^2 ∂P) ≤
      ∫ rows, (D rows)^2 ∂P :=
    integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall (fun rows => sq_nonneg (D rows))) hD.integrable_sq
  exact hh.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (hsq.trans (integral_sq_displacement_le hN μ hb hn ho hs H c)))
    (Real.sqrt_nonneg _))

/-- Success and true failure contribute to the same actual cycle displacement. -/
theorem mean_displacement_le (hN : 0 < N) (μ : Measure (Step ℕ ℝ))
    [IsProbabilityMeasure μ] (hb : HasBoundaryNormalization realPotential μ)
    (hn : μ nonemptySupport=1) (ho : μ (orderedBySteps realPotential)=1)
    (hs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ)
    (H : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (∫ rows, (SelectedCycleLaw.mark hN H c rows).2 ∂generationEnvironmentLaw μ N) ≤
      c*(∫ rows, (SelectedCycleLaw.duration hN H c rows : ℝ) ∂generationEnvironmentLaw μ N) +
      Real.sqrt ((H : ℝ)^2*N * ∫ ξ, (value' ξ 0)^2 ∂μ) *
        Real.sqrt ((generationEnvironmentLaw μ N).real (SelectedFailure.failure hN H c)) := by
  let P := generationEnvironmentLaw μ N
  let _ : IsProbabilityMeasure P := generationEnvironmentLaw_isProbability μ N
  let A := SelectedFailure.failure hN H c
  let D := fun rows => (SelectedCycleLaw.mark hN H c rows).2
  let T := SelectedCycleLaw.duration hN H c
  have hD : Integrable D P := (displacement_memLp hN μ hb hn ho hs H c).integrable (by norm_num)
  have hT : Integrable (fun rows => (T rows : ℝ)) P := SelectedCycleLaw.duration_integrable hN H c P
  have hA := SelectedFailure.measurableSet_failure hN H c
  have hI : Integrable (A.indicator (fun rows => |D rows|)) P := hD.abs.indicator hA
  have hp : ∀ rows, D rows ≤ c*(T rows : ℝ)+A.indicator (fun rows => |D rows|) rows := by
    intro rows
    by_cases hfail : rows ∈ A
    · rw [Set.indicator_of_mem hfail]
      have ht : 0 ≤ c*(T rows : ℝ) := mul_nonneg hc (Nat.cast_nonneg _)
      linarith [le_abs_self (D rows)]
    · rw [Set.indicator_of_notMem hfail,add_zero]
      have hτ : SelectedCycleLaw.crossingTime hN c rows ≤ H := by
        simpa only [A,SelectedFailure.failure,Set.mem_ofPred_eq,not_not] using hfail
      exact (SelectedCycleLaw.maximum_lt_of_crossingTime_le hN H c rows hτ).le
  calc
    _ ≤ ∫ rows, c*(T rows : ℝ)+A.indicator (fun rows => |D rows|) rows ∂P :=
      integral_mono_ae hD ((hT.const_mul c).add hI) (Filter.Eventually.of_forall hp)
    _ = c*(∫ rows, (T rows : ℝ) ∂P)+(∫ rows in A, |D rows| ∂P) := by
      rw [integral_add (hT.const_mul c) hI,integral_const_mul,integral_indicator hA]
    _ ≤ _ := add_le_add_right (bad_event_integral_le hN μ hb hn ho hs H c) _

/-- Dividing by the actual mean duration gives the finite-cycle speed budget;
E[T]>=1 is derived, and the cutoff coefficient occurs only in the error. -/
theorem cycle_mean_ratio_le (hN : 0 < N) (μ : Measure (Step ℕ ℝ))
    [IsProbabilityMeasure μ] (hb : HasBoundaryNormalization realPotential μ)
    (hn : μ nonemptySupport=1) (ho : μ (orderedBySteps realPotential)=1)
    (hs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ)
    (H : ℕ) (hH : 0 < H) (c : ℝ) (hc : 0 ≤ c) :
    (∫ rows, (SelectedCycleLaw.mark hN H c rows).2 ∂generationEnvironmentLaw μ N) /
        (∫ rows, (SelectedCycleLaw.duration hN H c rows : ℝ) ∂generationEnvironmentLaw μ N) ≤
      c + Real.sqrt ((H : ℝ)^2*N * ∫ ξ, (value' ξ 0)^2 ∂μ) *
        Real.sqrt ((generationEnvironmentLaw μ N).real (SelectedFailure.failure hN H c)) := by
  let P := generationEnvironmentLaw μ N
  let _ : IsProbabilityMeasure P := generationEnvironmentLaw_isProbability μ N
  have ht := SelectedCycleLaw.one_le_mean_duration hN H hH c P
  have htpos : (0 : ℝ) < ∫ rows, (SelectedCycleLaw.duration hN H c rows : ℝ) ∂P := by linarith
  apply (div_le_iff₀ htpos).mpr
  have hnum := mean_displacement_le hN μ hb hn ho hs H c hc
  have he := mul_nonneg (Real.sqrt_nonneg ((H : ℝ)^2*N * ∫ ξ, (value' ξ 0)^2 ∂μ))
    (Real.sqrt_nonneg (P.real (SelectedFailure.failure hN H c)))
  nlinarith [mul_nonneg he (sub_nonneg.mpr ht)]

#print axioms mean_displacement_le
#print axioms cycle_mean_ratio_le
#print axioms displacement_memLp
#print axioms integral_sq_displacement_le
#print axioms bad_event_integral_le
end LiteratureProofTest.Mallein2018Stable.SelectedCycleMoment
