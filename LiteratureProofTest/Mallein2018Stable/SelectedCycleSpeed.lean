/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import LiteratureProofTest.Mallein2018Stable.SelectedCycleMoment
public import LiteratureProofTest.Mallein2018Stable.SelectedCycleFirstMoment
public import BranchProc.Probability.Sequence.IID.Blocks.SpeedComparison
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.InfiniteOffspring.Kingman.Limit

/-!
# Actual selected speed and the stopped-cycle mean

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2 §4.4 pp.18–19. We use the left-reflected source process.
The existing same-batch reset comparison and joint IID marks identify the
actual speed with a bound by E[D]/E[T]. No independence between D and T
within a cycle is assumed. The source square moment then controls true failure
A={tau>H}; this is not the event {T=H}.

## Public declarations

* `speed_le_cycle_mean`: every actual almost sure speed is bounded by the
  stopped-cycle displacement/duration ratio, using only the extreme first moment.
* `exists_speed_le`: the original extreme-child square moment derives existence
  of an actual almost sure speed and its finite-horizon failure budget.

The stable-scale limit and the arbitrary-lambda source claim are not asserted here.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.SelectedCycleSpeed
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.Topology
variable {N : ℕ}

theorem speed_le_cycle_mean (hN : 0 < N) (μ : Measure (Step ℕ ℝ))
    [IsProbabilityMeasure μ] (hb : HasBoundaryNormalization realPotential μ)
    (hn : μ nonemptySupport=1) (ho : μ (orderedBySteps realPotential)=1)
    (hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ)
    (H : ℕ) (hH : 0 < H) (c v : ℝ)
    (hv : ∀ᵐ rows ∂generationEnvironmentLaw μ N,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * SelectedCycleLaw.run n rows ⟨0,hN⟩)
        atTop (𝓝 v)) :
    v ≤ (∫ rows, (SelectedCycleLaw.mark hN H c rows).2 ∂generationEnvironmentLaw μ N) /
      (∫ rows, (SelectedCycleLaw.duration hN H c rows : ℝ) ∂generationEnvironmentLaw μ N) := by
  let P := generationEnvironmentLaw μ N
  let _ : IsProbabilityMeasure P := generationEnvironmentLaw_isProbability μ N
  let shift := fun (rows : GenerationEnvironment N) n => rows (SelectedCycleLaw.duration hN H c rows+n)
  let M := fun k rows => SelectedCycleLaw.mark hN H c (shift^[k] rows)
  let T := fun k rows => (M k rows).1
  let D := fun k rows => (M k rows).2
  have hi := SelectedCycleLaw.marks_independent hN H c μ
  have hTmeas : Measurable (fun p : ℕ × ℝ => (p.1 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst
  have htind : Pairwise (fun i j => IndepFun
      (fun rows => (T i rows : ℝ)) (fun rows => (T j rows : ℝ)) P) :=
    fun i j hij => (hi.comp (fun _ p => (p.1 : ℝ)) (fun _ => hTmeas)).indepFun hij
  have hdind : Pairwise (fun i j => IndepFun (D i) (D j) P) :=
    fun i j hij => (hi.comp (fun _ p => p.2) (fun _ => measurable_snd)).indepFun hij
  have htident (k : ℕ) : IdentDistrib (fun rows => (T k rows : ℝ))
      (fun rows => (T 0 rows : ℝ)) P P := by
    simpa only [T,M,shift,P,Function.iterate_zero_apply,Function.comp_def] using
      (SelectedCycleLaw.mark_identDistrib hN H c μ k).comp hTmeas
  have hdident (k : ℕ) : IdentDistrib (D k) (D 0) P P := by
    simpa only [D,M,shift,P,Function.iterate_zero_apply,Function.comp_def] using
      (SelectedCycleLaw.mark_identDistrib hN H c μ k).comp measurable_snd
  have htint : Integrable (fun rows => (T 0 rows : ℝ)) P :=
    SelectedCycleLaw.duration_integrable hN H c P
  have hdint : Integrable (D 0) P :=
    SelectedCycleFirstMoment.displacement_integrable hN μ hb hn ho hslot H c
  have hmean : 0 < ∫ rows, (T 0 rows : ℝ) ∂P := by
    have h := SelectedCycleLaw.one_le_mean_duration hN H hH c P
    change 0 < ∫ rows, (SelectedCycleLaw.duration hN H c rows : ℝ) ∂P
    linarith
  apply limit_le_expectedCycleReward_div_meanDuration P T D htint htind htident hmean
    hdint hdind hdident (fun rows n => SelectedCycleLaw.run n rows ⟨0,hN⟩) v hv
  filter_upwards [generationEnvironmentLaw_ae_allGood μ (by
      simpa [totalPotentialWeight_real_neg_one] using
        hb.ae_totalPotentialWeight_ne_top realPotential μ) hn N] with rows hg
  let length := fun s => SelectedCycleLaw.duration hN H c (fun t => rows (s+t))
  let S := SelectedCycles.cycleState hN rows hg length
  have htime (k : ℕ) : ∑ i ∈ Finset.range k, T i rows = (S k).1 := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      rw [Finset.sum_range_succ,ih]
      have ht : T k rows = length (S k).1 := by
        dsimp only [T,M,shift]
        rw [SelectedCycleLaw.stoppedShift_iterate_eq hN H c rows hg k]
        rfl
      rw [ht]
      rfl
  have hreward (k : ℕ) : ∑ i ∈ Finset.range k, D i rows = (S k).2 := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      rw [Finset.sum_range_succ,ih]
      have hd := SelectedCycleLaw.mark_snd_eq_cycleState_increment hN H c rows hg k
      change D k rows = (S (k+1)).2 - (S k).2 at hd
      linarith
  intro k
  rw [htime,hreward,SelectedCycleLaw.run_eq_infiniteOffspringRun rows hg]
  exact SelectedCycles.run_le_cycleState hN rows hg length k ⟨0,hN⟩

theorem exists_speed_le (hN : 0 < N) (μ : Measure (Step ℕ ℝ))
    [IsProbabilityMeasure μ] (hb : HasBoundaryNormalization realPotential μ)
    (hn : μ nonemptySupport=1) (ho : μ (orderedBySteps realPotential)=1)
    (hs : Integrable (fun ξ : Step ℕ ℝ => (value' ξ 0)^2) μ)
    (H : ℕ) (hH : 0 < H) (c : ℝ) (hc : 0 ≤ c) :
    ∃ v : ℝ,
      (∀ᵐ rows ∂generationEnvironmentLaw μ N,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * SelectedCycleLaw.run n rows ⟨0,hN⟩)
          atTop (𝓝 v)) ∧
      v ≤ c + Real.sqrt ((H : ℝ)^2*N * ∫ ξ, (value' ξ 0)^2 ∂μ) *
        Real.sqrt ((generationEnvironmentLaw μ N).real (SelectedFailure.failure hN H c)) := by
  have htwo : MemLp (fun ξ : Step ℕ ℝ => value' ξ 0) 2 μ :=
    (memLp_two_iff_integrable_sq (value'_measurable 0).aestronglyMeasurable).mpr hs
  have hslot : Integrable (fun ξ : Step ℕ ℝ => |value' ξ 0|) μ := by
    simpa only [Real.norm_eq_abs] using htwo.norm.integrable (by norm_num)
  obtain ⟨w,hw,_⟩ := repairedInfiniteSelection_tendsto_constant_L1_of_leftmostMoment
    hN μ hb hn ho hslot
  have hv : ∀ᵐ rows ∂generationEnvironmentLaw μ N,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * SelectedCycleLaw.run n rows ⟨0,hN⟩)
        atTop (𝓝 (-w)) := by
    filter_upwards [hw] with rows hr
    simpa only [repairedInfiniteSelectionSubadditiveArray,SelectedCycleLaw.run,
      Nat.zero_add,mul_neg,neg_neg] using hr.neg
  exact ⟨-w,hv,(speed_le_cycle_mean hN μ hb hn ho hslot H hH c (-w) hv).trans
    (SelectedCycleMoment.cycle_mean_ratio_le hN μ hb hn ho hs H hH c hc)⟩

#print axioms speed_le_cycle_mean
#print axioms exists_speed_le
end LiteratureProofTest.Mallein2018Stable.SelectedCycleSpeed
