/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.Exploration.RootIndexed.SelectedSubtrees.FinitePopulation
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.RootIndexed

/-!
# Candidate trials rooted in the actual selected population

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.SelectedTrials.measure_candidate_trials_le`:
  among T starting generations of the actual capacity-N selection process,
  the probability that any selected particle starts an unrestricted subtree
  event A is at most T N P(A).

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 4.7, pp.16–17. The candidate population
is formed from all surviving children, including infinite child families;
this is not the first-N-slot truncation of an unordered offspring law.
Only the fresh-subtree factorization and union bound are used. Trials at
different starting times may overlap and need not be independent. This
is the candidate-union step, not the selected endpoint or speed theorem.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.SelectedTrials
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open _root_.MeasureTheory
open scoped _root_.ENNReal

/-- The same unrestricted trial event is tested at each particle of each
selected generation. Empty and non-full initial populations are allowed. -/
theorem measure_candidate_trials_le
    {Root α Mark Position Value : Type*}
    [Countable (RootIndexed.TreeNode Root α)]
    [MeasurableSpace (RootIndexed.TreeNode Root α)]
    [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)] [LinearOrder Value]
    [MeasurableSpace Mark] [MeasurableSpace Position]
    [AddCommMonoid Position] [MeasurableAdd₂ Position]
    [MeasurableSpace Value] [TopologicalSpace Value]
    [OpensMeasurableSpace Value] [SecondCountableTopology Value]
    [OrderClosedTopology Value] [MeasurableEq Value]
    (μ : Measure (Step α Mark)) [IsProbabilityMeasure μ]
    (N T : ℕ) (roots : Finset Root) (hroots : roots.card ≤ N)
    (initial : Root → Position) (d : Mark → Position) (hd : Measurable d)
    (φ : Position → Value) (hφ : Measurable φ)
    (A : Set (TreeNode α → Step α Mark)) (hA : MeasurableSet A) :
    RootIndexed.stepFieldLaw (Root := Root) μ
      {ω | ∃ k < T, ∃ p ∈ RootIndexed.selectedPopulationTotalized
        N roots initial d φ k ω, (fun v => ω p.1 (p.2++v)) ∈ A} ≤
      (T : ℝ≥0∞)*(N : ℝ≥0∞)*offspringFieldLaw μ A := by
  classical
  let P := RootIndexed.stepFieldLaw (Root := Root) μ
  let S := RootIndexed.selectedPopulationTotalized (α := α) N roots initial d φ
  let E := fun k => {ω | ∃ p ∈ S k ω, (fun v => ω p.1 (p.2++v)) ∈ A}
  have hOne (k : ℕ) : P (E k) ≤ (N : ℝ≥0∞)*offspringFieldLaw μ A := by
    have h := RootIndexed.measure_exists_mem_subtree_le_lintegral_card μ k (S k)
      (RootIndexed.selectedPopulationTotalized_adapted N roots initial d hd φ hφ k)
      (Filter.Eventually.of_forall (fun ω p hp =>
        (RootIndexed.selectedPopulationTotalized_depth N roots initial d φ k ω p hp).ge)) A hA
    have hcard : (∫⁻ ω, ((S k ω).card : ℝ≥0∞) ∂P) ≤ N := by
      calc
        _ ≤ ∫⁻ _, (N : ℝ≥0∞) ∂P := lintegral_mono (fun ω => by
          exact_mod_cast RootIndexed.selectedPopulationTotalized_card_le
            N roots initial d φ hroots k ω)
        _ = N := by simp [P]
    exact h.trans ((mul_le_mul_right hcard _).trans_eq (mul_comm _ _))
  have hUnion : {ω | ∃ k < T, ∃ p ∈ S k ω, (fun v => ω p.1 (p.2++v)) ∈ A} =
      ⋃ k ∈ Finset.range T, E k := by
    ext ω
    simp [E]
  rw [hUnion]
  calc
    _ ≤ ∑ k ∈ Finset.range T, P (E k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range T, (N : ℝ≥0∞)*offspringFieldLaw μ A :=
      Finset.sum_le_sum (fun k _ => hOne k)
    _ = _ := by simp [mul_assoc]

#print axioms measure_candidate_trials_le
end LiteratureProofTest.Mallein2018Stable.SelectedTrials
