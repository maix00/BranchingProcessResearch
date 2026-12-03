/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.Basic
public import LiteratureProofTest.Mallein2018Stable.FunctionalBlocks

/-!
# The actual moving event in Mallein's deterministic partition

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.MovingPartition.globalCutoff_actualMovingCorridor_partition`:
  for a deterministic partition of `n` steps, uniform horizontal cell-window
  bounds with the common cutoff `n` multiply to a lower bound for the actual
  joint-IID moving-corridor endpoint event, including time zero and the nth observation.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 2.6, pp.6–7, after (2.10). The proof follows the
finite deterministic-time Markov product. It uses this reference's separately
reassembled `FunctionalBlocks.finitePartition_product_of_uniform_transitions`,
not Core's complete finite-list or moving-partition bound. The local cell
comparison and canonical partial-step law identification are reusable Core
primitives. No Core Marked.Moving.Partition import is used.

This is the actual event/product identification, with local window lower
bounds supplied by EndpointWindows. It does not assume an unidentified
transition law or substitute a different process. The initial core lies in the initial section, as in the article’s
f(0)<x<y<g(0); this supplies the time-zero constraint. All cores
are measurable, cell lengths may vary, and dependence inside each joint
observation is retained. The scale-dependent choice of partition and cores,
continuous-boundary energy approximation and full curved rate are still
separate obligations. The article's branching hypotheses (1.9) and (1.10)
are not modified or discharged by this random-walk calculation.
-/

@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.MovingPartition
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open BranchProc.Combinatorics.Sequence
open _root_.ProbabilityTheory _root_.MeasureTheory
open scoped _root_.BigOperators _root_.ENNReal

/-- The same original cutoff n is used in every block and every actual step. -/
theorem globalCutoff_actualMovingCorridor_partition
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (n : ℕ) (allowed : ℕ → Set ℝ) (ha : ∀ k, MeasurableSet (allowed k))
    (length : ℕ → ℕ) (lower upper : ℕ → ℝ) (core : ℕ → Set ℝ)
    (c : ℕ → ℝ≥0∞) (m : ℕ) (htotal : blockStart length m = n)
    (hcore : ∀ j ≤ m, MeasurableSet (core j))
    (hstart : core 0 ⊆ allowed 0)
    (hcell : ∀ j < m, ∀ i < length j,
      Set.Icc (lower j) (upper j) ⊆ allowed (blockStart length j + (i + 1)))
    (hlocal : ∀ j < m, ∀ x ∈ core j,
      c j ≤ iidSequenceLaw ν
        (corridorEndpointEvent (lower j) (upper j) 0 (n : ℝ) (length j)
          x (core (j + 1)))) :
    ∀ initial ∈ core 0, (∏ j ∈ Finset.range m, c j) ≤
      iidSequenceLaw ν {ω |
        (∀ j ≤ n, initial + AdditivePath.displacement j (fun k => (ω k).1) ∈ allowed j) ∧
        (∀ j < n, (ω j).2 ≤ (n : ℝ)) ∧
        initial + AdditivePath.displacement n (fun k => (ω k).1) ∈ core m} := by
  let K := Kernel.ofPartialStep ν (movingMarkedStep allowed 0 (n : ℝ))
    (movingMarkedStep_measurable allowed ha 0 (n : ℝ))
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
        (lower j) (upper j) 0 (n : ℝ) (blockStart length j) (length j)
        p.2 (core (j + 1)) (hcore (j + 1) (by omega)) (hcell j hj))
    simpa only [K, timeCore, blockStart_succ, ← hp', Prod.mk.eta] using hbound
  intro initial hi
  have hp := FunctionalBlocks.finitePartition_product_of_uniform_transitions
    K length timeCore c m ht hl (0, initial)
    (by simpa only [timeCore, blockStart_zero, Set.mem_prod,
      Set.mem_singleton_iff, true_and] using hi)
  have heq := pow_movingMarkedStep_apply ν allowed ha 0 (n : ℝ)
    0 (blockStart length m) initial (core m) (hcore m le_rfl)
  have heq' : (K ^ (∑ j ∈ Finset.range m, length j)) (0, initial) (timeCore m) =
      iidSequenceLaw ν (movingCorridorEndpointEvent allowed 0 (n : ℝ)
        0 (blockStart length m) initial (core m)) := by
    simpa only [K, timeCore, blockStart, zero_add] using heq
  have hbound := hp.trans_eq heq'
  rw [htotal] at hbound
  have hevent : movingCorridorEndpointEvent allowed 0 (n : ℝ) 0 n initial (core m) =
      {ω : ℕ → ℝ × ℝ |
        (∀ j ≤ n, initial + AdditivePath.displacement j (fun k => (ω k).1) ∈ allowed j) ∧
        (∀ j < n, (ω j).2 ≤ (n : ℝ)) ∧
        initial + AdditivePath.displacement n (fun k => (ω k).1) ∈ core m} := by
    ext ω
    simp only [movingCorridorEndpointEvent, Set.mem_ofPred_eq, sub_zero, zero_add]
    constructor
    · rintro ⟨⟨hpath, hmark⟩, hend⟩
      refine ⟨?_, hmark, hend⟩
      intro j hj
      cases j with
      | zero => simpa only [AdditivePath.displacement_zero, add_zero] using hstart hi
      | succ j => exact hpath j (by omega)
    · rintro ⟨hpath, hmark, hend⟩
      exact ⟨⟨fun j hj => hpath (j + 1) (by omega), hmark⟩, hend⟩
  simpa only [hevent] using hbound

end LiteratureProofTest.Mallein2018Stable.MovingPartition

#print axioms LiteratureProofTest.Mallein2018Stable.MovingPartition.globalCutoff_actualMovingCorridor_partition
