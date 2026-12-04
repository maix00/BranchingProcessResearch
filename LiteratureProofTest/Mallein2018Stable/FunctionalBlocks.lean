/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.StableBlocks
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Rescaling.Compatibility
import BranchProc.Probability.Distributions.Stable.Attraction.Norming.Asymptotics.Inverse

/-!
# Original-law global-cutoff blocks in Mallein's enriched-walk proof

## Public declarations

- `LiteratureProofTest.Mallein2018Stable.FunctionalBlocks.globalCutoff_transitionBlocks_of_stableDomain`:
  transitions between distinct initial and terminal cores use the original
  global n cutoff and the non-strict tail condition, as in (2.8).

- `LiteratureProofTest.Mallein2018Stable.FunctionalBlocks.globalCutoff_clockBlocks_of_stableDomain`:
  actual scalar stable attraction supplies the path limit and open-window
  masses. The source clock constant, block-normalization ratio and local loss are
  derived from scalar attraction and (2.5); the product bounds every horizon.

- `LiteratureProofTest.Mallein2018Stable.FunctionalBlocks.finitePartition_product_of_uniform_transitions`:
  independently reassembles the finite deterministic-time kernel-power
  product from uniform transitions between changing measurable cores.
  It shares the one-composition inequality, not Core's finite-list result.

This is a source-assumption/parameter regression for Mallein,
*N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Lemma 2.6, pp. 6–7, (2.5), (2.7)–(2.8), using the general library theorems.
It no longer takes a functional limit or limiting window masses as inputs.
It is not an independent Prokhorov proof or the complete sharp rate of
Lemma 2.6. The actual raw time constant is retained, 0<α≤2 is explicit and
the index-one bias is derived from scalar attraction without sine centering.
The finite changing-core product is reassembled below from the local
probability bounds; it does not identify the product with the curved event.
General horizontal-window assembly is in `EndpointWindows.lean`; moving
boundaries and the printed normalization convention remain separate obligations. Source normalization caveats are in the audit.
-/

@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.FunctionalBlocks
open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped _root_.ENNReal _root_.Topology

/-- Global n is unchanged on each shorter block; the path law and the stable
window lower masses are derived from actual scalar attraction. -/
theorem globalCutoff_clockBlocks_of_stableDomain
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1)
    {lower upper ε : ℝ} (hε : 0 < ε)
    (hlower : lower + 4 * ε < 0) (hupper : 0 < upper - 4 * ε)
    (hwindows : ∀ i ∈ Finset.Icc (-3 : ℤ) 3,
      lower + 4 * ε < (((i : ℝ) - 1) * ε) ∧
        ((i : ℝ) + 1) * ε < upper - 4 * ε) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (B n) / (n : ℝ))
        atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ δ > 0, ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A > A₀,
            ∀ scale : ℕ → ℝ, Tendsto scale atTop atTop →
            Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
              ν.real {z | (n : ℝ) ≤ z.2}) atTop (𝓝 0) →
            ∀ᶠ n in atTop, ∀ total : ℕ,
              ∀ x : Set.Icc (-3 * (ε * scale n)) (3 * (ε * scale n)),
              ENNReal.ofReal (Real.exp
                ((C / (((upper - lower - 8 * ε) / 2) ^ α) - δ) * (d * A)) / 2) ^
                  (total / ⌊A * stableScaleTime α (ν.map Prod.fst) (scale n)⌋₊ + 1) ≤
                iidSequenceLaw ν
                  (corridorEvent (lower * scale n) (upper * scale n) 0 n total x) := by
  obtain ⟨d, hd, htime, P, hP, C, hEscape, hblocks⟩ :=
    exists_corridorClockBlockLowerBound_of_stableDomain
      ν hDOA hStable hcdf hε hlower hupper hwindows
  refine ⟨d, hd, htime, P, hP, C, hEscape, ?_⟩
  intro δ hδ
  obtain ⟨A₀, hA₀, hreturn⟩ := hblocks δ hδ
  refine ⟨A₀, hA₀, ?_⟩
  intro A hA scale hscale htail
  have hκ := (stableScaleTime_tendsto_atTop_of_stableSlowVariation
    hStable.alpha_pos hStable.alpha_le_two
    (hDOA.isSlowlyVarying_stableSlowVariation_of_strictStable
      (hDOA.isStrictlyAlphaStable_of_zeroCenter hStable))).comp hscale
  have he : Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
      ν.real {z | (n : ℝ) < z.2}) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ htail
    · filter_upwards [hκ.eventually_ge_atTop 0] with n hn
      exact mul_nonneg hn measureReal_nonneg
    · filter_upwards [hκ.eventually_ge_atTop 0] with n hn
      exact mul_le_mul_of_nonneg_left
        (measureReal_mono (fun z (hz : (n : ℝ) < z.2) => hz.le)) hn
  exact hreturn A hA scale (fun n => n) hscale he

/-- The same global cutoff n applies to transitions from a source core to
any strictly interior terminal core; it is not replaced by the block length.
This is a source-parameter regression, sharing Core's analytic transfer. -/
theorem globalCutoff_transitionBlocks_of_stableDomain
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ)
    (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
      IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
      ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
        ∀ (lower upper sourceCenter targetCenter ε : ℝ), 0 < ε →
          lower - sourceCenter + 4 * ε < 0 →
          0 < upper - sourceCenter - 4 * ε →
          (∀ i ∈ Finset.Icc (-3 : ℤ) 3,
            lower - sourceCenter + 4 * ε <
                targetCenter - sourceCenter + ((i : ℝ) - 1) * ε ∧
              targetCenter - sourceCenter + ((i : ℝ) + 1) * ε <
                upper - sourceCenter - 4 * ε) →
          ∀ δ > 0, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r > r₀,
            ∀ (scale : ℕ → ℝ) (blockLength : ℕ → ℕ),
            (∀ᶠ n in atTop, 0 < scale n) → Tendsto blockLength atTop atTop →
            Tendsto (fun n => B (blockLength n) / scale n) atTop (𝓝 r) →
            Tendsto (fun n => (blockLength n : ℝ) * ν.real {z | (n : ℝ) ≤ z.2})
              atTop (𝓝 0) →
            ∀ᶠ n in atTop, ∀ x ∈ Set.Icc ((sourceCenter - 3 * ε) * scale n)
                ((sourceCenter + 3 * ε) * scale n),
              ENNReal.ofReal (Real.exp
                ((C / (((upper - lower - 8 * ε) / 2) ^ α) - δ) * r ^ α) / 2) ≤
                iidSequenceLaw ν
                  (corridorEndpointEvent (lower * scale n) (upper * scale n) 0
                    (n : ℝ) (blockLength n) x
                    (Set.Icc ((targetCenter - 3 * ε) * scale n)
                      ((targetCenter + 3 * ε) * scale n))) := by
  obtain ⟨P, hP, C, hEscape, htransition⟩ :=
    exists_transitionBlockLowerBound_of_stableDomain ν hDOA hStable hcdf
  refine ⟨P, hP, C, hEscape, ?_⟩
  intro lower upper sourceCenter targetCenter ε hε hlower hupper hwindows δ hδ
  obtain ⟨r₀, hr₀, hblocks⟩ := htransition lower upper sourceCenter targetCenter
    ε hε hlower hupper hwindows δ hδ
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr scale blockLength hscale hblock hratio htail
  have he : Tendsto (fun n => (blockLength n : ℝ) * ν.real {z | (n : ℝ) < z.2})
      atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) _ htail
    intro n
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono (fun z (hz : (n : ℝ) < z.2) => hz.le)) (Nat.cast_nonneg _)
  exact hblocks r hr scale blockLength hscale hblock hratio (fun n => n) he

/-- The finite deterministic-partition product in the source Markov
argument. Local bounds come from the endpoint windows after the actual
killed-walk kernel has been identified; no such identification is assumed
proved by this intermediate theorem. -/
theorem finitePartition_product_of_uniform_transitions
    {S : Type*} [MeasurableSpace S] (K : Kernel S S)
    (length : ℕ → ℕ) (core : ℕ → Set S) (c : ℕ → ℝ≥0∞) (m : ℕ)
    (hcore : ∀ j ≤ m, MeasurableSet (core j))
    (hlocal : ∀ j < m, ∀ x ∈ core j, c j ≤ (K ^ length j) x (core (j + 1))) :
    ∀ x ∈ core 0, (∏ j ∈ Finset.range m, c j) ≤
      (K ^ (∑ j ∈ Finset.range m, length j)) x (core m) := by
  induction m with
  | zero =>
    intro x hx
    simp only [Finset.prod_range_zero, Finset.sum_range_zero, pow_zero]
    change (1 : ℝ≥0∞) ≤ Kernel.id x (core 0)
    rw [Kernel.id_apply, Measure.dirac_apply' _ (hcore 0 le_rfl)]
    simp [hx]
  | succ m ih =>
    intro x hx
    have hprev := ih (fun j hj => hcore j (by omega))
      (fun j hj => hlocal j (by omega)) x hx
    have htail := BranchProc.ProbabilityTheory.Kernel.mul_apply_le_comp_apply_of_mem
      (K ^ (∑ j ∈ Finset.range m, length j)) (K ^ length m) x (core m) (core (m + 1))
      (hcore m (by omega)) (hcore (m + 1) le_rfl) (c m) (hlocal m (by omega))
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hprod : (K ^ ((∑ j ∈ Finset.range m, length j) + length m)) =
        (K ^ length m) ∘ₖ (K ^ (∑ j ∈ Finset.range m, length j)) := by
      rw [Nat.add_comm, Kernel.pow_add]
    rw [hprod]
    calc
      _ = c m * ∏ j ∈ Finset.range m, c j := mul_comm _ _
      _ ≤ c m * (K ^ (∑ j ∈ Finset.range m, length j)) x (core m) :=
        mul_le_mul' le_rfl hprev
      _ ≤ _ := htail

end LiteratureProofTest.Mallein2018Stable.FunctionalBlocks

#print axioms LiteratureProofTest.Mallein2018Stable.FunctionalBlocks.globalCutoff_clockBlocks_of_stableDomain

#print axioms LiteratureProofTest.Mallein2018Stable.FunctionalBlocks.globalCutoff_transitionBlocks_of_stableDomain

#print axioms LiteratureProofTest.Mallein2018Stable.FunctionalBlocks.finitePartition_product_of_uniform_transitions
