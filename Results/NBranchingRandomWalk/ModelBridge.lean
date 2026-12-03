/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import Results.NBranchingRandomWalk.Definitions
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Admissible.Real
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.EndpointDeviation.Endpoint.Sequence.FirstMoment.Noncentered
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.Limit.Noncentered
/-!
# Proved identifications of the independent model with Core

No model identity is a hypothesis. These are global samplewise identities,
including the off-domain fallback; almost-sure admissibility is proved separately.

## Public declarations

- `firstN_eq`: full-candidate first-N selectors coincide.
- `position_eq`: cumulative positions coincide.
- `observed_eq`: generation observations coincide.
- `children_eq`: all present child candidates coincide.
- `population_eq`: the complete selected populations coincide at every generation.
- `minimumPosition_eq`: their actual minimum minimumPosition observations coincide.
- `fieldLaw_eq`: the raw IID field laws coincide.
- `zeroInitialMinimumPosition_eq`: common-countable-root minimumPosition observations coincide.
- `childWeight_eq`: each exponential slot weight coincides.
- `totalWeight_eq`: the full sum, including repeated values, coincides.
- `familyBias_eq`: joint family/child weighted laws coincide.
- `spineLaw_eq`: normalized spinal displacement laws coincide.
- `weakTail_iff`: the actual weak reproductive-tail hypotheses are equivalent.
- `firstDisplacement_eq`: minimum branch displacements coincide.
- `admissible_ae`: finite negative Laplace mass implies lawful selection at all times.
-/
namespace BranchProc.Research.NBranchingRandomWalk
@[expose] public section
open _root_.MeasureTheory
open scoped ENNReal
open _root_.BranchProc.Combinatorics.Branching
open _root_.BranchProc.Combinatorics.Selection.NSelection
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open Selection.NSelection.EndpointDeviation

private theorem spec_iff {ι : Type*} [LinearOrder ι]
    (N : ℕ) (value : ι → ℝ) (C : Set ι) (s : Finset ι) :
    firstNSpec N value C s ↔ IsFirstNBy N value C s := by
  constructor
  · rintro ⟨a,b,c,d⟩; exact ⟨a,b,c,d⟩
  · intro h; exact ⟨h.subset,h.card_finite,h.card_infinite,h.lower⟩

theorem firstN_eq {ι : Type*} [LinearOrder ι]
    (N : ℕ) (value : ι → ℝ) (C : Set ι) :
    firstN N value C = selectFirstNFromSetTotalized N id (fun _ => C) value := by
  classical
  by_cases h : lowerFinite value C
  · have hc : IsLowerFiniteBy value C := h
    obtain ⟨s,hs⟩ := admitsFirstNBy_of_lowerFinite N value hc
    have hex : ∃ s, firstNSpec N value C s := ⟨s, (spec_iff N value C s).2 hs⟩
    simp only [firstN, ite_eq_left h, dite_eq_left hex]
    exact ((spec_iff N value C _).1 hex.choose_spec).unique
      (selectFirstNFromSetTotalized_spec N id (fun _ => C) value hc)
  · have hc : ¬ IsLowerFiniteBy value C := h
    simp [firstN, h, selectFirstNFromSetTotalized, hc]

private theorem mappedValue (ξ : Step ℕ ℝ) (i : ℕ) :
    value' (ξ.map id) i = (ξ i).getD 0 := by
  simp [value', Step.map]

private theorem pathSum_eq (ξ : List ℕ → Offspring) (s : ℝ) (v u : List ℕ) :
    pathSum ξ s v u = s + displaceWith id ξ v u := by
  induction u generalizing s v with
  | nil => simp [pathSum]
  | cons i u ih =>
    rw [pathSum, ih, displaceWith_cons, mappedValue]
    exact add_assoc _ _ _

theorem position_eq {Root : Type*} (initial : Root → ℝ) (field : Field Root) (q : Node Root) :
    position initial field q = RootIndexed.position initial id field q.1 q.2 := by
  simp only [position, pathSum_eq, zero_add, RootIndexed.position, RootIndexed.displace]

theorem observed_eq {Root : Type*} (initial : Root → ℝ) (field : Field Root) (n : ℕ) :
    observed initial field n = RootIndexed.observedPositionAtGeneration initial id id n field := by
  funext q
  simp only [observed, RootIndexed.observedPositionAtGeneration,
    RootIndexed.positionAtGeneration, id_eq, position_eq]

theorem children_eq {Root : Type*} [DecidableEq (Node Root)]
    (n : ℕ) (parents : Finset (Node Root)) (field : Field Root) :
    children n parents field = Population.childrenAtGeneration n parents field := by
  ext q
  simp only [children, Population.childrenAtGeneration,
    Combinatorics.UlamHarris.RootIndexed.parent, survive, Set.mem_ofPred_eq]
  cases h : q.2.getLast? <;> simp [h]

theorem population_eq (m N : ℕ) (initial : Fin m → ℝ) (field : Field (Fin m)) (n : ℕ) :
    population m N initial field n =
      @RootIndexed.selectedPopulationWithParameter m N n (nodeOrder (Fin m)).toDecidableEq
        (nodeOrder (Fin m)) (initial,field) := by
  classical
  letI := nodeOrder (Fin m)
  induction n with
  | zero => rfl
  | succ n ih =>
    change firstN N (observed initial field (n+1))
      (children n (population m N initial field n) field) = _
    rw [firstN_eq, children_eq, ih, observed_eq]
    rfl

theorem minimumPosition_eq (m N n : ℕ) (initial : Fin m → ℝ) (field : Field (Fin m)) :
    minimumPosition m N n initial field =
      @RootIndexed.selectedPopulationEndpointWithParameter m N n
        (nodeOrder (Fin m)).toDecidableEq (nodeOrder (Fin m)) (initial,field) := by
  classical
  simp only [minimumPosition, population_eq, observed_eq,
    RootIndexed.selectedPopulationEndpointWithParameter]

theorem fieldLaw_eq {Root : Type*} (μ : Measure Offspring) :
    fieldLaw (Root := Root) μ = RootIndexed.stepFieldLaw (Root := Root) μ := rfl

theorem zeroInitialMinimumPosition_eq (m N n : ℕ) (field : Field ℕ) :
    zeroInitialMinimumPosition m N n field =
      @Selection.NSelection.EndpointDeviation.countableRootEndpointMinimum m N n
        (nodeOrder (Fin m)) field := by
  letI := nodeOrder (Fin m)
  rw [zeroInitialMinimumPosition, minimumPosition_eq]
  have hd : (nodeOrder (Fin m)).toDecidableEq =
      (inferInstance : DecidableEq (Node (Fin m))) := Subsingleton.elim _ _
  rw [hd]
  exact (firstNSelectedEndpointMinimum_eq_endpointWithParameter_zero
    m N n _).symm

theorem childWeight_eq (β : ℝ) (ξ : Offspring) (i : ℕ) :
    childWeight β ξ i = realizedPotentialWeight realPotential (-β) ξ i := by
  classical
  cases h : ξ i <;> simp [childWeight, realizedPotentialWeight, survive,
    Step.potentialValue', Step.potentialAt?, realPotential, h]

theorem totalWeight_eq (β : ℝ) (ξ : Offspring) :
    totalWeight β ξ = totalPotentialWeight realPotential (-β) ξ := by
  simp only [totalWeight, totalPotentialWeight, childWeight_eq]

theorem familyBias_eq (β : ℝ) (μ : Measure Offspring) :
    familyBias β μ = tiltedFamilyChildLaw realPotential (-β) μ := by
  simp only [familyBias, tiltedFamilyChildLaw, childWeight_eq]

private theorem displacementValue (ξ : Offspring) (i : ℕ) :
    (ξ i).getD 0 = Step.potentialValue' realPotential ξ i := by
  simp [Step.potentialValue', Step.potentialAt?, realPotential]

theorem spineLaw_eq (β v : ℝ) (μ : Measure Offspring) :
    spineLaw β v μ =
      (ENNReal.ofReal (Real.exp (β * v)) • tiltedPotentialLaw realPotential (-β) μ).map
        (fun x => β * (x - v)) := by
  simp only [spineLaw, familyBias_eq, displacementValue, tiltedPotentialLaw]

theorem weakTail_iff (β : ℝ) (μ : Measure Offspring) :
    weakTail β μ ↔ BranchProc.MeasureTheory.HasVanishingQuadraticTail
      (tiltedFamilyChildLaw realPotential (-β) μ)
      (fun p => Real.log (totalPotentialWeight realPotential (-β) p.1).toReal +
        β * Step.potentialValue' realPotential p.1 p.2) := by
  simp only [weakTail, familyBias_eq, totalWeight_eq, displacementValue,
    BranchProc.MeasureTheory.HasVanishingQuadraticTail]

theorem firstDisplacement_eq (ξ : Offspring) :
    firstDisplacement ξ = ((Step.ranked realPotential ξ 0).getD 0) := by
  classical
  let C := {i | ∃ x, ξ i = some x}
  let value := fun i => (ξ i).getD 0
  let P := fun p => lowerFinite value C ∧ p ∈ C ∧
    {q | q ∈ C ∧ key value q < key value p}.ncard = 0
  change (if h : ∃ p, P p then (ξ h.choose).getD 0 else 0) = _
  by_cases h : ∃ p, P p
  · have hp := h.choose_spec
    have hs : Step.ranked realPotential ξ 0 = ξ h.choose := by
      cases he : ξ h.choose with
      | none => exact False.elim (by simpa [C, he] using hp.2.1)
      | some x =>
        apply (Step.ranked_eq_some_iff realPotential ξ 0 x).2
        refine ⟨h.choose, ?_, he, ?_⟩
        · simpa only [value, C, displacementValue, lowerFinite, IsLowerFiniteBy,
            key, valueKey, support, survive] using hp.1
        · simpa only [value, C, displacementValue, lowerFinite, IsLowerFiniteBy,
            key, valueKey, support, survive] using hp.2.2
    rw [dite_eq_left h, hs]
  · have hs : Step.ranked realPotential ξ 0 = none := by
      cases he : Step.ranked realPotential ξ 0 with
      | none => rfl
      | some x =>
        obtain ⟨p,hg,hx,hr⟩ := (Step.ranked_eq_some_iff realPotential ξ 0 x).1 he
        exfalso
        apply h
        exact ⟨p, by simpa only [P, value, C, displacementValue, lowerFinite, IsLowerFiniteBy,
          key, valueKey, support, survive] using
          (show IsLowerFiniteBy (Step.potentialValue' realPotential ξ) (support ξ) ∧
            p ∈ support ξ ∧ {q | q ∈ support ξ ∧
              valueKey (Step.potentialValue' realPotential ξ) q <
                valueKey (Step.potentialValue' realPotential ξ) p}.ncard = 0 from
              ⟨hg, ⟨x,hx⟩,hr⟩)⟩
    simp only [dite_eq_right h, hs, Option.getD_none]

/-- Finite expected negative exponential weight alone rules out the empty
fallback almost surely at every generation. No critical tilt or moments added. -/
theorem admissible_ae (μ : Measure Offspring) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0 < β) (hfinite : (∫⁻ ξ, totalWeight β ξ ∂μ) ≠ ∞)
    (m N : ℕ) (initial : Fin m → ℝ) :
    ∀ᵐ field ∂fieldLaw μ, ∀ n,
      @lowerFinite (Node (Fin m)) (nodeOrder (Fin m)) (observed initial field (n+1))
        (children n (population m N initial field n) field) := by
  classical
  letI := nodeOrder (Fin m)
  letI : DecidableEq (Node (Fin m)) := (nodeOrder (Fin m)).toDecidableEq
  have hleft := ae_isLeftLocallyFinite_of_exponentialMoment μ hβ
    (by simpa only [totalWeight_eq] using hfinite)
  have h := RootIndexed.selectedPopulationTotalized_admissible_ae_of_leftLocallyFinite
    μ hleft N Finset.univ initial
  rw [← fieldLaw_eq] at h
  filter_upwards [h] with field hf
  intro n
  change IsLowerFiniteBy _ _
  simpa only [observed_eq, children_eq, population_eq,
    RootIndexed.selectedPopulationWithParameter] using hf n

#print axioms firstN_eq
#print axioms position_eq
#print axioms observed_eq
#print axioms children_eq
#print axioms population_eq
#print axioms minimumPosition_eq
#print axioms fieldLaw_eq
#print axioms zeroInitialMinimumPosition_eq
#print axioms childWeight_eq
#print axioms totalWeight_eq
#print axioms familyBias_eq
#print axioms spineLaw_eq
#print axioms weakTail_iff
#print axioms firstDisplacement_eq
#print axioms admissible_ae
end
end BranchProc.Research.NBranchingRandomWalk
