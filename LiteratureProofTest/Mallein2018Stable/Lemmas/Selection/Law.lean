/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Step.Ordering.Spine

/-!
# Source relative-weight tail after measurable ordering

Internal support `relativeSpinalWeight_tail_integral_sortedPotentialImage`
uses the existing joint displacement/total-weight law identity. It is the
unchanged source-(1.9) transport formerly local to SelectedSpeed, shared by
the two-sided assembly without a parallel proof or another tilt construction.
-/
public section
namespace LiteratureProofTest.Mallein2018Stable.Lemmas.Selection
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

theorem relativeSpinalWeight_tail_integral_sortedPotentialImage
    {E : Type*} [MeasurableSpace E]
    (L : StepLaw ℕ ℕ E) (R : ℝ) :
    (∫⁻ ξ, ∑' i, realizedPotentialWeight realPotential (-1) ξ i *
      (if R < relativeSpinalWeight realPotential (ξ,i) then 1 else 0) ∂L.sortedPotentialImage) =
    ∫⁻ ξ, ∑' i, realizedPotentialWeight L.potential (-1) ξ i *
      (if R < relativeSpinalWeight L.potential (ξ,i) then 1 else 0) ∂L.raw := by
  let f : ℝ × ℝ≥0∞ → ℝ≥0∞ := fun p => if R < Real.log p.2.toReal+p.1 then 1 else 0
  have hf : Measurable f := measurable_const.ite
    (measurableSet_lt measurable_const
      ((ENNReal.measurable_toReal.comp measurable_snd).log.add measurable_fst)) measurable_const
  have he := congrArg (fun ν : Measure (ℝ × ℝ≥0∞) => ∫⁻ p, f p ∂ν)
    (L.tiltedMarkedPotentialLaw_totalWeight_sortedPotentialImage (-1))
  rw [lintegral_tiltedMarkedPotentialLaw
    (mark := fun p : Step ℕ ℝ × ℕ => totalPotentialWeight realPotential (-1) p.1)
    realPotential (-1) L.sortedPotentialImage
    ((totalPotentialWeight_measurable realPotential (-1)).comp measurable_fst) hf,
    lintegral_tiltedMarkedPotentialLaw
    (mark := fun p : Step ℕ E × ℕ => totalPotentialWeight L.potential (-1) p.1)
    L.potential (-1) L.raw
    ((totalPotentialWeight_measurable L.potential (-1)).comp measurable_fst) hf] at he
  simpa only [f,relativeSpinalWeight,logTotalPotentialWeight] using he

end LiteratureProofTest.Mallein2018Stable.Lemmas.Selection
