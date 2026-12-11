/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import LiteratureProofTest.Mallein2019CriticalRate.Endpoint.Challenge
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.Restarted.CriticalRateEndpoint

@[expose] public section
open BranchProc BranchProc.Asymptotics BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped Classical Topology ENNReal
namespace LiteratureProofTest.Mallein2019CriticalRate.Endpoint
noncomputable local instance solutionAddressOrder : LinearOrder (RootIndexed.TreeNode ℕ ℕ) :=
  RootIndexed.addressLinearOrder ℕ ℕ
set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem criticalRateLimit : CriticalRateLimit := by
  intro μ hμ hb hne hsuper hcenter hsq hmark b hbpos
  let σ2 := ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ
  have ht := RootIndexed.ae_tendsto_selectedCriticalRate_extrema_of_weightedMarkMoment
    μ hb hcenter hsq b hbpos hne hsuper hmark
  filter_upwards [ht] with ω hω
  obtain ⟨hf,hl,hr⟩ := hω
  have hl' := hl.neg
  have hr' := hr.neg
  have heq : (3*Real.pi^2/(2*b^2))*σ2 = 3*Real.pi^2*σ2/(2*b^2) := by ring
  rw [heq] at hl' hr'
  constructor
  · apply hl'.congr'
    filter_upwards [hf] with n hn
    have hs : (RootIndexed.selectedPopulationTotalizedWithCapacity (criticalRateCapacity b) {0}
      (fun _=>0) id id n ω).Nonempty := Finset.card_pos.mp (hn.symm ▸ criticalRateCapacity_pos b hbpos.le n)
    change -(RootIndexed.selectedCriticalMinimum b ω n/(n:ℝ)^(1/3:ℝ)) =
      (if h : (RootIndexed.selectedPopulationTotalizedWithCapacity (criticalRateCapacity b) {0}
      (fun _=>0) id id n ω).Nonempty then -(RootIndexed.selectedPopulationTotalizedWithCapacity (criticalRateCapacity b) {0}
      (fun _=>0) id id n ω).inf' h (fun p => RootIndexed.position (fun _=>0) id ω p.1 p.2) else 0)/(n:ℝ)^(1/3:ℝ)
    simp only [RootIndexed.selectedCriticalMinimum, hs, dite_eq_left, neg_div]
  · apply hr'.congr'
    filter_upwards [hf] with n hn
    have hs : (RootIndexed.selectedPopulationTotalizedWithCapacity (criticalRateCapacity b) {0}
      (fun _=>0) id id n ω).Nonempty := Finset.card_pos.mp (hn.symm ▸ criticalRateCapacity_pos b hbpos.le n)
    change -(RootIndexed.selectedCriticalMaximum b ω n/(n:ℝ)^(1/3:ℝ)) =
      (if h : (RootIndexed.selectedPopulationTotalizedWithCapacity (criticalRateCapacity b) {0}
      (fun _=>0) id id n ω).Nonempty then -(RootIndexed.selectedPopulationTotalizedWithCapacity (criticalRateCapacity b) {0}
      (fun _=>0) id id n ω).sup' h (fun p => RootIndexed.position (fun _=>0) id ω p.1 p.2) else 0)/(n:ℝ)^(1/3:ℝ)
    simp only [RootIndexed.selectedCriticalMaximum, hs, dite_eq_left, neg_div]

end LiteratureProofTest.Mallein2019CriticalRate.Endpoint

#print axioms LiteratureProofTest.Mallein2019CriticalRate.Endpoint.criticalRateLimit
