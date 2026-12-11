/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import LiteratureProofTest.Mallein2019CriticalRate.Profile.Challenge
public import BranchProc.Probability.BranchingRandomWalk.Coupling.TerminalEndpoint

@[expose] public section
open BranchProc BranchProc.Asymptotics BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
open scoped Classical Topology ENNReal
namespace LiteratureProofTest.Mallein2019CriticalRate.Profile
noncomputable local instance solutionAddressOrder : LinearOrder (RootIndexed.TreeNode ℕ ℕ) :=
  RootIndexed.addressLinearOrder ℕ ℕ
set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem repairedProfileLimit : RepairedProfileLimit := by
  intro μ hμ hb hne hsuper hcenter hsq hmark h hpos hbound
  let σ2 := ∫ x, x^2 ∂tiltedPotentialLaw realPotential (-1) μ
  let a := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
  let φ := fun n k : ℕ => ⌊Real.exp (a n*h (Set.projIcc 0 1 zero_le_one ((k:ℝ)/n)))⌋₊
  let roots := fun n : ℕ => Finset.range ⌊Real.exp (a n*h 0)⌋₊
  let g := h 0 - (Real.pi^2/2*σ2) *
      (∫ s in (0:ℝ)..1, h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))
  have ht := RootIndexed.CausalPopulation.ae_tendsto_selected_extrema_of_cubic_little_o_of_weightedMarkMoment
    μ hb hcenter hsq h hpos hne hsuper hbound hmark
  filter_upwards [ht] with ω hω
  let S := fun n : ℕ => RootIndexed.selectedPopulationTotalizedWithCapacity (φ n) (roots n)
    (fun _=>0) id id n ω
  let v := fun p : RootIndexed.TreeNode ℕ ℕ => RootIndexed.position (fun _=>0) id ω p.1 p.2
  obtain ⟨_,hl,hr⟩ := hω
  have hl' := hl.neg
  have hr' := hr.neg
  have heq : -(-h 0+(Real.pi^2/2*σ2) *
      (∫ s in (0:ℝ)..1, h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))) = g := by
    dsimp [g]; ring
  have heq' : -(-h 0+(Real.pi^2/2*σ2) *
      (∫ s in (0:ℝ)..1, h (Set.projIcc 0 1 zero_le_one s)^(-(2:ℝ)))+h 1) = g-h 1 := by
    dsimp [g]; ring
  rw [heq] at hl'
  rw [heq'] at hr'
  constructor
  · apply hl'.congr
    intro n
    change -((if hs : (S n).Nonempty then (S n).inf' hs v else 0)/a n) =
      (if hs : (S n).Nonempty then -(S n).inf' hs v else 0)/a n
    by_cases hn : (S n).Nonempty <;> simp [hn,neg_div]
  · apply hr'.congr
    intro n
    change -((if hs : (S n).Nonempty then (S n).sup' hs v else 0)/a n) =
      (if hs : (S n).Nonempty then -(S n).sup' hs v else 0)/a n
    by_cases hn : (S n).Nonempty <;> simp [hn,neg_div]

end LiteratureProofTest.Mallein2019CriticalRate.Profile

#print axioms LiteratureProofTest.Mallein2019CriticalRate.Profile.repairedProfileLimit
