module
import BranchProc.Probability.BranchingProcess.Spine.Tree.Normal
import BranchProc.Probability.BranchingProcess.Spine.Tree.Normal
import BranchProc.Probability.BranchingProcess.Spine.Tree.PathLaw
import BranchProc.Probability.BranchingProcess.Spine.Tree.Density.Conditional

public import LiteratureProofTest.Shi2015.SpinalDecomposition.Challenge
import BranchProc.Probability.BranchingProcess.Spine.Family.Marginals

/-!
# Harmonic selected-child support from Core

## Public declarations

* `LiteratureProofTest.Shi2015.SpinalDecomposition.NormalDescendantTrees_solution`: Shi section 4.5, joint independent ordinary descendant-tree laws used in Theorem 4.3.

* `LiteratureProofTest.Shi2015.SpinalDecomposition.NormalTreeLaw_solution`: Shi section 4.5, ordinary off-spine tree law used before (4.12).

* `LiteratureProofTest.Shi2015.SpinalDecomposition.StatePathLaw_solution`: Shi Theorem 4.4(ii), (4.10), complete Doob-chain path law.

* `LiteratureProofTest.Shi2015.SpinalDecomposition.ConditionalAddress_solution`: Shi Theorem 4.4(i), (4.9), conditional spine address.

* `LiteratureProofTest.Shi2015.SpinalDecomposition.solution`: proves the explicit source target using the production result.

Zhan Shi, Branching Random Walks, LNM 2151 (2015), Chapter 4, selected-child construction after (4.8), pp.33–34. No mathematical proof is duplicated.
-/
@[expose] public section
namespace LiteratureProofTest.Shi2015.SpinalDecomposition
open BranchProc.ProbabilityTheory.BranchingProcess.Spine
open BranchProc.MeasureTheory BranchProc.Combinatorics.Branching
open BranchProc BranchProc.ProbabilityTheory
open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.Topology _root_.ENNReal
open BranchProc.ProbabilityTheory.BranchingProcess BranchProc.ProbabilityTheory.BranchingProcess.Spine
open BranchProc.Combinatorics.Branching BranchProc.MeasureTheory

theorem solution : Statement := by
  unfold Statement
  intro S ι mS mι countι singles Q hQ h hh s hzero htop harmonic
  apply ae_biasedFamilyChild_eligible Q hh s
  have hm : Measurable (fun ξ : Step ι S => ∑' i, (ξ i).elim 0 h) :=
    Measurable.tsum (fun i => (measurable_option_elim 0 hh).comp (measurable_pi_apply i))
  exact (ae_lt_top hm (harmonic.trans_ne htop)).mono (fun _ hξ => hξ.ne)

/-- Shi Theorem 4.4(i), (4.9), conditional spine address. -/
theorem ConditionalAddress_solution : ConditionalAddress := by
  unfold ConditionalAddress
  exact BranchProc.ProbabilityTheory.BranchingProcess.Spine.condLExp_treeKernel_fixedAddress

/-- Shi Theorem 4.4(ii), (4.10), complete Doob-chain path law. -/
theorem StatePathLaw_solution : StatePathLaw := by
  unfold StatePathLaw
  exact BranchProc.ProbabilityTheory.BranchingProcess.Spine.treeKernel_statePath

/-- Shi section 4.5, ordinary off-spine tree law used before (4.12). -/
theorem NormalTreeLaw_solution : NormalTreeLaw := by
  unfold NormalTreeLaw
  exact BranchProc.ProbabilityTheory.BranchingProcess.Spine.treeKernel_normal

/-- Shi section 4.5, joint independent ordinary descendant-tree laws used in Theorem 4.3. -/
theorem NormalDescendantTrees_solution : NormalDescendantTrees := by
  unfold NormalDescendantTrees
  exact BranchProc.ProbabilityTheory.BranchingProcess.Spine.traj_normalDescendantTrees

end LiteratureProofTest.Shi2015.SpinalDecomposition
