module
import BranchProc.Probability.BranchingProcess.Spine.StoppingLine.Martingale

public import LiteratureProofTest.BigginsKyprianou2004.LineMass.Challenge
import BranchProc.Probability.BranchingProcess.Spine.StoppingLine.ManyToOne

/-!
# Expected harmonic line mass equals spine entrance probability from Core

## Public declarations

* `LiteratureProofTest.BigginsKyprianou2004.LineMass.FrozenMartingale_solution`: Biggins-Kyprianou Lemma 14.3, harmonic frozen line-mass martingale with explicit generation observability.

* `LiteratureProofTest.BigginsKyprianou2004.LineMass.solution`: proves the explicit source target using the production result.

J. D. Biggins and A. E. Kyprianou, Measure change in multitype branching (2004), Lemma 14.1, pp.577–578, DOI 10.1239/aap/1086957585. No mathematical proof is duplicated.
-/
@[expose] public section
namespace LiteratureProofTest.BigginsKyprianou2004.LineMass
open BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine (truncatedMass)
open BranchProc BranchProc.ProbabilityTheory
open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.Topology _root_.ENNReal
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess BranchProc.ProbabilityTheory.BranchingProcess.Spine
open BranchProc.ProbabilityTheory.BranchingProcess.Spine.LocalBias.StoppingLine (mass spineHit)

theorem solution : Statement := by
  unfold Statement
  intro S ι mS mι countι singles Q hQ h hh harmonic s L hL hsimple
  exact BranchProc.ProbabilityTheory.BranchingProcess.Spine.StoppingLine.lintegral_mass_eq Q hh harmonic s hL hsimple

/-- Biggins-Kyprianou Lemma 14.3, harmonic frozen line-mass martingale with explicit generation observability. -/
theorem FrozenMartingale_solution : FrozenMartingale := by
  unfold FrozenMartingale
  exact BranchProc.ProbabilityTheory.BranchingProcess.Spine.StoppingLine.martingale_truncatedMass

end LiteratureProofTest.BigginsKyprianou2004.LineMass
