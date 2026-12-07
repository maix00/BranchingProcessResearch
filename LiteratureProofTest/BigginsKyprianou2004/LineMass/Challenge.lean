module
public import Mathlib.Probability.Martingale.Basic

public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Mass
public import BranchProc.Probability.BranchingProcess.Spine.LocalBias.StoppingLine.Observation
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Construction

/-!
# Expected harmonic line mass equals spine entrance probability

## Public declarations

* `LiteratureProofTest.BigginsKyprianou2004.LineMass.FrozenMartingale`: Biggins-Kyprianou Lemma 14.3, harmonic frozen line-mass martingale with explicit generation observability.

* `LiteratureProofTest.BigginsKyprianou2004.LineMass.Statement`: independent explicit mathematical target.

J. D. Biggins and A. E. Kyprianou, Measure change in multitype branching (2004), Lemma 14.1, pp.577–578, DOI 10.1239/aap/1086957585. This statement is separate from the completed production proof.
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

def Statement : Prop :=
  ∀ {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hsimple : ∀ u : List ι,
      MeasurableSet[State.treeFiltration u.length] {t | ((), u) ∈ L t}),
  (∫⁻ t, mass (LocalBias.ofWeight h) L t ∂State.treeKernel Q (some s.1)) =
      (treeKernel Q hh harmonic (some (Sum.inr s))) (spineHit (bias := LocalBias.ofWeight h) L)

/-- Biggins-Kyprianou Lemma 14.3, harmonic frozen line-mass martingale with explicit generation observability. -/
def FrozenMartingale : Prop :=
  ∀ {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ → (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞})
    {L : (List ι → Option S) → Set (Unit × List ι)}
    (hL : Tree.IsRandomLine L)
    (hs : ∀ u : Unit × List ι,
      MeasurableSet[State.treeFiltration u.2.length] {t | u ∈ L t}),
  Martingale (truncatedMass (LocalBias.ofWeight h) L) (State.treeFiltration (ι := ι))
      (State.treeKernel Q (some s.1))

end LiteratureProofTest.BigginsKyprianou2004.LineMass
