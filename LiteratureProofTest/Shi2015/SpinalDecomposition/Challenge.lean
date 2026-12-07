module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Density.FiniteGeneration
public import BranchProc.Probability.BranchingProcess.Spine.Tree.Observation
public import BranchProc.Probability.BranchingProcess.Spine.StateChain
public import BranchProc.Probability.Process.Markov.Trajectory

public import BranchProc.Probability.BranchingProcess.Spine.Family.Joint

/-!
# Harmonic selected-child support

## Public declarations

* `LiteratureProofTest.Shi2015.SpinalDecomposition.NormalDescendantTrees`: Shi section 4.5, joint independent ordinary descendant-tree laws used in Theorem 4.3.

* `LiteratureProofTest.Shi2015.SpinalDecomposition.NormalTreeLaw`: Shi section 4.5, ordinary off-spine tree law used before (4.12).

* `LiteratureProofTest.Shi2015.SpinalDecomposition.StatePathLaw`: Shi Theorem 4.4(ii), (4.10), complete Doob-chain path law.

* `LiteratureProofTest.Shi2015.SpinalDecomposition.ConditionalAddress`: Shi Theorem 4.4(i), (4.9), conditional spine address.

* `LiteratureProofTest.Shi2015.SpinalDecomposition.Statement`: independent explicit mathematical target.

Zhan Shi, Branching Random Walks, LNM 2151 (2015), Chapter 4, selected-child construction after (4.8), pp.33–34. This statement is separate from the completed production proof.
-/

@[expose] public section
namespace LiteratureProofTest.Shi2015.SpinalDecomposition
open BranchProc.ProbabilityTheory.BranchingProcess.Spine
open BranchProc.MeasureTheory BranchProc.Combinatorics.Branching
open BranchProc BranchProc.ProbabilityTheory
open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory
open scoped _root_.Topology _root_.ENNReal
open BranchProc.ProbabilityTheory.BranchingProcess BranchProc.ProbabilityTheory.BranchingProcess.Spine
open BranchProc.Combinatorics.Branching

def Statement : Prop :=
  ∀ {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsSFiniteKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h) (s : S)
    (hzero : h s ≠ 0) (htop : h s ≠ ∞)
    (harmonic : (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s),
  ∀ᵐ p ∂biasedFamilyChild Q h s,
      ∃ t, p.1 p.2 = some t ∧ h t ≠ 0 ∧ h t ≠ ∞

/-- Shi Theorem 4.4(i), (4.9), conditional spine address. -/
def ConditionalAddress : Prop :=
  ∀ {S ι : Type*} [MeasurableSpace S]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (s : {s // h s ≠ 0 ∧ h s ≠ ∞}) (n : ℕ) (z : Fin n → ι),
  let P := treeKernel Q hh harmonic (some (Sum.inr s));
    P⁻[(fun t => if (t (List.ofFn z)).any Sum.isRight = true then 1 else 0) |
      MeasurableSpace.comap (untypedHistory Subtype.val n) inferInstance] =ᵐ[P]
      fun t => addressWeight h n z (untypedHistory Subtype.val n t) /
        totalWeight h n (untypedHistory Subtype.val n t)

/-- Shi Theorem 4.4(ii), (4.10), complete Doob-chain path law. -/
def StatePathLaw : Prop :=
  ∀ {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (d s : {s // h s ≠ 0 ∧ h s ≠ ∞}),
  letI := eligibleStateKernel_isMarkovKernel Q hh harmonic;
    (treeKernel Q hh harmonic (some (Sum.inr s))).map (statePath d) =
      Kernel.traj (X := fun _ => {s // h s ≠ 0 ∧ h s ≠ ∞})
        (Kernel.historyKernel (eligibleStateKernel Q hh)) 0 (fun _ => s)

/-- Shi section 4.5, ordinary off-spine tree law used before (4.12). -/
def NormalTreeLaw : Prop :=
  ∀ {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s) (s : Option S),
  treeKernel Q hh harmonic (s.map Sum.inl) =
      (State.treeKernel Q s).map (fun t u => (t u).map Sum.inl)

/-- Shi section 4.5, joint independent ordinary descendant-tree laws used in Theorem 4.3. -/
def NormalDescendantTrees : Prop :=
  ∀ {S ι : Type*} [MeasurableSpace S] [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] {Root J : Type*}
    (Q : Kernel S (Step ι S)) [IsMarkovKernel Q]
    {h : S → ℝ≥0∞} (hh : Measurable h)
    (harmonic : ∀ s, h s ≠ 0 → h s ≠ ∞ →
      (∫⁻ ξ, ∑' i, (ξ i).elim 0 h ∂Q s) = h s)
    (a : ℕ)
    (history : Π k : Finset.Iic a,
      (Root × (Fin k.1 → ι)) → Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}))
    (roots : J → Root × (Fin a → ι)) (hinj : Function.Injective roots)
    (states : J → Option S)
    (hstates : ∀ j, history ⟨a, by simp⟩ (roots j) = (states j).map Sum.inl),
  letI := reproductionKernel_isMarkovKernel Q hh harmonic;
    ((Kernel.traj
      (X := fun n : ℕ => (Root × (Fin n → ι)) →
        Option (S ⊕ {s // h s ≠ 0 ∧ h s ≠ ∞}))
      (State.generationHistoryKernel (reproductionKernel Q h)) a history).map
      (fun x j (u : List ι) =>
        (x (a + u.length) ((roots j).1, Fin.append (roots j).2 u.get)).map
          (Sum.elim id Subtype.val))) =
      Measure.infinitePi (fun j => State.treeKernel Q (states j))

end LiteratureProofTest.Shi2015.SpinalDecomposition
