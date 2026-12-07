module
public import LiteratureProofTest.Mallein2018Stable.RestartCycles.Challenge
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Restart.Speed

/-!
# Source specialization of the actual stopped-cycle law and first-moment budget

## Public declarations

* `jointIID`: complete joint marks, without a supplied independence premise.
* `displacementIntegrable`: normalized source law specialized from finite family weight.
* `eventCost`: normalized source law specialized from Core's weaker first-moment estimate.
* `speedComparison`: the actual coordinate-speed comparison under the first moment.

Mallein, arXiv:1503.03762v2 §4.4, pp.18–19; reflected to left selection.
No uniform stable-scale first-moment improvement is asserted.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.RestartCycles
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Restart

theorem jointIID : JointIID := by
  intro N hN H c μ hμ
  exact ⟨Stopped.marks_independent hN H c μ, Stopped.mark_identDistrib hN H c μ⟩

theorem displacementIntegrable : DisplacementIntegrable := by
  intro N hN μ hμ hb hn ho hslot H c
  exact Stopped.displacement_integrable hN μ (by
    simpa [totalPotentialWeight_real_neg_one] using
      hb.ae_totalPotentialWeight_ne_top realPotential μ) hn ho hslot H c

theorem eventCost : EventCost := by
  intro N hN μ hμ hb hn ho hslot H c b A
  exact Stopped.event_integral_abs_displacement_le hN μ (by
    simpa [totalPotentialWeight_real_neg_one] using
      hb.ae_totalPotentialWeight_ne_top realPotential μ) hn ho hslot H c b A

theorem speedComparison : SpeedComparison := by
  intro N hN μ hμ hb hn ho hslot H hH c v hv
  exact Stopped.speed_le_cycle_mean hN μ (by
    simpa [totalPotentialWeight_real_neg_one] using
      hb.ae_totalPotentialWeight_ne_top realPotential μ) hn ho hslot H hH c v ⟨0,hN⟩ hv

end LiteratureProofTest.Mallein2018Stable.RestartCycles
