module
public import LiteratureProofTest.Mallein2018Stable.RestartCycles.Challenge
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Restart.Speed
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Restart.FailureCost

/-!
# Source specialization of the actual stopped-cycle law and first-moment budget

## Public declarations

* `jointIID`: complete joint marks, without a supplied independence premise.
* `displacementIntegrable`: normalized source law specialized from finite family weight.
* `eventCost`: normalized source law specialized from Core's weaker first-moment estimate.
* `exponentialOneSidedCost`: the primitive normalized source law supplies the subfamily.
* `speedComparison`: the actual coordinate-speed comparison under the first moment.

Mallein, arXiv:1503.03762v2 §4.4, pp.18–19; reflected to left selection.
No uniform stable-scale first-moment improvement is asserted.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.RestartCycles
open BranchProc.Combinatorics.Branching
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed
open _root_.MeasureTheory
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

theorem exponentialOneSidedCost : ExponentialOneSidedCost := by
  intro μ hμ hb hn ho hsuper hslot
  have hfirst : ∀ᵐ ξ ∂μ, survive ξ 0 := by
    have hordered : ∀ᵐ ξ ∂μ, ξ ∈ orderedBySteps realPotential := (ae_mem_iff_measure_eq
      (orderedBySteps_measurable (ι := ℕ) realPotential).nullMeasurableSet).2
        (by simpa using ho)
    have hnonempty : ∀ᵐ ξ ∂μ, ξ ∈ nonemptySupport := (ae_mem_iff_measure_eq nonemptySupport_measurable.nullMeasurableSet).2
      (by simpa using hn)
    filter_upwards [hordered,hnonempty] with ξ hξ hnξ
    obtain ⟨j,hj⟩ := hnξ
    exact (survive_map_iff realPotential ξ 0).mp
      (orderedSteps_survive_of_le (ξ.map realPotential) hξ (Nat.zero_le j)
        ((survive_map_iff realPotential ξ j).mpr hj))
  exact Stopped.exists_eventually_event_integral_mark_pos_le_exp μ (by
    simpa [totalPotentialWeight_real_neg_one] using
      hb.ae_totalPotentialWeight_ne_top realPotential μ) hfirst hslot hsuper

theorem speedComparison : SpeedComparison := by
  intro N hN μ hμ hb hn ho hslot H hH c v hv
  exact Stopped.speed_le_cycle_mean hN μ (by
    simpa [totalPotentialWeight_real_neg_one] using
      hb.ae_totalPotentialWeight_ne_top realPotential μ) hn ho hslot H hH c v ⟨0,hN⟩ hv

end LiteratureProofTest.Mallein2018Stable.RestartCycles
