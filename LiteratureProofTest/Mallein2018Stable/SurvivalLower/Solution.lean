module

public import LiteratureProofTest.Mallein2018Stable.SurvivalLower.Challenge
public import BranchProc.Probability.BranchingRandomWalk.Spine.Barrier.StableLower

/-!
# Source specialization of the general countable-slot lower bound

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.SurvivalLower.solution`: proves the independent
  real-displacement, natural-slot statement from Core's more general theorem.

Mallein, arXiv:1503.03762v2, Lemma 3.4, pp.10–11. This checks the original
increment clock, reflection and original event; it is not a new generic proof.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.SurvivalLower

theorem solution : Statement := by
  unfold Statement
  intro μ hμ hb limit hlimit α B hDOA hStable hcdf htail
  exact BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine.Barrier.eventually_measure_survival_ge_exp_of_critical_scale
    BranchProc.Combinatorics.Branching.realPotential μ hb hDOA hStable hcdf htail

end LiteratureProofTest.Mallein2018Stable.SurvivalLower
