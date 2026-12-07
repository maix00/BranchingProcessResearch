module
public import LiteratureProofTest.Mallein2018Stable.Speed.Challenge
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Stable.Speed

/-!
# Core specialization of the original-clock first-moment stable-speed target

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.Speed.rawClockSpeed`: verifies the
  independently stated target against the general countable-slot Core theorem.

Mallein, arXiv:1503.03762v2 Theorem 1.1 and §4, with the explicitly documented
one-sided first-moment strengthening and original-increment clock. This
specialization is separate from the retained independent source proof route.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.Speed

theorem rawClockSpeed : RawClockSpeed := by
  intro ι E hι hE L hμ hb hne hsuper hfirst limit hlimit α B hDOA hStable hcdf htail horder
  exact BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Stable.exists_speeds_with_rawClock_limit
    L hb hne hsuper hfirst hDOA hStable hcdf htail horder

end LiteratureProofTest.Mallein2018Stable.Speed
