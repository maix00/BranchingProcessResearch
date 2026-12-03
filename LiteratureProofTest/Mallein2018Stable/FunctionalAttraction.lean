/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.RandomWalk.FunctionalLimit.Stable.PathLaw.FromIncrementLaw

/-!
# Stable functional limit in Mallein Theorem 2.4

## Public declarations

- `LiteratureProofTest.Mallein2018Stable.FunctionalAttraction.exists_stablePathLimit_of_stableDomain`:
  for uncentered attraction to any stable μ, including α=1 and α=2,
  constructs the unit-interval stable path law and the full functional
  limit at the original norming, without supplied tightness or moments.

This is a source-assumption regression for
Mallein, *N-branching random walk with α-stable spine*, arXiv:1503.03762v2,
Theorem 2.4, p. 5. It calls the library theorem and is not a separate proof
of Prokhorov's result. General index-one drift is covered without sine centering;
the Gaussian endpoint requires no finite increment variance. The raw normalizer is not
silently set equal to the printed (1.6)–(1.7) normalizer.
-/

@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.FunctionalAttraction
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology

/-- The stable range of v2 Theorem 2.4, retaining the original increment
law, stable limit and raw normalization. -/
theorem exists_stablePathLimit_of_stableDomain
    {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) :
    ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
      IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
      TendstoInDistribution (RandomWalk.normalizedStepCadlagPathIcc B)
        atTop (id : CadlagPath unitInterval ℝ → CadlagPath unitInterval ℝ)
        (fun _ => iidSequenceLaw ν) (P : Measure _) :=
  exists_stableClockProcessLaw_of_stableDomain hDOA hStable

-- Explicitly exercise index one without zero sine or zero location.
example {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {B : ℕ → ℝ} (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    (hStable : IsAlphaStable 1 μ) :
    ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
      IsStableClockProcessLaw 1 μ unitInterval.clock (P : Measure _) ∧
      TendstoInDistribution (RandomWalk.normalizedStepCadlagPathIcc B)
        atTop (id : CadlagPath unitInterval ℝ → CadlagPath unitInterval ℝ)
        (fun _ => iidSequenceLaw ν) (P : Measure _) :=
  exists_stablePathLimit_of_stableDomain hDOA hStable

-- The Gaussian endpoint does not assume a finite second increment moment.
example {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {B : ℕ → ℝ} (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    (hStable : IsAlphaStable 2 μ) :
    ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
      IsStableClockProcessLaw 2 μ unitInterval.clock (P : Measure _) ∧
      TendstoInDistribution (RandomWalk.normalizedStepCadlagPathIcc B)
        atTop (id : CadlagPath unitInterval ℝ → CadlagPath unitInterval ℝ)
        (fun _ => iidSequenceLaw ν) (P : Measure _) :=
  exists_stablePathLimit_of_stableDomain hDOA hStable

end LiteratureProofTest.Mallein2018Stable.FunctionalAttraction

#print axioms LiteratureProofTest.Mallein2018Stable.FunctionalAttraction.exists_stablePathLimit_of_stableDomain
