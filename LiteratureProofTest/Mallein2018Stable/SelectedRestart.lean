/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import LiteratureProofTest.Mallein2018Stable.SelectedLower
public import BranchProc.Probability.Process.HittingTime.Declarations

/-!
# The actual first restart cycle and its true failure event

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.SelectedRestart.crossingEvent` and
  `.measurableSet_crossingEvent`: strict whole-slice crossing is observable
  at its own generation.
* `.crossingTime` and `.crossingTime_isStoppingTime`: the existing first
  declaration construction gives the first actual crossing time.
* `.failure_eq_noCrossing`: {H<tau} is exactly the previously estimated
  full-path no-crossing event, including the terminal generation H.
* `.boundedTime`, `.boundedTime_coe`, `.boundedTime_le`,
  `.boundedTime_isStoppingTime`, `.boundedTime_pos`: the actual first-cycle
  duration is min(tau,H), a positive bounded natural stopping time when N,H>0.
* `.crossing_at_boundedTime_of_le`: success holds also when tau=H;
  {boundedTime=H} is not the failure event.
* `.boundedTime_measurable`, `.boundedTime_integrable`,
  `.one_le_mean_boundedTime`: its duration is integrable for any finite law
  and has mean at least one for any probability law when N,H>0.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, §4.4 pp.18–19, reflected to left selection. These
statements concern the actual original first cycle. IID successive cycle
marks, reset coupling and the speed comparison are separate obligations.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.SelectedRestart
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open _root_.MeasureTheory

variable (N : ℕ) [LinearOrder (RootIndexed.TreeNode (Fin N) ℕ)]
local instance : DecidableEq (RootIndexed.TreeNode (Fin N) ℕ) := LinearOrder.toDecidableEq

def crossingEvent (j : ℕ) (c : ℝ) : Set (FiniteRootStepField N ℕ ℝ) :=
  {field | ∀ q ∈ RootIndexed.selectedPopulationTotalized N Finset.univ
    (fun _ => 0) id id j field,
    RootIndexed.position (fun _ => 0) id field q.1 q.2 < c*j}

theorem measurableSet_crossingEvent (j : ℕ) (c : ℝ) :
    MeasurableSet[RootIndexed.stepFiltration j] (crossingEvent N j c) := by
  let _ : MeasurableSpace (FiniteRootStepField N ℕ ℝ) :=
    RootIndexed.stepFiltration (Root := Fin N) (α := ℕ) (X := ℝ) j
  have heq : crossingEvent N j c = {field | ∀ q,
      q ∉ RootIndexed.selectedPopulationTotalized N Finset.univ (fun _ => 0) id id j field ∨
      RootIndexed.positionAtGeneration (fun _ => 0) id j q.1 q.2 field < c*j} := by
    ext field
    constructor
    · intro h q
      by_cases hq : q ∈ RootIndexed.selectedPopulationTotalized N Finset.univ
          (fun _ => 0) id id j field
      · right
        have hd := RootIndexed.selectedPopulationTotalized_depth N Finset.univ
          (fun _ => 0) id id j field q hq
        simpa [RootIndexed.positionAtGeneration,hd] using h q hq
      · exact Or.inl hq
    · intro h q hq
      have hd := RootIndexed.selectedPopulationTotalized_depth N Finset.univ
        (fun _ => 0) id id j field q hq
      simpa [RootIndexed.positionAtGeneration,hd] using (h q).resolve_left (not_not.mpr hq)
  rw [heq]
  simp only [Set.ofPred_forall,Set.ofPred_or]
  refine MeasurableSet.iInter fun q => ?_
  have hS := RootIndexed.selectedPopulationTotalized_adapted (α := ℕ) N
    (Finset.univ : Finset (Fin N)) (fun _ => (0 : ℝ)) id measurable_id id measurable_id j
  exact (measurableSet_setOfPred.mpr ((measurable_finset_mem q).comp hS)).compl.union
    (measurableSet_lt (RootIndexed.positionAtGeneration_measurable
      (fun _ : Fin N => (0 : ℝ)) id measurable_id j q.1 q.2) measurable_const)

noncomputable def crossingTime (c : ℝ) : FiniteRootStepField N ℕ ℝ → WithTop ℕ :=
  firstDeclaredSuccess (fun j => crossingEvent N j c)

theorem crossingTime_isStoppingTime (c : ℝ) :
    IsStoppingTime RootIndexed.stepFiltration (crossingTime N c) :=
  firstDeclaredSuccess_isStoppingTime _ _ (fun j => measurableSet_crossingEvent N j c)

theorem failure_eq_noCrossing (H : ℕ) (c : ℝ) :
    {field | (H : WithTop ℕ) < crossingTime N c field} = SelectedLower.noCrossing N H c := by
  ext field
  change ((H : WithTop ℕ) < crossingTime N c field) ↔ _
  rw [← not_le]
  change (¬ firstDeclaredSuccess (fun j => crossingEvent N j c) field ≤ H) ↔ _
  rw [firstDeclaredSuccess_le_iff]
  constructor
  · intro h j hj
    by_contra hn
    push Not at hn
    exact h ⟨j,hj,hn⟩
  · intro h ⟨j,hj,hcross⟩
    obtain ⟨q,hq,hpos⟩ := h j hj
    exact (not_lt_of_ge hpos) (hcross q hq)

noncomputable def boundedTime (H : ℕ) (c : ℝ) (field : FiniteRootStepField N ℕ ℝ) : ℕ :=
  (min (crossingTime N c field) (H : WithTop ℕ)).untop
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))

@[simp] theorem boundedTime_coe (H : ℕ) (c : ℝ) (field : FiniteRootStepField N ℕ ℝ) :
    (boundedTime N H c field : WithTop ℕ) = min (crossingTime N c field) H := by
  exact WithTop.coe_untop _ _

theorem boundedTime_le (H : ℕ) (c : ℝ) (field : FiniteRootStepField N ℕ ℝ) :
    boundedTime N H c field ≤ H := by
  simp only [boundedTime,WithTop.untop_le_iff]
  exact min_le_right _ _

theorem boundedTime_isStoppingTime (H : ℕ) (c : ℝ) :
    IsStoppingTime RootIndexed.stepFiltration
      (fun field => (boundedTime N H c field : WithTop ℕ)) := by
  have heq : (fun field => (boundedTime N H c field : WithTop ℕ)) =
      (fun field => min (crossingTime N c field) (H : WithTop ℕ)) :=
    funext (boundedTime_coe N H c)
  rw [heq]
  exact (crossingTime_isStoppingTime N c).min (isStoppingTime_const _ H)

theorem boundedTime_pos (H : ℕ) (c : ℝ) (hN : 0 < N) (hH : 0 < H)
    (field : FiniteRootStepField N ℕ ℝ) : 0 < boundedTime N H c field := by
  by_contra h
  have hz : boundedTime N H c field=0 := by omega
  have he : min (crossingTime N c field) (H : WithTop ℕ) ≤ 0 := by
    rw [← boundedTime_coe N H c field,hz]
    exact le_rfl
  have hτ : crossingTime N c field ≤ 0 := by
    rcases min_le_iff.mp he with hτ | hm
    · exact hτ
    · have hm' : H ≤ 0 := WithTop.coe_le_coe.mp hm
      omega
  obtain ⟨j,hj,hcross⟩ := (firstDeclaredSuccess_le_iff
    (fun j => crossingEvent N j c) field 0).mp hτ
  have hj0 : j=0 := by omega
  subst j
  have hp := hcross (⟨0,hN⟩,([] : TreeNode ℕ)) (by
    simp [RootIndexed.selectedPopulationTotalized,
      RootIndexed.selectedPopulationTotalizedWithCapacity, RootIndexed.mem_initialPopulation_iff])
  simp [RootIndexed.position_root] at hp

theorem crossing_at_boundedTime_of_le (H : ℕ) (c : ℝ)
    (field : FiniteRootStepField N ℕ ℝ) (hτ : crossingTime N c field ≤ H) :
    field ∈ crossingEvent N (boundedTime N H c field) c := by
  have he : (boundedTime N H c field : WithTop ℕ) = crossingTime N c field := by
    rw [boundedTime_coe N H c field,min_eq_left hτ]
  exact ((firstDeclaredSuccess_eq_iff (fun j => crossingEvent N j c)
    field (boundedTime N H c field)).mp he.symm).1

theorem boundedTime_measurable (H : ℕ) (c : ℝ) : Measurable (boundedTime N H c) := by
  let ℱ := RootIndexed.stepFiltration (Root := Fin N) (α := ℕ) (X := ℝ)
  apply measurable_of_Iic
  intro j
  have h := ℱ.le j _ ((boundedTime_isStoppingTime N H c) j)
  simpa only [Set.preimage,Set.mem_Iic,← WithTop.coe_natCast,
    Nat.cast_id,WithTop.coe_le_coe] using h

theorem boundedTime_integrable (μ : Measure (FiniteRootStepField N ℕ ℝ))
    [IsFiniteMeasure μ] (H : ℕ) (c : ℝ) :
    Integrable (fun field => (boundedTime N H c field : ℝ)) μ := by
  have hm : Measurable (fun field => (boundedTime N H c field : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (boundedTime_measurable N H c)
  apply Integrable.of_bound hm.aestronglyMeasurable (H : ℝ)
  exact Filter.Eventually.of_forall fun field => by
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast boundedTime_le N H c field

theorem one_le_mean_boundedTime (μ : Measure (FiniteRootStepField N ℕ ℝ))
    [IsProbabilityMeasure μ] (H : ℕ) (c : ℝ) (hN : 0 < N) (hH : 0 < H) :
    (1 : ℝ) ≤ ∫ field, (boundedTime N H c field : ℝ) ∂μ := by
  have h := integral_mono_ae (integrable_const (1 : ℝ)) (boundedTime_integrable N μ H c)
    (Filter.Eventually.of_forall fun field => show (1 : ℝ) ≤ boundedTime N H c field by
      exact_mod_cast boundedTime_pos N H c hN hH field)
  simpa using h

#print axioms crossingEvent
#print axioms measurableSet_crossingEvent
#print axioms crossingTime
#print axioms crossingTime_isStoppingTime
#print axioms failure_eq_noCrossing
#print axioms boundedTime
#print axioms boundedTime_coe
#print axioms boundedTime_le
#print axioms boundedTime_isStoppingTime
#print axioms boundedTime_pos
#print axioms crossing_at_boundedTime_of_le
#print axioms boundedTime_measurable
#print axioms boundedTime_integrable
#print axioms one_le_mean_boundedTime
end LiteratureProofTest.Mallein2018Stable.SelectedRestart
