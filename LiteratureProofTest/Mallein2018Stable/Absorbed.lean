/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import LiteratureProofTest.Mallein2018Stable.GrowthContinuation
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Causal.Path.Window
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.Selected.RootIndexed
public import BranchProc.Probability.BranchingRandomWalk.Genealogy.RootIndexed.Law.IndependentEventCount
import LiteratureProofTest.Mallein2018Stable.Lemmas.Selection.Absorbed

/-!
# The source absorbed population and independent-root growth amplification

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.Absorbed.population` specializes the
  existing guarded position-window process to N roots at zero and a strict
  linear boundary, with anchor zero at every time; it defines no new law.
* `LiteratureProofTest.Mallein2018Stable.Absorbed.population_zero` identifies the initial roots.
* `LiteratureProofTest.Mallein2018Stable.Absorbed.position_lt_of_mem` gives the strict boundary at positive times.
* `LiteratureProofTest.Mallein2018Stable.Absorbed.population_finiteSlices`:
  the existing construction is finite for every presampled field.
* `LiteratureProofTest.Mallein2018Stable.Absorbed.exists_capacity_failure_bound`:
  survival/fresh-growth success from any one of N independent original roots
  forces more than N particles in this actual absorbed population. Its
  terminal non-overflow probability is at most exp(-N*p*rho_m).

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.8 p.18. The infinite-weight guard is removed
almost surely using only the original finite-weight hypothesis. No parallel
population recursion, root law or independent-trial infrastructure is added.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.Absorbed
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Spine
open BranchProc.ProbabilityTheory.Process.Path
open _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def population {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (N : ℕ) (c : ℝ) :=
  RootIndexed.CausalPopulation.ofRestartedRealPositionSets
    (fun _ : Fin N => (0 : ℝ)) φ φ.measurable_toFun
    (RootIndexed.initialPopulation (α := ℕ) (Finset.univ : Finset (Fin N)))
    (by simp [RootIndexed.mem_initialPopulation_iff]) 0
    (fun k => if k=0 then Set.Iic 0 else Set.Iio (c*k))
    (by
      intro k
      split_ifs
      · exact measurableSet_Iic
      · exact measurableSet_Iio)
    (fun k => c*k) (by
      intro k x hx
      by_cases hk : k=0
      · simpa [hk] using hx
      · exact (show x < c*k by simpa [hk] using hx).le)

theorem population_finiteSlices {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (N : ℕ) (c : ℝ) : (population φ N c).FiniteSlices := by
  unfold population
  apply RootIndexed.CausalPopulation.ofRestartedRealPositionSets_finiteSlices

@[simp] theorem population_zero {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (N : ℕ) (c : ℝ) (field : FiniteRootStepField N ℕ E) :
    population φ N c 0 field =
      (↑(RootIndexed.initialPopulation (α := ℕ) (Finset.univ : Finset (Fin N))) :
        Set (RootIndexed.TreeNode (Fin N) ℕ)) := rfl

theorem position_lt_of_mem {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (N : ℕ) (c : ℝ) (field : FiniteRootStepField N ℕ E)
    {n : ℕ} (hn : 0 < n) {p : RootIndexed.TreeNode (Fin N) ℕ}
    (hp : p ∈ population φ N c n field) :
    RootIndexed.position (fun _ : Fin N => 0) φ field p.1 p.2 < c*n := by
  have hdepth := (population φ N c).depth n field p hp
  cases n with
  | zero => omega
  | succ k =>
    unfold population at hp
    have hw := RootIndexed.CausalPopulation.mem_ofRestartedRealPositionSets_window
      (fun _ : Fin N => 0) φ φ.measurable_toFun _ _ 0 _ _ _ _ hp
    simpa [RootIndexed.relativePositionAtGeneration,restartAnchor,
      RootIndexed.positionAtGeneration,hdepth,RootIndexed.position_root] using hw

private theorem family_subset_population {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (N H : ℕ) (c : ℝ) (field : FiniteRootStepField N ℕ E)
    (r : Fin N) (F : Finset (TreeNode ℕ))
    (hF : ∀ w ∈ F, w.length=H ∧ surviveAlong (field r) [] w ∧
      ∀ k : Fin (H+1), pathHistory φ H 0 (field r) w k ∈
        (if k.val=0 then Set.Iic 0 else Set.Iio (c*k)))
    (hweight : ∀ v, totalPotentialWeight φ (-1) (field r v) ≠ ∞) :
    (↑(F.image fun w => (r,w)) : Set (RootIndexed.TreeNode (Fin N) ℕ)) ⊆
      population φ N c H field := by
  classical
  intro p hp
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hlen,hs,hwindow⟩ := hF w hw
  apply RootIndexed.CausalPopulation.mem_ofRestartedRealPositionSets_of_path
    (fun _ : Fin N => 0) φ φ.measurable_toFun
    (RootIndexed.initialPopulation (α := ℕ) Finset.univ)
    (by simp [RootIndexed.mem_initialPopulation_iff]) 0 H
    (fun k => if k=0 then Set.Iic 0 else Set.Iio (c*k)) _ (fun k => c*k) _
    field r w hlen (by simp [RootIndexed.mem_initialPopulation_iff]) hs (fun v _ => hweight v)
  intro k hk
  have h := hwindow ⟨k,by omega⟩
  have htake : (w.take k).length=k := by simp [List.length_take,hlen,Nat.min_eq_left hk]
  simpa [RootIndexed.relativePositionAtGeneration,restartAnchor,
    RootIndexed.positionAtGeneration,RootIndexed.position,RootIndexed.displace,
    pathHistory,Spine.pathPotential,htake] using h

theorem exists_capacity_failure_bound {E : Type*} [MeasurableSpace E]
    (φ : Potential E) (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hweight : ∀ᵐ ξ ∂μ, totalPotentialWeight φ (-1) ξ ≠ ∞)
    (hne : μ nonemptySupport=1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ) :
    ∃ M : ℕ, ∃ γ p : ℝ, 0 < γ ∧ 0 < p ∧ ∀ᶠ N : ℕ in atTop,
      let q := ⌊γ*Real.log (N : ℝ)⌋₊
      ∀ (m : ℕ) (ν ε : ℝ), 0 < ν → 0 < ε → (M : ℝ)*q < ε*ν*m →
        finiteRootStepFieldLaw μ N {field |
          (population φ N ((1+2*ε)*ν) (m+q) field).encard ≤ N} ≤
          ENNReal.ofReal (Real.exp (-(N : ℝ)*p*
            (offspringFieldLaw μ (hasPathHistoryIn φ m 0
              {path | ∀ j : Fin (m+1), path j ≤ (1+ε)*ν*j})).toReal)) := by
  classical
  obtain ⟨M,S,hS,hcap,γ,p,hγ,hp,hbound⟩ :=
    GrowthContinuation.exists_survival_growth_probability φ μ hne hsuper
  refine ⟨M,γ,p,hγ,hp,?_⟩
  filter_upwards [hbound] with N hN
  dsimp only
  intro m ν ε hν hε hbudget
  let q := ⌊γ*Real.log (N : ℝ)⌋₊
  let trial := GrowthContinuation.hasSurvivingGrowth φ S m q N ν ε
  have hE : MeasurableSet trial := GrowthContinuation.measurableSet_hasSurvivingGrowth φ S hS m q N ν ε
  let rho := offspringFieldLaw μ (hasPathHistoryIn φ m 0
    {path | ∀ j : Fin (m+1), path j ≤ (1+ε)*ν*j})
  have hprob : rho.toReal*p ≤ (offspringFieldLaw μ trial).toReal := by
    have he := hN m ν ε hν hε hbudget
    have hh := ENNReal.toReal_mono (measure_ne_top _ _) he
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le] using hh
  have hppos : 0 ≤ rho.toReal*p := mul_nonneg ENNReal.toReal_nonneg hp.le
  have hpone : rho.toReal*p ≤ 1 := hprob.trans (show (offspringFieldLaw μ).real trial ≤ 1 from measureReal_le_one)
  let good := {ξ : Step ℕ E | totalPotentialWeight φ (-1) ξ ≠ ∞}
  have hgood : MeasurableSet good := (measurableSet_eq_fun
    (totalPotentialWeight_measurable φ (-1)) measurable_const).compl
  have hμ : μ good=1 := by
    simpa using (ae_mem_iff_measure_eq hgood.nullMeasurableSet).mp hweight
  have hall := RootIndexed.stepFieldLaw_ae_all_of_measure_one (Root := Fin N) hgood μ hμ
  have hinc : ∀ᵐ field ∂finiteRootStepFieldLaw μ N,
      (population φ N ((1+2*ε)*ν) (m+q) field).encard ≤ N →
        ∀ r : Fin N, field r ∉ trial := by
    filter_upwards [hall] with field hw
    intro hsmall r hr
    obtain ⟨F,hcard,hF⟩ := Lemmas.Selection.finite_growth_family φ S hν hε hr
    have hsub := family_subset_population φ N (m+q) ((1+2*ε)*ν) field r F hF (hw r)
    have henc := Set.encard_mono hsub
    have hcard' : (F.image fun w => (r,w)).card ≤ N := by
      exact_mod_cast (show ((F.image fun w => (r,w)).card : ℕ∞) ≤ N by simpa only [Set.encard_coe_eq_coe_finsetCard] using henc.trans hsmall)
    have hinj : Function.Injective (fun w : TreeNode ℕ => (r,w)) := fun _ _ h => (Prod.mk.inj h).2
    rw [Finset.card_image_of_injective _ hinj] at hcard'
    exact (not_le_of_gt hcard) hcard'
  refine (measure_mono_ae
    (s := {field | (population φ N ((1+2*ε)*ν) (m+q) field).encard ≤ N})
    (t := {field | ∀ r : Fin N, field r ∉ trial}) hinc).trans ?_
  have he := RootIndexed.measure_finiteRootEventAvoidance_le_exp μ trial hE N (rho.toReal*p) hppos hpone hprob
  simpa only [mul_assoc,mul_comm,mul_left_comm,rho] using he

#print axioms population
#print axioms population_finiteSlices
#print axioms population_zero
#print axioms position_lt_of_mem
#print axioms exists_capacity_failure_bound
end LiteratureProofTest.Mallein2018Stable.Absorbed
