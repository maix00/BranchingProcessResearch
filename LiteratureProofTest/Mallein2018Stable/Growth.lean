/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Population.Processes.StepSelection.SelectedPath
public import BranchProc.Combinatorics.BranchingWalk.Basic.Position.DisplacementMap
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.FiniteSlot.NormalizedGrowth
public import BranchProc.Probability.BranchingRandomWalk.Step.Selection.BoundedSplit
public import BranchProc.Probability.MeasureTheory.Convergence.PositiveTail
public import BranchProc.Analysis.Asymptotics.Scale.Block.Length
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The bounded growth subfamily in the source lower-speed proof

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.Growth.exists_bounded_supercritical_growth`:
  nonempty supercritical offspring admit a measurable selector S with at most
  two children and every selected edge potential at most M, with mean rho>1.
  Every retained generation-n path has potential at most M*n.
  At q_N=floor(gamma log N), its actual population exceeds N with a fixed
  positive probability eventually. Overflow is success, not a capped trial.
* `LiteratureProofTest.Mallein2018Stable.Growth.exists_growth_deadline_and_margin`:
  sufficiently large fixed lambda reserves both survival and logarithmic
  growth within the exact deadline, with strict vertical slack at each
  growth generation. Only divergence of the clock is used.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, Lemma 4.8 p.18. The homogeneous edge-truncated
subfamily is a genuine Galton--Watson process contained in the line-killed
BRW. Bounded offspring allow the existing normalized population convergence;
no extra raw count moment is needed. This is the growth input, not yet the
survival/growth concatenation, finite-capacity comparison or lower speed.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.Growth
open BranchProc BranchProc.ProbabilityTheory
open BranchProc.Combinatorics.Branching BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingProcess
open BranchProc.ProbabilityTheory.BranchingRandomWalk
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection.Frontier.AsymptoticSpeed.SelectedPath.GrowthTrial.FiniteSlot
open _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

theorem exists_bounded_supercritical_growth
    {E : Type*} [MeasurableSpace E] (φ : Potential E)
    (μ : Measure (Step ℕ E)) [IsProbabilityMeasure μ]
    (hne : μ nonemptySupport=1)
    (hsuper : (1 : ℝ≥0∞) < ∫⁻ ξ, (ξ.childCount : ℝ≥0∞) ∂μ) :
    ∃ M : ℕ, ∃ S : Step.FiniteSelection ℕ E, ∃ hS : Measurable S.select,
      S.IsBoundedBy 2 ∧ (∀ ξ i, i ∈ S ξ → ξ.potentialValue' φ i ≤ M) ∧
      (∀ ω n u, u ∈ Selection.Stepwise.population S n ω →
        displaceWith φ ω [] u ≤ (M : ℝ)*n) ∧
      let ρ := finiteSlotOffspringMeanReal
        (Selection.Stepwise.binaryOffspringLaw (⟨μ, inferInstance⟩ : ProbabilityMeasure _) S hS)
      1 < ρ ∧ ∃ γ p : ℝ, 0 < γ ∧ 0 < p ∧ ∀ᶠ N : ℕ in atTop,
        p ≤ (offspringFieldLaw μ).real
          {ω | (N : ℝ) < finiteSlotPopulationSizeReal S ω ⌊γ*Real.log (N : ℝ)⌋₊} := by
  classical
  let ν : ProbabilityMeasure (Step ℕ E) := ⟨μ,inferInstance⟩
  let R : Step.FiniteSelection ℕ E := Step.FiniteSelection.firstNBySlotOrder 2
  have hR : Measurable R.select := by
    simpa [R] using (Step.FiniteSelection.firstTwoBySlotOrder_measurable (α := ℕ) (X := E))
  have hcapR : R.IsBoundedBy 2 := Step.FiniteSelection.firstNBySlotOrder_isBoundedBy 2
  have hneR : ∀ᵐ ξ ∂μ, (R ξ).Nonempty := by
    filter_upwards [OffspringConfigurationLaw.hasAtLeastOneChild_ae ν hne] with ξ hξ
    exact Step.FiniteSelection.firstNBySlotOrder_nonempty_of_support_nonempty (by norm_num) ξ hξ
  have hsplit : 0 < μ {ξ | 2 ≤ (R ξ).card} := by
    refine lt_of_lt_of_le (Offspring.measure_pos_childCount_ge_two_of_expectedChildCount_gt_one μ hsuper)
      (measure_mono ?_)
    intro ξ hξ
    have hh : (2 : ℕ∞) ≤ ξ.childCount := hξ
    exact le_of_eq (Step.FiniteSelection.card_firstNBySlotOrder_eq_of_le_childCount 2 ξ hh).symm
  have hmR := finiteSlotOffspringMeanReal_gt_one_of_nonempty_and_split ν R hR hcapR hneR hsplit
  obtain ⟨M,hM⟩ := exists_nat_cutoff_binaryOffspringMean_gt_one ν R hR hcapR φ hmR
  let S := R.belowPotential φ (M : ℝ)
  have hS : Measurable S.select := R.belowPotential_measurable hR φ M
  have hsub (ξ) : S ξ ⊆ R ξ := fun i hi =>
    ((Step.FiniteSelection.mem_filter R _ ξ i).mp hi).1
  have hcap : S.IsBoundedBy 2 := fun ξ => (Finset.card_le_card (hsub ξ)).trans (hcapR ξ)
  let ρ := finiteSlotOffspringMeanReal (Selection.Stepwise.binaryOffspringLaw ν S hS)
  have hρ : 1 < ρ := hM
  have hρp : 0 < ρ := zero_lt_one.trans hρ
  have hlog : 0 < Real.log ρ := Real.log_pos hρ
  obtain ⟨W,_,hWI,hmean,hlim⟩ := finiteSlotPopulationSizeReal_div_mean_pow_tendsto_ae μ S hS hcap hρ
  obtain ⟨p,hp,hprob⟩ := exists_eventually_measure_gt_pos_of_integral_gt hWI hlim
    (show 1/ρ < ∫ ω, W ω ∂offspringFieldLaw μ by
      rw [hmean]
      simpa using one_div_lt_one_div_of_lt zero_lt_one hρ)
  let γ := 2/Real.log ρ
  have hγ : 0 < γ := div_pos (by norm_num) hlog
  have hd : Tendsto (fun N : ℕ => ⌊γ*Real.log (N : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hγ)
  have hedge (ξ) (i) (hi : i ∈ S ξ) : ξ.potentialValue' φ i ≤ M :=
    ((Step.FiniteSelection.mem_filter R _ ξ i).mp hi).2
  have hpath (ω : StepField ℕ E) : ∀ v u,
      Selection.Stepwise.selectedAlong S ω v u →
        displaceWith φ ω v u ≤ (M : ℝ)*u.length := by
    intro v u
    induction u generalizing v with
    | nil => simp
    | cons i u ih =>
      rintro ⟨hi,hu⟩
      have he : value' ((ω v).map φ) i ≤ (M : ℝ) := by
        simpa only [Step.potentialValue',Step.potentialAt?,value',Step.map] using hedge (ω v) i hi
      rw [displaceWith_cons]
      have hh := add_le_add he (ih (v++[i]) hu)
      simpa only [List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm] using hh
  refine ⟨M,S,hS,hcap,hedge,?_,hρ,γ,p,hγ,hp,?_⟩
  · intro ω n u hu
    obtain ⟨hlen,hsel⟩ := (Selection.Stepwise.mem_population_iff_length_selectedAlong S ω n u).mp hu
    simpa only [hlen] using hpath ω [] u hsel
  filter_upwards [hd.eventually hprob, eventually_ge_atTop (1 : ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2*Real.log ρ))] with N hN hNpos hlarge
  change 2*Real.log ρ ≤ Real.log (N : ℝ) at hlarge
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hNpos
  let q := ⌊γ*Real.log (N : ℝ)⌋₊
  have hq : γ*Real.log (N : ℝ)-1 ≤ (q : ℝ) := by
    exact (Nat.sub_one_lt_floor _).le
  have hexp : Real.log ρ+Real.log (N : ℝ) ≤ (q : ℝ)*Real.log ρ := by
    have hh := mul_le_mul_of_nonneg_right hq hlog.le
    have he : γ*Real.log (N : ℝ)*Real.log ρ = 2*Real.log (N : ℝ) := by
      dsimp [γ]
      field_simp
    rw [sub_mul,one_mul,he] at hh
    linarith
  have hscale : ρ*(N : ℝ) ≤ ρ^q := by
    calc
      ρ*(N : ℝ) = Real.exp (Real.log ρ+Real.log (N : ℝ)) := by
        rw [Real.exp_add,Real.exp_log hρp,Real.exp_log hNp]
      _ ≤ Real.exp ((q : ℝ)*Real.log ρ) := Real.exp_le_exp.mpr hexp
      _ = ρ^q := by rw [Real.exp_nat_mul,Real.exp_log hρp]
  refine hN.trans (measureReal_mono ?_)
  intro ω hω
  have hz := (lt_div_iff₀ (pow_pos hρp q)).mp hω
  have he : (1/ρ)*ρ^q < finiteSlotPopulationSizeReal S ω q := hz
  have hbound : (N : ℝ) ≤ (1/ρ)*ρ^q := by
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (le_div_iff₀ hρp).mpr (by simpa only [mul_comm] using hscale)
  exact hbound.trans_lt he
private theorem floor_mul_ratio {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N => (⌊c*Q N⌋₊ : ℝ)/Q N) atTop (𝓝 c) := by
  have ht := (Asymptotics.tendsto_floorBlockLength_div_argument
    (hQ.const_mul_atTop hc)).mul_const c
  convert ht.congr' ?_ using 1
  · simp
  filter_upwards [hQ.eventually_gt_atTop 0] with N hn
  dsimp [Asymptotics.floorBlockLength]
  field_simp

/-- Reserve survival time and growth time inside the same source deadline,
with a strict vertical budget. Only divergence of the clock is needed. -/
theorem exists_growth_deadline_and_margin
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop)
    {K ε γ R : ℝ} (hK : 0 < K) (hε : 0 < ε) (hγ : 0 < γ) (hR : 0 ≤ R)
    (h₀ : ℝ) :
    ∃ lambda0 : ℝ, 0 < lambda0 ∧ ∀ lambda : ℝ, lambda0 < lambda → h₀ < lambda/2 ∧
      ∀ᶠ N : ℕ in atTop,
        let L := Real.log (N : ℝ)
        let m := ⌊(lambda/2)*(L*κ N)⌋₊
        let q := ⌊γ*L⌋₊
        0 < m ∧ 0 < q ∧ m+q ≤ ⌊lambda*(L*κ N)⌋₊ ∧
          R*(q : ℝ) < ε*(K/κ N)*m ∧
          ∀ k : ℕ, k ≤ q →
            (1+ε)*(K/κ N)*m+R*k < (1+2*ε)*(K/κ N)*(m+k) := by
  let lambda0 := max 0 (max (2*h₀) (2*(R*γ)/(ε*K)))+1
  have hlambda0 : 0 < lambda0 := by dsimp [lambda0]; positivity
  refine ⟨lambda0,hlambda0,?_⟩
  intro lambda hlambda
  have hlambdap : 0 < lambda := hlambda0.trans hlambda
  have hhalf : 0 < lambda/2 := by positivity
  have htime : h₀ < lambda/2 := by
    have := le_trans (le_max_left (2*h₀) (2*(R*γ)/(ε*K)))
      (le_max_right 0 (max (2*h₀) (2*(R*γ)/(ε*K))))
    dsimp [lambda0] at hlambda
    linarith
  have hmargin : R*γ < ε*K*(lambda/2) := by
    have hbig := le_trans (le_max_right (2*h₀) (2*(R*γ)/(ε*K)))
      (le_max_right 0 (max (2*h₀) (2*(R*γ)/(ε*K))))
    have hquot : 2*(R*γ)/(ε*K) < lambda := by dsimp [lambda0] at hlambda; linarith
    have := (div_lt_iff₀ (mul_pos hε hK)).mp hquot
    nlinarith
  refine ⟨htime,?_⟩
  let L := fun N : ℕ => Real.log (N : ℝ)
  let Q := fun N => L N*κ N
  let m := fun N => ⌊(lambda/2)*Q N⌋₊
  let q := fun N => ⌊γ*L N⌋₊
  let H := fun N => ⌊lambda*Q N⌋₊
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hQ : Tendsto Q atTop atTop := hL.atTop_mul_atTop₀ hκ
  have hm := floor_mul_ratio hQ hhalf
  have hq := floor_mul_ratio hL hγ
  have hH := floor_mul_ratio hQ hlambdap
  have hqQ : Tendsto (fun N => (q N : ℝ)/Q N) atTop (𝓝 0) := by
    have ht := hq.mul (tendsto_inv_atTop_zero.comp hκ)
    convert ht using 1 <;> simp [Q,q,div_eq_mul_inv,mul_assoc,mul_comm ]
  have hdeadline : ∀ᶠ N in atTop, (m N : ℝ)/Q N+(q N : ℝ)/Q N < (H N : ℝ)/Q N := by
    filter_upwards [(hH.sub (hm.add hqQ)).eventually
      (Ioi_mem_nhds (show (0 : ℝ) < lambda-(lambda/2+0) by linarith))] with N hn
    change 0 < (H N : ℝ)/Q N-((m N : ℝ)/Q N+(q N : ℝ)/Q N) at hn
    linarith
  have hbudget : ∀ᶠ N in atTop, R*((q N : ℝ)/L N) < ε*K*((m N : ℝ)/Q N) := by
    filter_upwards [((hm.const_mul (ε*K)).sub (hq.const_mul R)).eventually
      (Ioi_mem_nhds (show (0 : ℝ) < ε*K*(lambda/2)-R*γ by linarith))] with N hn
    change 0 < ε*K*((m N : ℝ)/Q N)-R*((q N : ℝ)/L N) at hn
    linarith
  filter_upwards [hdeadline,hbudget,hL.eventually_gt_atTop 0,hκ.eventually_gt_atTop 0,
    Asymptotics.eventually_floorBlockLength_pos (hQ.const_mul_atTop hhalf),
    Asymptotics.eventually_floorBlockLength_pos (hL.const_mul_atTop hγ)]
    with N hd hb hLp hκp hmp hqp
  have hstrict : R*(q N : ℝ) < ε*(K/κ N)*m N := by
    have he : ε*K*((m N : ℝ)/Q N)*L N = ε*(K/κ N)*m N := by
      dsimp [Q]
      field_simp
    have hh := mul_lt_mul_of_pos_right hb hLp
    rw [he] at hh
    have hc : R*((q N : ℝ)/L N)*L N = R*(q N : ℝ) := by field_simp
    rw [hc] at hh
    exact hh
  refine ⟨hmp,hqp,?_,hstrict,?_⟩
  · have hQp : 0 < Q N := mul_pos hLp hκp
    rw [← add_div] at hd
    have hh := (div_lt_div_iff_of_pos_right hQp).mp hd
    exact le_of_lt (by exact_mod_cast hh)
  · intro k hk
    have hstep : R*(k : ℝ) ≤ R*(q N : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hR
    calc
      (1+ε)*(K/κ N)*m N+R*k ≤ (1+ε)*(K/κ N)*m N+R*q N :=
        by linarith
      _ < (1+ε)*(K/κ N)*m N+ε*(K/κ N)*m N := by linarith
      _ = (1+2*ε)*(K/κ N)*m N := by ring
      _ ≤ (1+2*ε)*(K/κ N)*(m N+k) := by
        apply mul_le_mul_of_nonneg_left
        · exact_mod_cast Nat.le_add_right (m N) k
        · positivity

#print axioms exists_bounded_supercritical_growth
#print axioms exists_growth_deadline_and_margin
end LiteratureProofTest.Mallein2018Stable.Growth
