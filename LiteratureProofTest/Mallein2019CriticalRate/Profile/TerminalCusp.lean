/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.TerminalEnvelope
public import Mathlib.Topology.UnitInterval
public import BranchProc.Probability.BranchingRandomWalk.Selection.NSelection.Law.Causal.GrowthConcentration

@[expose] public section
open BranchProc Filter
open scoped Topology
namespace LiteratureProofTest.Mallein2019CriticalRate.Profile

/-- At a terminal cusp of order below one third, even a fixed bounded
reproduction rate cannot keep up with the final increase in capacity. -/
theorem eventually_floor_exp_gt_mul_floor_exp_cusp
    (B : ℕ) (β : ℝ) (hβ : 0 ≤ β) (hβ' : β < 1/3) :
    ∀ᶠ n : ℕ in atTop,
      B * ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(2-(1/(n:ℝ))^β))⌋₊ <
        ⌊Real.exp (2*(n:ℝ)^(1/3:ℝ))⌋₊ := by
  apply eventually_floor_exp_gt_mul_floor_exp_of_gap B
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hx : (1/(n:ℝ))^β ≤ 1 := by
      calc
        (1/(n:ℝ))^β ≤ (1:ℝ)^β :=
          Real.rpow_le_rpow (by positivity)
            ((div_le_one (by positivity : (0:ℝ)<n)).mpr hn') hβ
        _ = 1 := Real.one_rpow _
    exact mul_nonneg (by positivity) (by linarith)
  · have hz : Tendsto (fun n : ℕ => (n:ℝ)^(1/3-β:ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hβ')).comp tendsto_natCast_atTop_atTop
    apply hz.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    change (n:ℝ)^(1/3-β:ℝ) =
      2*(n:ℝ)^(1/3:ℝ) - (n:ℝ)^(1/3:ℝ)*(2-(1/(n:ℝ))^β)
    rw [Real.rpow_sub hn', Real.div_rpow (by norm_num) hn'.le, Real.one_rpow]
    ring

/-- The exact rounded profile of the terminal cusp exceeds the number of
children obtainable even from a full penultimate generation. -/
theorem eventually_cusp_terminalCapacity_gt_boundedChildren
    (B : ℕ) (β : ℝ) (hβ : 0 < β) (hβ' : β < 1/3) :
    let h := fun t : unitInterval => 2-(1-(t:ℝ))^β
    let C := fun n j : ℕ =>
      ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)))⌋₊
    ∀ᶠ n in atTop, B*C n (n-1) < C n n := by
  dsimp only
  filter_upwards [eventually_floor_exp_gt_mul_floor_exp_cusp B β hβ.le hβ',
    eventually_ge_atTop (1:ℕ)] with n hg hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hprev : (0:ℝ) ≤ ((n-1:ℕ):ℝ)/n := by positivity
  have hprev' : ((n-1:ℕ):ℝ)/n ≤ 1 := by
    apply (div_le_one hnpos).2
    exact_mod_cast Nat.sub_le n 1
  have hs : 1-((n-1:ℕ):ℝ)/n = 1/(n:ℝ) := by
    rw [Nat.cast_sub hn]
    push_cast
    field_simp
    ring
  simp only [Set.coe_projIcc, min_eq_right hprev', max_eq_right hprev,
    div_self (ne_of_gt hnpos), min_self, max_eq_right zero_le_one,
    sub_self, Real.zero_rpow (ne_of_gt hβ), sub_zero, hs]
  simpa only [mul_comm (2:ℝ)] using hg


end LiteratureProofTest.Mallein2019CriticalRate.Profile

open BranchProc
open BranchProc.Combinatorics.Branching
open BranchProc.Combinatorics.UlamHarris
open BranchProc.ProbabilityTheory.BranchingRandomWalk.RootIndexed
open BranchProc.ProbabilityTheory.BranchingRandomWalk.Selection.NSelection

namespace LiteratureProofTest.Mallein2019CriticalRate.Profile

theorem eventually_cusp_terminal_all_children_selected
    {Root α : Type*} [DecidableEq (RootIndexed.TreeNode Root α)]
    [LinearOrder (RootIndexed.TreeNode Root α)]
    (B : ℕ) (β : ℝ) (hβ : 0 < β) (hβ' : β < 1/3)
    (roots : ℕ → Finset Root) (initial : Root → ℝ)
    (field : ℕ → StepField Root α ℝ)
    (slots : ℕ → RootIndexed.TreeNode Root α → Finset α) :
    let h := fun t : unitInterval => 2-(1-(t:ℝ))^β
    let C := fun n j : ℕ =>
      ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*h (Set.projIcc 0 1 zero_le_one ((j:ℝ)/n)))⌋₊
    (∀ n, (roots n).card ≤ C n 0) →
    (∀ n p, ∀ i, survive (field n p.1 p.2) i → i ∈ slots n p) →
    (∀ n p, (slots n p).card ≤ B) →
    ∀ᶠ n in atTop,
      (↑(selectedPopulationTotalizedWithCapacity (C n) (roots n) initial id id n (field n)) :
        Set (RootIndexed.TreeNode Root α)) =
      Combinatorics.Branching.Population.childrenAtGeneration (n-1)
        (selectedPopulationTotalizedWithCapacity (C n) (roots n) initial id id (n-1) (field n))
        (field n) := by
  dsimp only
  intro hroots hcover hB
  filter_upwards [eventually_cusp_terminalCapacity_gt_boundedChildren B β hβ hβ',
    eventually_ge_atTop (1:ℕ)] with n hg hn
  have heq : n-1+1=n := by omega
  have hgap : B * (⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
      (2-(1-(Set.projIcc 0 1 zero_le_one (((n-1:ℕ):ℝ)/n):unitInterval).1)^β))⌋₊) ≤
      ⌊Real.exp ((n:ℝ)^(1/3:ℝ) *
      (2-(1-(Set.projIcc 0 1 zero_le_one ((((n-1)+1:ℕ):ℝ)/n):unitInterval).1)^β))⌋₊ := by
    simpa only [heq] using hg.le
  let C := fun j : ℕ =>
    ⌊Real.exp ((n:ℝ)^(1/3:ℝ)*(2-(1-(Set.projIcc 0 1 zero_le_one ((j:ℝ)/n):unitInterval).1)^β))⌋₊
  have hall := selectedPopulationTotalizedWithCapacity_succ_eq_children_of_boundedGrowth
    C (roots n) initial (field n) (n-1) B (slots n)
    (hroots n) (fun p _ i hi => hcover n p i hi)
    (fun p _ => hB n p) hgap
  simpa only [heq] using hall


end LiteratureProofTest.Mallein2019CriticalRate.Profile
