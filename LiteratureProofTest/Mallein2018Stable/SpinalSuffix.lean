/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import BranchProc.Probability.Process.RandomWalk.SmallDeviation.Marked.Moving.ContinuousLower
public import BranchProc.Analysis.Asymptotics.Scale.Block.Length
public import LiteratureProofTest.Mallein2018Stable.BarrierPrefix

/-!
# The original-clock marked suffix at the floor entrance

## Public declarations

* `LiteratureProofTest.Mallein2018Stable.SpinalSuffix.eventually_uniform_suffix_upper`:
  one fixed finite mesh yields the exponential tube upper bound for every
  suffix duration H≤n and every initial position under the original clock.
* `LiteratureProofTest.Mallein2018Stable.SpinalSuffix.exists_remaining_endpoint_lower`:
  stable attraction and the original global rare-mark bound give a uniform
  endpoint lower rate on H_n=n−p_n, when p_n/n→0. The linear corridor,
  drift θa_n/n, compact entrance interval and final window [−εa_n,0]
  are the actual suffix used in Mallein v2 Lemma 3.4.

B. Mallein, *N-branching random walk with α-stable spine*,
arXiv:1503.03762v2, proof of Lemma 3.4, p.10. A fixed inset linear corridor
is contained in the original one after the entrance time; its width is
width−2η. The endpoint theorem is applied at the actual remaining horizon,
with a_n and threshold_n unchanged. The resulting raw-clock cost is
exp(D H_n/κν(a_n)), D<d C 2^α(width−2η)^(−α). No extra moment or mark/increment
independence is imposed. SpinalMomentRate performs the inset limit and
second-moment logarithmic assembly; BarrierLower derives survival.
-/
@[expose] public section
namespace LiteratureProofTest.Mallein2018Stable.SpinalSuffix
open BranchProc BranchProc.ProbabilityTheory BranchProc.ProbabilityTheory.RandomWalk
open BranchProc.ProbabilityTheory.RandomWalk.SmallDeviation.Marked
open BranchProc.ProbabilityTheory.RandomWalk.FunctionalLimit.Stable
open BranchProc.Skorokhod.PathClass.StepCorridor
open _root_.ProbabilityTheory _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology _root_.ENNReal
set_option backward.isDefEq.respectTransparency false

private lemma remaining_time_difference (n p k : ℕ) (hp : p < n) (hk : k ≤ n-p) :
    0 ≤ ((p+k : ℕ) : ℝ)/n - (k : ℝ)/(n-p : ℕ) ∧
      ((p+k : ℕ) : ℝ)/n - (k : ℝ)/(n-p : ℕ) ≤ (p : ℝ)/n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hH : (0 : ℝ) < (n-p : ℕ) := by exact_mod_cast (show 0 < n-p by omega)
  have hp' : p ≤ n := hp.le
  have hratio : 0 ≤ (k : ℝ)/(n-p : ℕ) ∧ (k : ℝ)/(n-p : ℕ) ≤ 1 :=
    ⟨by positivity, (div_le_one hH).2 (by exact_mod_cast hk)⟩
  have he : ((p+k : ℕ) : ℝ)/n - (k : ℝ)/(n-p : ℕ) =
      ((p : ℝ)/n)*(1-(k : ℝ)/(n-p : ℕ)) := by
    rw [Nat.cast_add, Nat.cast_sub hp']
    have hnr : (n : ℝ) ≠ 0 := hn.ne'
    have hHr : (n : ℝ)-(p : ℝ) ≠ 0 := by
      rw [← Nat.cast_sub hp']; exact hH.ne'
    field_simp
    ring
  rw [he]
  have hpn : 0 ≤ (p : ℝ)/n := by positivity
  exact ⟨mul_nonneg hpn (by linarith), mul_le_of_le_one_right hpn (by linarith)⟩

/-- The marked suffix lower bound in Mallein v2 Lemma 3.4, p.10,
with arbitrary p_n=o(n), the original clock, and the final window retained. -/
theorem exists_remaining_endpoint_lower
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong (ν.map Prod.fst) μ B (fun _ => 0))
    (hStable : IsAlphaStable α μ) (hcdf : 0 < cdf μ 0 ∧ cdf μ 0 < 1) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (B n)/(n : ℝ)) atTop (𝓝 d) ∧
      ∃ P : ProbabilityMeasure (CadlagPath unitInterval ℝ),
        IsStableClockProcessLaw α μ unitInterval.clock (P : Measure _) ∧
        ∃ C : ℝ, HasStableProcessEscapeRate α μ (P : Measure _) C ∧
          ∀ θ width ε x y η D : ℝ,
          0 ≤ θ → 0 < ε → 0 < x → x ≤ y → 0 < η →
          2*y*ε+η < width → η < x*ε/4 → ε/2+η < width → η < ε/2 →
          D < d*C*2^α*(width-2*η)^(-α) →
          ∀ (scale threshold : ℕ → ℝ) (cut : ℕ → ℕ),
          Tendsto scale atTop atTop →
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n)/(n : ℝ))
            atTop (𝓝 0) →
          Tendsto (fun n => (cut n : ℝ)/n) atTop (𝓝 0) →
          Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n) *
            ν.real {z | threshold n < z.2}) atTop (𝓝 0) →
          ∀ᶠ n : ℕ in atTop, ∀ z ∈ Set.Icc (-2*y*ε*scale n) (-x*ε*scale n/2),
            ENNReal.ofReal (Real.exp (D*(n-cut n : ℕ)/
              stableScaleTime α (ν.map Prod.fst) (scale n))) ≤
              iidSequenceLaw ν (corridorEndpointEvent (-(width*scale n)) 0
                (θ*scale n/n) (threshold n) (n-cut n) z
                (Set.Icc (-ε*scale n) 0)) := by
  obtain ⟨d,hd,hclock,P,hP,C,hEscape,hLower⟩ :=
    exists_continuousCorridorEndpointLowerRate_of_stableDomain ν hDOA hStable hcdf
  refine ⟨d,hd,hclock,P,hP,C,hEscape,?_⟩
  intro θ width ε x y η D hθ hε hx hxy hη hleft hright hterminalL hterminalU hD
    scale threshold cut hscale hsmall hp htail
  let H := fun n => n-cut n
  have htotal : Tendsto (fun n : ℕ => (n : ℝ)/n) atTop (𝓝 (1 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [div_self (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')]
  have hHratio : Tendsto (fun n => (H n : ℝ)/n) atTop (𝓝 (1 : ℝ)) :=
    Asymptotics.tendsto_nat_sub_div_nat_of_horizon_and_vanishingBlock htotal hp (by norm_num)
  have hH : ∀ᶠ n in atTop, 0 < H n := by
    filter_upwards [hHratio.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    by_contra hz
    have he : H n=0 := Nat.eq_zero_of_not_pos hz
    simp only [he,Nat.cast_zero,zero_div] at hn
    exact lt_irrefl _ hn
  have hsmallH : Tendsto (fun n => stableScaleTime α (ν.map Prod.fst) (scale n)/(H n : ℝ))
      atTop (𝓝 0) := by
    have h := hsmall.div hHratio (by norm_num : (1 : ℝ) ≠ 0)
    simp only [zero_div] at h
    apply h.congr'
    filter_upwards [hH, eventually_gt_atTop (0 : ℕ)] with n hHn hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hH' : (H n : ℝ) ≠ 0 := by exact_mod_cast hHn.ne'
    change (stableScaleTime α (ν.map Prod.fst) (scale n)/(n : ℝ)) /
      ((H n : ℝ)/n) = _
    field_simp
  let f : C(unitInterval,ℝ) := ⟨fun t => θ*t-width+η, by fun_prop⟩
  let g : C(unitInterval,ℝ) := ⟨fun t => θ*t-η, by fun_prop⟩
  have hwidth : ∀ t, f t < g t := by
    intro t
    change θ*t-width+η < θ*t-η
    linarith
  have hfg : continuousBoundaryRealEnergy α f g = (width-2*η)^(-α) := by
    unfold continuousBoundaryRealEnergy
    have he : continuousBoundaryDensity α f g = fun _ => (width-2*η)^(-α) := by
      funext t
      unfold continuousBoundaryDensity
      change (θ*t-η-(θ*t-width+η))^(-α) = _
      congr 1
      ring
    rw [he]
    simp
  have hraw := hLower f g (-2*y*ε) (-x*ε/4) (θ-ε/2) (ε/4) D
    hwidth (by simp [f]; linarith)
    (by nlinarith [mul_pos hx hε, mul_le_mul_of_nonneg_right hxy hε.le])
    (by simp [g]; linarith)
    (by simp [f]; linarith)
    (by simp [g]; linarith) (by positivity)
    (by simpa only [hfg] using hD) scale threshold H hscale hH hsmallH htail
  have hshift : Tendsto (fun n => θ*((cut n : ℝ)/n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hp.const_mul θ
  filter_upwards [hraw, hH, hscale.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ),
    hshift.eventually (gt_mem_nhds (lt_min hη (by positivity : 0 < x*ε/4)))]
    with n hn hHn ha hnpos hshiftN
  intro z hz
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hpN : cut n < n := by dsimp [H] at hHn; omega
  have hshift0 : 0 ≤ θ*((cut n : ℝ)/n) := mul_nonneg hθ (by positivity)
  let initial := z/scale n+θ*((cut n : ℝ)/n)
  have hi : initial ∈ Set.Icc (-2*y*ε) (-x*ε/4) := by
    have hl := (le_div_iff₀ ha).2 hz.1
    have hu := (div_le_iff₀ ha).2 (show z ≤ (-x*ε/2)*scale n by nlinarith [hz.2])
    constructor <;> dsimp [initial] <;>
      linarith [hshift0, hshiftN.trans_le (min_le_left _ _),
        hshiftN.trans_le (min_le_right _ _)]
  apply (hn initial hi).trans (measure_mono ?_)
  intro ω hω
  let drift := θ*scale n/n
  have hposition (k : ℕ) :
      initial*scale n+AdditivePath.displacement k (fun j => (ω j).1) =
      z+AdditivePath.displacement k (fun j => (ω j).1-drift)+drift*((cut n+k : ℕ):ℝ) := by
    simp only [AdditivePath.displacement, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_add]
    dsimp [initial,drift]
    field_simp [ha.ne', hnR.ne']
    ring
  have htime (k : ℕ) (hk : k ≤ H n) :
      θ*scale n*((k : ℝ)/H n) ≤ drift*((cut n+k : ℕ):ℝ) ∧
      drift*((cut n+k : ℕ):ℝ) ≤ θ*scale n*((k : ℝ)/H n)+η*scale n := by
    have ht := remaining_time_difference n (cut n) k hpN hk
    have hm := mul_nonneg (mul_nonneg hθ ha.le) ht.1
    have hu := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hθ ha.le)
    have hηN := mul_le_mul_of_nonneg_right (hshiftN.trans_le (min_le_left _ _)).le ha.le
    have heq : θ*scale n*(((cut n+k : ℕ):ℝ)/n-(k : ℝ)/H n) =
        drift*((cut n+k : ℕ):ℝ)-θ*scale n*((k : ℝ)/H n) := by
      dsimp [drift]
      ring
    change 0 ≤ θ*scale n*(((cut n+k : ℕ):ℝ)/n-(k : ℝ)/H n) at hm
    change θ*scale n*(((cut n+k : ℕ):ℝ)/n-(k : ℝ)/H n) ≤
      θ*scale n*((cut n : ℝ)/n) at hu
    rw [heq] at hm hu
    have hright : θ*scale n*((cut n : ℝ)/n) ≤ η*scale n := by
      nlinarith only [hηN]
    refine ⟨sub_nonneg.mp hm, ?_⟩
    linarith [hu.trans hright]
  refine ⟨⟨?_,fun j hj => hω.1.2 j hj⟩,?_⟩
  · intro j
    have hk : j.val+1 ≤ H n := by change j.val+1 ≤ n-cut n; omega
    have h := hω.1.1 j.val j.isLt
    have hratio : 0 ≤ ((j.val+1 : ℕ) : ℝ)/H n ∧
        ((j.val+1 : ℕ) : ℝ)/H n ≤ 1 :=
      ⟨by positivity, (div_le_one (by exact_mod_cast hHn)).2 (by exact_mod_cast hk)⟩
    simp only [sub_zero,zero_add] at h
    change initial*scale n+AdditivePath.displacement (j.val+1) (fun k => (ω k).1) ∈
      Set.Icc (f _ *scale n) (g _ *scale n) at h
    rw [Set.projIcc_of_mem zero_le_one hratio] at h
    change (θ*(((j.val+1 : ℕ) : ℝ)/H n)-width+η)*scale n ≤ _ ∧
      _ ≤ (θ*(((j.val+1 : ℕ) : ℝ)/H n)-η)*scale n at h
    rw [hposition] at h
    have ht := htime (j.val+1) hk
    change -(width*scale n) ≤ z+AdditivePath.displacement (j.val+1) (fun k => (ω k).1-drift) ∧
      z+AdditivePath.displacement (j.val+1) (fun k => (ω k).1-drift) ≤ 0
    constructor <;> nlinarith [h.1,h.2,ht.1,ht.2]
  · have h := hω.2
    simp only [sub_zero] at h
    change initial*scale n+AdditivePath.displacement (H n) (fun j => (ω j).1) ∈
      Set.Icc ((θ-ε/2-ε/4)*scale n) ((θ-ε/2+ε/4)*scale n) at h
    rw [hposition] at h
    have htotalN : cut n+H n=n := by dsimp [H]; omega
    rw [htotalN] at h
    have hd : drift*(n : ℝ)=θ*scale n := by dsimp [drift]; field_simp
    rw [hd] at h
    change -ε*scale n ≤ z+AdditivePath.displacement (H n) (fun j => (ω j).1-drift) ∧
      z+AdditivePath.displacement (H n) (fun j => (ω j).1-drift) ≤ 0
    constructor <;> nlinarith [h.1,h.2]

private theorem fixed_mesh_upper
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α μ P C) (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α ν (B n)/(n : ℝ)) atTop (𝓝 d))
    (θ width : ℝ) (hw : 0 < width)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hbalance : Tendsto (fun n => scale n*stableScaleTime α ν (scale n)/n) atTop (𝓝 1))
    (m : ℕ) (hm : 0 < m) (η : ℝ) (hη : 0 < η) :
    let c := (-d*C*2^α)*width^(-α)
    let f : C(unitInterval,ℝ) := ⟨fun t => θ*t-width, by fun_prop⟩
    let g : C(unitInterval,ℝ) := ⟨fun t => θ*t, by fun_prop⟩
    ∀ᶠ n : ℕ in atTop, ∀ j : Fin (m+1), ∀ initial : ℝ,
      iidSequenceLaw ν {increment | ∀ i : Fin (Asymptotics.FloorPartition.cut m n j+1),
        f (Set.projIcc 0 1 zero_le_one ((i : ℝ)/n)) ≤
          initial+(scale n)⁻¹*AdditivePath.displacement i increment ∧
        initial+(scale n)⁻¹*AdditivePath.displacement i increment ≤
          g (Set.projIcc 0 1 zero_le_one ((i : ℝ)/n))} ≤
        ENNReal.ofReal (Real.exp ((-c*((j : ℝ)/m)+η/2)*scale n)) := by
  intro c f g
  let κ := fun n => stableScaleTime α ν (scale n)
  have hsmall : Tendsto (fun n => κ n/(n : ℝ)) atTop (𝓝 0) := by
    have h := hbalance.div_atTop hscale
    apply h.congr'
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn
    change (scale n*κ n/(n : ℝ))/scale n=κ n/(n : ℝ)
    field_simp
  have hκpos : ∀ᶠ n in atTop, 0 < κ n := by
    filter_upwards [hbalance.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hscale.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hb ha hn
    have hprod : 0 < scale n*κ n :=
      (div_pos_iff_of_pos_right (show (0 : ℝ) < n by exact_mod_cast hn)).mp hb
    exact (mul_pos_iff_of_pos_left ha).mp hprod
  have hall (j : Fin (m+1)) : ∀ᶠ n in atTop, ∀ initial : ℝ,
      iidSequenceLaw ν {increment | ∀ i : Fin (Asymptotics.FloorPartition.cut m n j+1),
        f (Set.projIcc 0 1 zero_le_one ((i : ℝ)/n)) ≤
          initial+(scale n)⁻¹*AdditivePath.displacement i increment ∧
        initial+(scale n)⁻¹*AdditivePath.displacement i increment ≤
          g (Set.projIcc 0 1 zero_le_one ((i : ℝ)/n))} ≤
        ENNReal.ofReal (Real.exp ((-c*((j : ℝ)/m)+η/2)*scale n)) := by
    by_cases hj : j.val=0
    · filter_upwards [hscale.eventually_gt_atTop 0] with n hn
      intro initial
      apply (prob_le_one).trans
      have h := ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
        (mul_nonneg (by positivity : 0 ≤ η/2) hn.le))
      simpa only [hj,Nat.cast_zero,zero_div,mul_zero,neg_zero,zero_add,
        ENNReal.ofReal_one] using h
    · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      let τ := (j : ℝ)/m
      have hτ : 0 < τ := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hj) hmR
      have hτle : τ ≤ 1 := (div_le_one hmR).2 (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
      let horizon := fun n => Asymptotics.FloorPartition.cut m n j
      have hr : Tendsto (fun n => (horizon n : ℝ)/n) atTop (𝓝 τ) :=
        Asymptotics.tendsto_floorTime_div_nat hτ.le
      let D := -c+η/4
      have he : continuousBoundaryRealEnergy α
          (⟨fun t => f (Set.projIcc 0 1 zero_le_one (τ*t)),by fun_prop⟩)
          (⟨fun t => g (Set.projIcc 0 1 zero_le_one (τ*t)),by fun_prop⟩) = width^(-α) := by
        unfold continuousBoundaryRealEnergy
        have hconst : (fun t : unitInterval => continuousBoundaryDensity α
            (⟨fun t => f (Set.projIcc 0 1 zero_le_one (τ*t)),by fun_prop⟩)
            (⟨fun t => g (Set.projIcc 0 1 zero_le_one (τ*t)),by fun_prop⟩) t) =
            fun _ => width^(-α) := by
          funext t
          unfold continuousBoundaryDensity
          change (θ*_-(θ*_-width))^(-α)=_
          congr 1
          ring
        rw [hconst]
        simp
      have hD : d*C*2^α*continuousBoundaryRealEnergy α
          (⟨fun t => f (Set.projIcc 0 1 zero_le_one (τ*t)),by fun_prop⟩)
          (⟨fun t => g (Set.projIcc 0 1 zero_le_one (τ*t)),by fun_prop⟩) < D := by
        rw [he]
        dsimp [D,c]
        nlinarith
      have hprob := LiteratureProofTest.Mallein2018Stable.BarrierPrefix.prefix_upper_of_stable_attraction
        ν hDOA hEscape hd hclock f g horizon hτ hr
        (by intro t; change θ*_-width<θ*_; linarith)
        scale hscale hsmall hD
      let coefficient := fun n => D*(((horizon n : ℝ)/n)/(scale n*κ n/n))
      have hcoeff : Tendsto coefficient atTop (𝓝 (D*τ)) := by
        have h := (hr.div hbalance (by norm_num : (1 : ℝ) ≠ 0)).const_mul D
        have h' := h.congr' (Eventually.of_forall fun n => by
          change D*(((horizon n : ℝ)/n)/(scale n*κ n/n))=coefficient n
          rfl)
        simpa only [div_one] using h'
      have hlimit : D*τ < -c*τ+η/2 := by
        dsimp [D]
        nlinarith
      filter_upwards [hprob,hcoeff.eventually (gt_mem_nhds hlimit),
        hscale.eventually_gt_atTop 0,hκpos,eventually_gt_atTop (0 : ℕ)]
        with n hp hc ha hk hn
      intro initial
      apply (hp initial).trans
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have heq : coefficient n*scale n=D*(horizon n : ℝ)/κ n := by
        dsimp [coefficient]
        field_simp [ha.ne',hk.ne',show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
      rw [← heq]
      exact mul_le_mul_of_nonneg_right hc.le ha.le
  simpa only [Finset.mem_univ,forall_const] using Finset.univ.eventually_all.2
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin (m+1)))) => hall j)

/-- Mallein v2 Lemma 3.4, p.11: one fixed finite time mesh gives the
unmarked tube upper envelope simultaneously for every remaining duration
H≤n and every starting position, at the original critical clock. -/
theorem eventually_uniform_suffix_upper
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {B : ℕ → ℝ}
    (hDOA : IsInDomainOfAttractionAlong ν μ B (fun _ => 0))
    {P : Measure (CadlagPath unitInterval ℝ)} [IsProbabilityMeasure P]
    {C d : ℝ} (hEscape : HasStableProcessEscapeRate α μ P C) (hd : 0 < d)
    (hclock : Tendsto (fun n => stableScaleTime α ν (B n)/(n : ℝ)) atTop (𝓝 d))
    (θ width : ℝ) (hw : 0 < width)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hbalance : Tendsto (fun n => scale n*stableScaleTime α ν (scale n)/n) atTop (𝓝 1))
    (η : ℝ) (hη : 0 < η) :
    let c := (-d*C*2^α)*width^(-α)
    ∀ᶠ n : ℕ in atTop, ∀ H ≤ n, ∀ initial : ℝ,
      iidSequenceLaw ν {increment | ∀ j : Fin (H+1),
        θ*((j : ℝ)/n)-width ≤ initial+(scale n)⁻¹*AdditivePath.displacement j increment ∧
        initial+(scale n)⁻¹*AdditivePath.displacement j increment ≤ θ*((j : ℝ)/n)} ≤
        ENNReal.ofReal (Real.exp ((η-c*((H : ℝ)/n))*scale n)) := by
  intro c
  have hc : 0 < c := by
    dsimp [c]
    have h := mul_pos (mul_pos (mul_pos hd (neg_pos.mpr hEscape.negative))
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) α))
      (Real.rpow_pos_of_pos hw (-α))
    simpa only [neg_mul,mul_neg] using h
  obtain ⟨m, hmLarge⟩ := exists_nat_gt (max 1 (2*c/η))
  have hmR : (0 : ℝ) < m := lt_trans (by norm_num) ((le_max_left _ _).trans_lt hmLarge)
  have hm : 0 < m := by exact_mod_cast hmR
  have hmErr : c/(m : ℝ) < η/2 := by
    have hh := (div_lt_iff₀ hη).mp ((le_max_right _ _).trans_lt hmLarge)
    apply (div_lt_iff₀ hmR).2
    nlinarith
  have hmesh := fixed_mesh_upper ν hDOA hEscape hd hclock θ width hw scale hscale hbalance m hm η hη
  filter_upwards [hmesh,hscale.eventually_gt_atTop 0,eventually_gt_atTop (0 : ℕ)] with n hn ha hnpos
  intro H hH initial
  have hnR : (0 : ℝ)<n := by exact_mod_cast hnpos
  have hcut (j : Fin (m+1)) (hj : Asymptotics.FloorPartition.cut m n j ≤ H) :
      iidSequenceLaw ν {increment | ∀ i : Fin (H+1),
        θ*((i : ℝ)/n)-width ≤ initial+(scale n)⁻¹*AdditivePath.displacement i increment ∧
        initial+(scale n)⁻¹*AdditivePath.displacement i increment ≤ θ*((i : ℝ)/n)} ≤
      ENNReal.ofReal (Real.exp ((-c*((j : ℝ)/m)+η/2)*scale n)) := by
    apply (measure_mono ?_).trans (hn j initial)
    intro increment hi i
    have hip : 0 ≤ (i : ℝ)/n ∧ (i : ℝ)/n ≤ 1 :=
      ⟨by positivity, (div_le_one hnR).2 (by exact_mod_cast (show i.val ≤ n by omega))⟩
    change θ*(Set.projIcc 0 1 zero_le_one ((i : ℝ)/n) : ℝ)-width ≤
      initial+(scale n)⁻¹*AdditivePath.displacement i increment ∧
      initial+(scale n)⁻¹*AdditivePath.displacement i increment ≤
        θ*(Set.projIcc 0 1 zero_le_one ((i : ℝ)/n) : ℝ)
    rw [Set.projIcc_of_mem zero_le_one hip]
    exact hi ⟨i.val,by omega⟩
  by_cases hfull : H=n
  · subst H
    have h := hcut (Fin.last m) (by simp [Asymptotics.FloorPartition.cut_last hm])
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hmne := hmR.ne'
    simp only [Fin.val_last,div_self hmne,div_self hnR.ne',mul_one]
    nlinarith
  · obtain ⟨j,hj,_,hgap⟩ := Asymptotics.FloorPartition.exists_prefix_cut hm hnpos
      (lt_of_le_of_ne hH hfull)
    have h := hcut j.castSucc hj
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hgap' : (H : ℝ)/n-(j : ℝ)/m ≤ 1/(m : ℝ) := by
      push_cast at hgap
      rw [add_div] at hgap
      linarith
    have hh := mul_le_mul_of_nonneg_left hgap' hc.le
    have hh' : c*((H : ℝ)/n)-c*((j : ℝ)/m) ≤ c/(m : ℝ) := by
      simpa only [mul_sub,mul_one_div] using hh
    have hsum := hh'.trans hmErr.le
    apply mul_le_mul_of_nonneg_right _ ha.le
    simp only [Fin.val_castSucc]
    linarith only [hsum]

#print axioms exists_remaining_endpoint_lower
#print axioms eventually_uniform_suffix_upper
end LiteratureProofTest.Mallein2018Stable.SpinalSuffix
