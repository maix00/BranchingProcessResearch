/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/
module
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Independent raw N-BRW model

Slots distinguish multiplicities; all offspring slots enter the candidate set.
The first-N specification handles finite/infinite candidates, ties and emptiness.
Invalid lower-finite samples get an empty fallback; finite expected negative
exponential weight makes that fallback unnecessary almost surely (proved in
ModelBridge, not imposed as a hypothesis here).

## Public declarations

- `optionalRealMeasurableSpace`: disjoint-union measurable structure.
- `Offspring`: optional real offspring indexed by naturals.
- `Node`: root and finite address.
- `Field`: one offspring family at every address of every root.
- `nodeOrder`: root-first/address-lexicographic tie order.
- `key`: (position, address) lexicographic key.
- `lowerFinite`: finite principal lower sections.
- `firstNSpec`: intrinsic initial-segment and exact cardinality specification.
- `firstN`: its unique selection on the lower-finite domain, empty otherwise.
- `pathSum`: cumulative branch displacement, zero default for absent edges.
- `position`: initial position plus cumulative displacement.
- `observed`: generation-n positions with zero away from that generation.
- `children`: all present children of the selected parents.
- `population`: recursive N-left-selected population.
- `minimumPosition`: minimum position, zero for an empty population.
- `fieldLaw`: nested IID product law.
- `zeroInitialMinimumPosition`: first-m zero-root minimumPosition on a common countable-root field.
- `firstDisplacement`: minimum branch displacement, zero when undefined.
- `childWeight`: exp(-beta X) on a present slot, zero otherwise.
- `totalWeight`: sum of all child weights.
- `familyBias`: unnormalized family/selected-slot weighted joint measure.
- `spineLaw`: normalized law of beta(X-v).
- `weakTail`: x² times the relative-log-weight upper tail tends to zero.
-/
namespace BranchProc.Research.NBranchingRandomWalk
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
/-- The disjoint-union sigma algebra on optional real child displacements. -/
instance optionalRealMeasurableSpace : MeasurableSpace (Option ℝ) :=
  MeasurableSpace.map (some : ℝ → Option ℝ) inferInstance
/-- A raw branch: every natural slot has a real displacement or is absent. -/
abbrev Offspring := ℕ → Option ℝ
/-- A particle identity is its initial root and finite child-address word. -/
abbrev Node (Root : Type*) := Root × List ℕ
/-- One raw offspring family at every address of every initial root. -/
abbrev Field (Root : Type*) := Root → List ℕ → Offspring
/-- Order particle identities by root, then lexicographically by child address. -/
@[instance_reducible] noncomputable def nodeOrder (Root : Type*) [LinearOrder Root] :
    LinearOrder (Node Root) := by
  letI : LinearOrder (Root ×ₗ List ℕ) := inferInstance
  exact LinearOrder.lift' (fun x : Node Root => toLex (x.1, x.2))
    (by intro x y h; exact toLex.injective h)

/-- The selection key compares position first and particle identity second. -/
def key {ι : Type*} [LinearOrder ι] (value : ι → ℝ) (p : ι) : ℝ ×ₗ ι :=
  toLex (value p, p)
/-- Every candidate has finitely many candidates with a no-greater key. -/
def lowerFinite {ι : Type*} [LinearOrder ι] (value : ι → ℝ) (C : Set ι) : Prop :=
  ∀ p ∈ C, {q | q ∈ C ∧ key value q ≤ key value p}.Finite
/-- A first-N selection has the capped cardinality and contains all key predecessors. -/
def firstNSpec {ι : Type*} [LinearOrder ι] (N : ℕ) (value : ι → ℝ)
    (C : Set ι) (s : Finset ι) : Prop :=
  ↑s ⊆ C ∧ (∀ h : C.Finite, s.card = min N h.toFinset.card) ∧
    (C.Infinite → s.card = N) ∧
    ∀ p ∈ s, ∀ q ∈ C, key value q < key value p → q ∈ s
/-- Choose that unique first-N set on the lower-finite domain; otherwise return empty. -/
noncomputable def firstN {ι : Type*} [LinearOrder ι]
    (N : ℕ) (value : ι → ℝ) (C : Set ι) : Finset ι := by
  classical
  exact if lowerFinite value C then
    if h : ∃ s, firstNSpec N value C s then h.choose else ∅
  else ∅
/-- Accumulate branch displacements along the address, using zero on absent edges. -/
def pathSum (ξ : List ℕ → Offspring) (s : ℝ) (v : List ℕ) : List ℕ → ℝ
  | [] => s
  | i :: u => pathSum ξ (s + (ξ v i).getD 0) (v ++ [i]) u
/-- The absolute position is initial root position plus accumulated displacement. -/
def position {Root : Type*} (initial : Root → ℝ) (field : Field Root)
    (q : Node Root) : ℝ := initial q.1 + pathSum (field q.1) 0 [] q.2
/-- Observe generation-n positions; unrelated depths receive the zero extension. -/
def observed {Root : Type*} (initial : Root → ℝ) (field : Field Root)
    (n : ℕ) (q : Node Root) : ℝ := if q.2.length = n then position initial field q else 0
/-- All present children of the given parents, retaining each distinct particle identity. -/
def children {Root : Type*} (n : ℕ) (parents : Finset (Node Root))
    (field : Field Root) : Set (Node Root) :=
  {q | q.2.length = n + 1 ∧ match q.2.getLast? with
    | none => False
    | some i => (q.1, q.2.dropLast) ∈ parents ∧
      ∃ x, field q.1 q.2.dropLast i = some x}
/-- Start with all m roots and apply full-candidate first-N selection each generation. -/
noncomputable def population (m N : ℕ) (initial : Fin m → ℝ)
    (field : Field (Fin m)) : ℕ → Finset (Node (Fin m)) := by
  classical
  letI := nodeOrder (Fin m)
  exact fun n => Nat.rec (Finset.univ.map
    ⟨fun r => (r, []), by intro a b h; simpa using congrArg Prod.fst h⟩)
    (fun k parents => firstN N (observed initial field (k + 1)) (children k parents field)) n
/-- The selected population minimum position at n, with zero for empty population. -/
noncomputable def minimumPosition (m N n : ℕ) (initial : Fin m → ℝ)
    (field : Field (Fin m)) : ℝ := by
  classical
  let s := population m N initial field n
  exact if h : s.Nonempty then s.inf' h (observed initial field n) else 0
/-- The product law samples iid raw families at every root and address. -/
noncomputable def fieldLaw {Root : Type*} (μ : Measure Offspring) : Measure (Field Root) :=
  Measure.infinitePi (fun _ : Root => Measure.infinitePi (fun _ : List ℕ => μ))
/-- Use the first m roots of a countable-root field, all initially at zero. -/
noncomputable def zeroInitialMinimumPosition (m N n : ℕ) (field : Field ℕ) : ℝ :=
  minimumPosition m N n (fun _ => 0) (fun r => field r.val)
/-- The minimum branch displacement at its zero key-rank, or zero if undefined. -/
noncomputable def firstDisplacement (ξ : Offspring) : ℝ := by
  classical
  let C := {i | ∃ x, ξ i = some x}
  let value := fun i => (ξ i).getD 0
  exact if h : ∃ p, lowerFinite value C ∧ p ∈ C ∧
      {q | q ∈ C ∧ key value q < key value p}.ncard = 0
    then (ξ h.choose).getD 0 else 0
/-- A present child contributes exp(-beta times its displacement); absent slots give zero. -/
noncomputable def childWeight (β : ℝ) (ξ : Offspring) (i : ℕ) : ℝ≥0∞ := by
  classical
  exact if ∃ x, ξ i = some x then ENNReal.ofReal (Real.exp (-β * (ξ i).getD 0)) else 0
/-- The extended sum of all present exponential weights, counting multiplicity. -/
noncomputable def totalWeight (β : ℝ) (ξ : Offspring) : ℝ≥0∞ := ∑' i, childWeight β ξ i
/-- Weight each raw family and distinguished child by that child exponential weight. -/
noncomputable def familyBias (β : ℝ) (μ : Measure Offspring) : Measure (Offspring × ℕ) :=
  Measure.sum fun i => (μ.withDensity (fun ξ => childWeight β ξ i)).map (fun ξ => (ξ, i))
/-- Normalize the tilted displacement law and map the displacement to beta times (X-v). -/
noncomputable def spineLaw (β v : ℝ) (μ : Measure Offspring) : Measure ℝ :=
  (ENNReal.ofReal (Real.exp (β * v)) • (familyBias β μ).map (fun p => (p.1 p.2).getD 0)).map
    (fun x => β * (x - v))
/-- The relative-log-weight upper tail under the joint family/child bias is o(x^-2). -/
def weakTail (β : ℝ) (μ : Measure Offspring) : Prop :=
  Tendsto (fun x : ℝ => x ^ 2 * (familyBias β μ).real
    {p | x < Real.log (totalWeight β p.1).toReal + β * (p.1 p.2).getD 0}) atTop (𝓝 0)
end
end BranchProc.Research.NBranchingRandomWalk

-- Comparison targets only; these two placeholders are not Solution proofs.
namespace BranchProc.Research.NBranchingRandomWalk
open MeasureTheory Filter
open scoped ENNReal Topology
/-- At H/log³N→t, the drift-centered leftmost particle position divided by log N converges in L¹. -/
public theorem tendsto_eLpNorm_one_minimumPosition_sub_linear_drift
    (μ : Measure Offspring) [IsProbabilityMeasure μ]
    {beta drift sigma a t : ℝ} (hbeta : 0 < beta)
    (hnonempty : μ {ξ | ∃ i x, ξ i = some x} = 1)
    (hweight : (∫⁻ ξ, totalWeight beta ξ ∂μ) = ENNReal.ofReal (Real.exp (-beta * drift)))
    (htail : weakTail beta μ)
    (hfirst : Integrable (fun ξ => max (firstDisplacement ξ) 0) μ)
    (hsigma : 0 < sigma)
    (hspine : (∫ x, x ∂spineLaw beta drift μ) = 0 ∧
      (∫ x, x ^ 2 ∂spineLaw beta drift μ) = sigma ^ 2)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 < t)
    {N H : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hH : Tendsto (fun n => (H n : ℝ) / Real.log (N n : ℝ) ^ 3) atTop (𝓝 t)) :
    Tendsto (fun n => eLpNorm (fun field =>
      (zeroInitialMinimumPosition ⌊(N n : ℝ) ^ a⌋₊ (N n) (H n) field - drift * (H n : ℝ)) /
        Real.log (N n : ℝ) - (-a + (Real.pi ^ 2 / 2) * sigma ^ 2 * t) / beta)
      1 (fieldLaw (Root := ℕ) μ)) atTop (𝓝 0) := by
  sorry

/-- Fixed-N a.s./L¹ speeds exist, and their log-squared correction has the stated limit. -/
public theorem exists_speed_with_drift_logSq_limit
    (μ : Measure Offspring) [IsProbabilityMeasure μ]
    {beta drift sigma : ℝ} (hbeta : 0 < beta)
    (hnonempty : μ {ξ | ∃ i x, ξ i = some x} = 1)
    (hweight : (∫⁻ ξ, totalWeight beta ξ ∂μ) = ENNReal.ofReal (Real.exp (-beta * drift)))
    (htail : weakTail beta μ)
    (hfirst : Integrable (fun ξ => max (firstDisplacement ξ) 0) μ)
    (hsigma : 0 < sigma)
    (hspine : (∫ x, x ∂spineLaw beta drift μ) = 0 ∧
      (∫ x, x ^ 2 ∂spineLaw beta drift μ) = sigma ^ 2) :
    ∃ speed : ℕ → ℝ,
      (∀ N m : ℕ, 0 < m → m ≤ N → ∀ initial : Fin m → ℝ,
        (∀ᵐ field ∂fieldLaw μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
          minimumPosition m N n initial field) atTop (𝓝 (speed N))) ∧
        Tendsto (fun n : ℕ => eLpNorm (fun field =>
          (n : ℝ)⁻¹ * minimumPosition m N n initial field - speed N) 1 (fieldLaw μ)) atTop (𝓝 0)) ∧
      Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ 2 * (speed N - drift)) atTop
        (𝓝 (((Real.pi ^ 2 / 2) * sigma ^ 2) / beta)) := by
  sorry

end BranchProc.Research.NBranchingRandomWalk
