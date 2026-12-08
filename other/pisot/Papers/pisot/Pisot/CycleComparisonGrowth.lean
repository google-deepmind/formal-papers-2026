/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.CycleComparisonNorm
public import Papers.pisot.Pisot.NativeFast

public section

/-! # Growth transfer and common positioned descendants

The geometric small-cycle construction can supply one normalized norm
limit. Comparison transfers that limit to every closed cycle, including
the cycle built from overlapping parents with disjoint descendants.
-/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Papers.pisot.Pisot.Strip Filter
open scoped Topology

/-- Vanishing normalized mass for one nonzero closed chain implies the
same limit for every closed chain. -/
theorem cycle_small_growth_transfer (σ : Substitution) (β : ℝ)
    (hPisot : IsIrreduciblePisot σ β)
    (hcompare : CycleNormComparison σ)
    (C D : Chain) (hne : C ≠ 0) (hC : boundary C = 0) (hD : boundary D = 0)
    (hsmall : Tendsto (fun n : ℕ ↦ chainL1 ((edgeSubstitution σ)^[n] C) / β ^ n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ chainL1 ((edgeSubstitution σ)^[n] D) / β ^ n) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := hcompare C D hne hC hD
  have hβ : 0 < β := zero_lt_one.trans hPisot.2.1
  apply squeeze_zero (g := fun n ↦ K * (chainL1 ((edgeSubstitution σ)^[n] C) / β ^ n))
  · intro n
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ l1_nonneg ((edgeSubstitution σ)^[n] D i))
      (pow_pos hβ n).le
  · intro n
    simpa only [mul_div_assoc] using (div_le_div_of_nonneg_right (hK n) (pow_pos hβ n).le)
  · simpa using hsmall.const_mul K

/-- Given a nonzero closed chain of subinflationary growth, every two
positively overlapping population-positioned parent tiles have an identical
positioned letter at some common substitution level. -/
theorem exists_common_descendant_of_small_cycle (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hPisot : IsIrreduciblePisot σ β) (hℓ : IsPerronLength σ β ℓ)
    (hcompare : CycleNormComparison σ)
    (C : Chain) (hne : C ≠ 0) (hC : boundary C = 0)
    (hsmall : Tendsto (fun n : ℕ ↦ chainL1 ((edgeSubstitution σ)^[n] C) / β ^ n) atTop (𝓝 0))
    (i j : Letter) (z : Population) (hoverlap : PositiveParentOverlap ℓ i j z) :
    ∃ (n : ℕ) (e : PositionedLetter), e ∈ occurrences 0 (iterWord σ n [i]) ∧
      e ∈ occurrences ((pushPopulation σ)^[n] z) (iterWord σ n [j]) := by
  by_contra h
  have hdis : DisjointParentDescendants σ i j z :=
    fun n e hi hj ↦ h ⟨n, e, hi, hj⟩
  have hβ : 0 < β := zero_lt_one.trans hPisot.2.1
  obtain ⟨D, _, hD, c, hc, hfast⟩ :=
    fast_cycle_of_disjoint_parents σ β ℓ hβ hℓ i j z hoverlap hdis
  have hDsmall := cycle_small_growth_transfer σ β hPisot hcompare C D hne hC hD hsmall
  have hclim : c ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hDsmall
    (Eventually.of_forall fun n ↦ (le_div_iff₀ (pow_pos hβ n)).mpr (hfast n))
  exact hc.not_ge hclim


end Papers.pisot.Pisot.Native
