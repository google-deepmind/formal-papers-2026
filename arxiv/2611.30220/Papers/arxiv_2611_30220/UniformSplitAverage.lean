/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.UniformSplitTable
public import Papers.arxiv_2611_30220.FixedMarginalSlope
public import Papers.arxiv_2611_30220.ErrorCurveMonotonicity

/-! The product spectrum gains at least as much subentropy as a single-coordinate split. -/
public section
noncomputable section
open Set
open scoped BigOperators

namespace Papers.arxiv_2611_30220.Ancilla
open Papers.arxiv_2611_30220.ClassicalCurve
open Papers.arxiv_2611_30220.ConditionalContinuity (splitSlope splitPrior splitTable
  splitPrior_increment splitPrior_probability)
open Representations

private theorem uniform_simplex (C : Type*) [Fintype C] [Nonempty C] :
    (fun _ : C ↦ 1 / (Fintype.card C : ℝ)) ∈ Set.range (simplexCoordinates C) := by
  exact mem_simplexWeights.mpr ⟨fun _ ↦ by positivity, by simp [Fintype.card_ne_zero]⟩

/-- At a uniform ancillary prior, splitting off mass from any one coordinate gives the same
increment. Concavity bounds it above by the increment of the average product table. -/
theorem uniform_split_le_product (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (m : ℕ) (i₀ : C) {e : ℝ} (he : e ∈ Icc 0 (1 / (Fintype.card C : ℝ))) :
    e * splitSlope (fun _ : C ↦ 1 / (Fintype.card C : ℝ)) i₀ e ≤
      classicalSubentropy (fun z : C × Option (Fin (m + 1)) ↦
        extremalVector m e z.2 * (1 / (Fintype.card C : ℝ))) -
      classicalSubentropy (fun z : C × Option (Fin (m + 1)) ↦
        extremalVector m 0 z.2 * (1 / (Fintype.card C : ℝ))) := by
  classical
  let w (_ : C) := 1 / (Fintype.card C : ℝ)
  let wt (_ : C × Fin (m + 1)) := 1 / (Fintype.card (C × Fin (m + 1)) : ℝ)
  let p (u : C × Fin (m + 1)) := splitPrior none (some u.2) w u.1 e
  let prodP (r : ℝ) (z : C × Option (Fin (m + 1))) := extremalVector m r z.2 * w z.1
  have hw : w ∈ Set.range (simplexCoordinates C) := uniform_simplex C
  have hwt : wt ∈ Set.range (simplexCoordinates (C × Fin (m + 1))) := uniform_simplex _
  obtain ⟨hwt_nonneg, hwt_sum⟩ := mem_simplexWeights.mp hwt
  have hp (u : C × Fin (m + 1)) : p u ∈ Set.range (simplexCoordinates (C × Option (Fin (m + 1)))) :=
    splitPrior_probability none (some u.2) (by simp) hw u.1 he
  have hbase (u : C × Fin (m + 1)) : splitPrior none (some u.2) w u.1 0 = prodP 0 := by
    funext ⟨j, x⟩
    cases x <;> simp [prodP, splitPrior, splitTable, extremalVector]
  have hval (u : C × Fin (m + 1)) :
      classicalSubentropy (p u) = classicalSubentropy (prodP 0) + e * splitSlope w i₀ e := by
    have h := splitPrior_increment none (some u.2) (by simp) hw u.1 he
    rw [hbase u] at h
    change classicalSubentropy (p u) - classicalSubentropy (prodP 0) = e * splitSlope w i₀ e at h
    linarith
  have hj := (classical_subentropy_concave (i₀, (none : Option (Fin (m + 1))))).le_map_sum
    (t := Finset.univ) (w := wt) (p := p) (fun u _ ↦ hwt_nonneg u) hwt_sum (fun u _ ↦ hp u)
  have havg : (∑ u, wt u • p u) = prodP e := uniform_split_table_average C m e
  rw [havg] at hj
  simp_rw [hval, smul_eq_mul] at hj
  rw [← Finset.sum_mul, hwt_sum, one_mul] at hj
  change e * splitSlope w i₀ e ≤ classicalSubentropy (prodP e) - classicalSubentropy (prodP 0)
  linarith

end Papers.arxiv_2611_30220.Ancilla
