/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.PosteriorStability

/-!
# The posterior variance identity in Section 3.5

The squared deviation in Proposition 12 splits into imbalance among unselected labels and
variation in the posterior error across outcomes. Adapted from the author's Lean companion
to arXiv:2611.30220v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.PosteriorStability

open Matrix Representations ClassicalCurve StrongConcavity Measurement Quadratic
open scoped BigOperators ComplexOrder MatrixOrder

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- At one outcome, the centered tail has zero sum, so the cross term vanishes.
The reference error `e` is arbitrary. -/
theorem posterior_deviation_at_label (m : ℕ) (hn : Fintype.card X = m + 2)
    (b : X → ℝ) (hb : b ∈ Set.range (simplexCoordinates X)) (i : X) (e : ℝ) :
    let n := (Fintype.card X : ℝ)
    let err := 1 - b i
    energy (b - target m i e) =
      (∑ x ∈ Finset.univ.erase i, (b x - err / (n - 1)) ^ 2) + n / (n - 1) * (err - e) ^ 2 := by
  rw [mem_simplexWeights] at hb
  let T := Finset.univ.erase i
  let k : ℝ := (m + 1 : ℕ)
  let err := 1 - b i
  have hk : k ≠ 0 := by dsimp [k]; positivity
  have hn' : (Fintype.card X : ℝ) = k + 1 := by rw [hn]; dsimp [k]; push_cast; ring
  have hcard : (T.card : ℝ) = k := by
    dsimp [T, k]
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hn]
    rfl
  have hmass : ∑ x ∈ T, b x = err := by
    have h := Finset.sum_erase_add Finset.univ b (Finset.mem_univ i)
    rw [hb.2] at h
    change (∑ x ∈ T, b x) + b i = 1 at h
    dsimp [err]
    linarith
  have hcenter : ∑ x ∈ T, (b x - err / k) = 0 := by
    rw [Finset.sum_sub_distrib, hmass, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp
    ring
  let shift := (err - e) / k
  have expand (x : X) : (b x - e / k) ^ 2 =
      (b x - err / k) ^ 2 + 2 * shift * (b x - err / k) + shift ^ 2 := by
    dsimp [shift]
    ring
  have htail : ∑ x ∈ T, (b x - e / k) ^ 2 =
      (∑ x ∈ T, (b x - err / k) ^ 2) + k * shift ^ 2 := by
    simp_rw [expand]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcenter, mul_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul, hcard]
  have splitEnergy : energy (b - target m i e) = (∑ x ∈ T, (b x - e / k) ^ 2) + (err - e) ^ 2 := by
    unfold energy
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro x hx
      simp only [Pi.sub_apply, target, ite_eq_right (Finset.mem_erase.mp hx).1, k]
    · simp only [Pi.sub_apply, target, ↓reduceIte, err]
      ring
  have hfactor : k * shift ^ 2 + (err - e) ^ 2 = (k + 1) / k * (err - e) ^ 2 := by
    dsimp [shift]
    field_simp
    ring
  dsimp only
  rw [hn', add_sub_cancel_right, splitEnergy, htail, add_assoc, hfactor]

variable {B Y : Type*} [Fintype B] [DecidableEq B] [Fintype Y]

open scoped Classical in
/-- Outcome-weighted squared deviations from the mean among the unselected labels. -/
@[expose] def tailImbalance (A : X → Matrix B B ℂ) (F : Y → Matrix B B ℂ) (j : Y → X) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < outcome A (F y)),
    outcome A (F y) * ∑ x ∈ Finset.univ.erase (j y),
      (posterior A (F y) x - (1 - posterior A (F y) (j y)) / (Fintype.card X - 1 : ℝ)) ^ 2

open scoped Classical in
/-- Outcome-weighted variance of the error for the decision rule `j`. -/
@[expose] def posteriorErrorVariance (A : X → Matrix B B ℂ) (F : Y → Matrix B B ℂ)
    (j : Y → X) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < outcome A (F y)),
    outcome A (F y) * (1 - posterior A (F y) (j y) - posteriorDecisionError A F j) ^ 2

/-- The variance decomposition following Proposition 12, for every finite POVM and every
decision rule. Both sums use only outcomes of positive Born probability. -/
theorem measurement_posterior_variance (m : ℕ) (hn : Fintype.card X = m + 2)
    (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef)
    (F : Y → Matrix B B ℂ) (hF : QuantumCounterexample.IsPOVM F) (j : Y → X) :
    let n := (Fintype.card X : ℝ)
    posteriorDeviation m A F j (posteriorDecisionError A F j) =
      tailImbalance A F j + n / (n - 1) * posteriorErrorVariance A F j := by
  dsimp only
  unfold posteriorDeviation tailImbalance posteriorErrorVariance
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  have hpos : 0 < outcome A (F y) := (Finset.mem_filter.mp hy).2
  have hb : posterior A (F y) ∈ Set.range (simplexCoordinates X) := by
    rw [← posterior_effect A hA]
    apply mem_simplexWeights.mpr
    exact labelPosterior_probability _ ((hF.1 y).conjTranspose_mul_mul_same _)
      ((mass_effect A hA _).symm ▸ hpos)
  rw [posterior_deviation_at_label m hn _ hb (j y) (posteriorDecisionError A F j)]
  ring

open scoped Classical in
omit [DecidableEq X] in
/-- For normalized blocks, the central variance equals the second moment minus the squared mean. -/
theorem measurement_error_variance_eq_second_moment (A : X → Matrix B B ℂ)
    (hA : ∀ x, (A x).PosSemidef) (ht : (∑ x, A x).trace = 1)
    (F : Y → Matrix B B ℂ) (hF : QuantumCounterexample.IsPOVM F) (j : Y → X) :
    let q y := outcome A (F y)
    let err y := 1 - posterior A (F y) (j y)
    posteriorErrorVariance A F j =
      (∑ y ∈ Finset.univ.filter (fun y ↦ 0 < q y), q y * (err y) ^ 2) -
        (posteriorDecisionError A F j) ^ 2 := by
  intro q err
  let S := Finset.univ.filter (fun y ↦ 0 < q y)
  let e := posteriorDecisionError A F j
  have hq y : 0 ≤ q y := by
    rw [show q y = mass (effectGram A (F y)) from (mass_effect A hA _).symm]
    exact mass_nonneg _ ((hF.1 y).conjTranspose_mul_mul_same _)
  have hsum : ∑ y ∈ S, q y = 1 :=
    (Finset.sum_filter_of_ne (fun y _ hy ↦ lt_of_le_of_ne (hq y) (Ne.symm hy))).trans
      (sum_outcomes A ht F hF)
  have hmean : ∑ y ∈ S, q y * err y = e := rfl
  change (∑ y ∈ S, q y * (err y - e) ^ 2) = (∑ y ∈ S, q y * (err y) ^ 2) - e ^ 2
  have expand y : q y * (err y - e) ^ 2 =
      q y * (err y) ^ 2 - (q y * err y) * (2 * e) + q y * e ^ 2 := by ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    hmean, hsum]
  ring

/-- Proposition 12 bounds the imbalance and the scaled variance separately, with the same
coefficient as in the bound on their sum. -/
theorem posterior_variance_component_bounds (m : ℕ) (hn : Fintype.card X = m + 2)
    (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef) (ht : (∑ x, A x).trace = 1)
    (F : Y → Matrix B B ℂ) (hF : QuantumCounterexample.IsPOVM F) (j : Y → X) :
    let n := (Fintype.card X : ℝ)
    let e := posteriorDecisionError A F j
    let bound := (6 - 4 / n) * (phi m e - conditionalQ A)
    tailImbalance A F j ≤ bound ∧ n / (n - 1) * posteriorErrorVariance A F j ≤ bound := by
  have h := (measurement_posterior_stability m hn A hA ht F hF j).1
  rw [measurement_posterior_variance m hn A hA F hF j] at h
  have hi : 0 ≤ tailImbalance A F j := Finset.sum_nonneg fun y hy ↦
    mul_nonneg (Finset.mem_filter.mp hy).2.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hv : 0 ≤ posteriorErrorVariance A F j := Finset.sum_nonneg fun y hy ↦
    mul_nonneg (Finset.mem_filter.mp hy).2.le (sq_nonneg _)
  have hn' : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast (show 2 ≤ Fintype.card X by omega)
  have hc : 0 ≤ (Fintype.card X : ℝ) / (Fintype.card X - 1 : ℝ) :=
    div_nonneg (by positivity) (by linarith)
  exact ⟨(le_add_of_nonneg_right (mul_nonneg hc hv)).trans h, (le_add_of_nonneg_left hi).trans h⟩

end Papers.arxiv_2611_30220.PosteriorStability
