/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierMatrixConcentrationColumns
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Positivity

/-! Finite same-selector random paving for a zero-diagonal complex matrix.
The estimate uses two applications of finite-product matrix concentration,
one to each scalar column energy, and one to the row-restricted Gram matrix. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierPavingReductionBernoulli

open Matrix Finset RandomColorOpenPath RandomHermitianGap
  FourierMatrixConcentrationSites FourierMatrixConcentrationColumns
  FourierPavingReduction FourierPavingReductionEvents
open scoped Classical ComplexOrder ComplexConjugate Matrix Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- One column of the matrix after retaining the rows prescribed by x. -/
def column (A : Matrix I I ℂ) (x : I → Bool) (j : I) : Matrix I Unit ℂ :=
  fun i _ => if x i then A i j else 0

omit [DecidableEq I] in
/-- The leverage of a row-restricted column is its scalar energy. -/
theorem column_leverage (A : Matrix I I ℂ) (x : I → Bool) (j : I) :
    ‖(column A x j)ᴴ * column A x j‖ = columnEnergy A x j := by
  let c := columnEnergy A x j
  have form : (column A x j)ᴴ * column A x j = (c : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    ext i k
    cases i
    cases k
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.mul_apply, conjTranspose_apply, c, columnEnergy, Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    cases h : x i <;> simp [column, h, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  have pos : 0 ≤ c := sum_nonneg fun i _ => by cases h : x i <;> simp [sq_nonneg]
  rw [form, norm_smul]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg pos, c]

omit [DecidableEq I] in
/-- The selected sum of column outer products is the literal restricted matrix Gram. -/
theorem selected_gram (A : Matrix I I ℂ) (x y : I → Bool) :
    selectedCapture (column A x) y = restrict A x y * (restrict A x y)ᴴ := by
  ext i k
  simp only [selectedCapture, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
  apply sum_congr rfl
  intro j _
  cases hj : y j <;> cases hi : x i <;> cases hk : x k <;>
    simp [hj, hi, hk, FourierPavingReduction.restrict, Matrix.mul_apply, column,
        conjTranspose_apply]

private theorem gram_norm (B : Matrix I I ℂ) : ‖B * Bᴴ‖ = ‖B‖^2 := by
  simpa only [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, pow_two] using
    l2_opNorm_conjTranspose_mul_self Bᴴ

private theorem total_capture (A : Matrix I I ℂ) (x : I → Bool) {K : ℝ} (hK : ‖A‖ ≤ K) :
    (((K^2 : ℝ) : ℂ) • (1 : Matrix I I ℂ) -
      ∑ j, column A x j * (column A x j)ᴴ).PosSemidef := by
  let B := restrict A x (fun _ => true)
  have allCols : ∑ j, column A x j * (column A x j)ᴴ = B * Bᴴ := by
    simpa [selectedCapture, B] using selected_gram A x (fun _ => true)
  have normB : ‖B‖ ≤ K := (norm_restrict_le _ _ _).trans hK
  have bound : ‖-(B*Bᴴ)‖ ≤ K^2 := by
    rw [norm_neg, gram_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) normB _
  have cap := positive_shift (posSemidef_self_mul_conjTranspose B).isHermitian.neg bound
  rw [allCols]
  simpa only [shift, sub_eq_add_neg, add_comm] using cap

/-- Conditional tail for the operator norm after the independent column selection. -/
theorem conditional_tail (A : Matrix I I ℂ) (x : I → Bool) {κ K θ u t : ℝ}
    (hκ : 0 ≤ κ) (hK : ‖A‖ ≤ K) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (good : ∀ j, columnEnergy A x j ≤ κ)
    (hu : 0 ≤ u) (ht : 0 < t) (threshold : θ*K^2 + t ≤ u^2)
    (p : ℕ) (hp : 0 < p) :
    mean (selectorLaw I hθ hθ') (fun y => tail u ‖restrict A x y‖) ≤
      (Fintype.card I : ℝ) * (2*p*(4*κ*K^2))^p / t^(2*p) := by
  let P := selectorLaw I hθ hθ'
  have lev (j : I) : ‖(column A x j)ᴴ * column A x j‖ ≤ κ := by
    rw [column_leverage]; exact good j
  have cap := capture_norm_tail (column A x) hκ (sq_nonneg K) hθ hθ' lev
    (total_capture A x hK) p hp ht
  have cap' : (∑ y ∈ univ.filter (fun y : I → Bool => θ*K^2+t ≤
      ‖selectedCapture (column A x) y‖), mass P y) ≤ _ :=
    (le_of_eq (sum_congr (by ext; simp) (fun _ _ => rfl))).trans cap
  rw [mean_tail]
  apply le_trans _ cap'
  apply sum_le_sum_of_subset_of_nonneg
  · intro y hy
    have hy' := (mem_filter.mp hy).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [selected_gram, gram_norm]
    exact threshold.trans (pow_le_pow_left₀ hu hy' _)
  · intro y _ _
    exact mass_nonneg P y

/-- Same Bernoulli selector on both sides. The hypotheses consist of a
zero diagonal, bounds on matrix entries and operator norm, the Bernoulli
parameter, and scalar thresholds. All concentration and decoupling
estimates are proved for this finite probability law. -/
theorem principal_paving (A : Matrix I I ℂ) (hdiag : ∀ i, A i i = 0)
    {μ K θ u s t : ℝ} (entries : ∀ i j, ‖A i j‖ ≤ μ) (hK : ‖A‖ ≤ K)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hu : 0 < u) (hs : 0 < s) (ht : 0 < t)
    (threshold : θ*K^2 + t ≤ (u/8)^2) (p : ℕ) (hp : 0 < p) :
    mean (selectorLaw I hθ hθ') (fun x => tail u ‖restrict A x x‖) ≤
      8 * ‖A‖ * ((Fintype.card I : ℝ) * (2*p*(4*(θ*K^2+s)*K^2))^p / t^(2*p) +
      (Fintype.card I : ℝ) * ((2*p*(4*μ^2*K^2))^p / s^(2*p))) / u := by
  let P := selectorLaw I hθ hθ'
  have single (j : I) := single_column_tail A j (fun i => entries i j) hK hθ hθ' p hp hs
  have condition (x : I → Bool) (hx : ∀ j, columnEnergy A x j < θ*K^2+s) :=
    conditional_tail A x (by positivity : 0 ≤ θ*K^2+s) hK hθ hθ'
      (fun j => (hx j).le) (by positivity : 0 ≤ u/8) ht threshold p hp
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    principal_tail P A hdiag (columnEnergy A) hu (by positivity)
      (fun _ => (2*p*(4*μ^2*K^2))^p / s^(2*p)) single condition

end FourierPavingReductionBernoulli

end

end Papers.fourier_ten_percent
