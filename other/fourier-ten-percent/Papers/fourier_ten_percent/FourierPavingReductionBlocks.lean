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

public import Papers.fourier_ten_percent.FourierPavingReductionBernoulli
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! All coefficient blocks of a site-space matrix use the same Bernoulli
selector. Summing the coordinate inclusions and applying a union bound gives
a tail for the full block operator. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierPavingReductionBlocks

open Matrix Finset RandomColorOpenPath FourierPavingReduction FourierPavingReductionEvents
  FourierPavingReductionBernoulli FourierMatrixConcentrationSites
open scoped Matrix Matrix.Norms.L2Operator

variable {C I : Type*} [Fintype C] [Fintype I] [DecidableEq C] [DecidableEq I]

/-- The matrix from the b coefficient coordinates to the a coefficient coordinates. -/
@[expose] def block (A : Matrix (C × I) (C × I) ℂ) (a b : C) : Matrix I I ℂ :=
  fun i j => A (a,i) (b,j)

private def inc (a : C) : Matrix (C × I) I ℂ :=
  fun z i => if z.1 = a then (1 : Matrix I I ℂ) z.2 i else 0

private theorem inc_gram (a : C) :
    (inc (I := I) a)ᴴ * inc (I := I) a = (1 : Matrix I I ℂ) := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, inc, Matrix.one_apply, conjTranspose_apply,
    Finset.sum_ite_irrel, mul_ite, eq_comm]

private theorem norm_inc_le (a : C) : ‖inc (I := I) a‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (inc (I := I) a)
  rw [inc_gram] at h
  have h1 : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by nontriviality Matrix I I ℂ; simp
  nlinarith [norm_nonneg (inc (I := I) a)]

omit [Fintype C] in
private theorem assembled_entry (M : Matrix I I ℂ) (a b c d : C) (i j : I) :
    (inc (I := I) a * M * (inc (I := I) b)ᴴ) (c,i) (d,j) =
      if c = a then (if d = b then M i j else 0) else 0 := by
  by_cases e : c = a <;> by_cases f : d = b <;>
    simp [Matrix.mul_apply, inc, conjTranspose_apply, e, f, Matrix.one_apply]

private theorem assemble (A : Matrix (C × I) (C × I) ℂ) :
    A = ∑ a : C, ∑ b : C, inc (I := I) a * block A a b * (inc (I := I) b)ᴴ := by
  ext ⟨c,i⟩ ⟨d,j⟩
  simp only [Matrix.sum_apply, assembled_entry, block]
  simp [Finset.sum_ite_irrel]

/-- The norm of the full site matrix is bounded by the sum of its coefficient
block norms. The constant depends only on the fixed coefficient space. -/
theorem norm_le_blocks (A : Matrix (C × I) (C × I) ℂ) :
    ‖A‖ ≤ ∑ a : C, ∑ b : C, ‖block A a b‖ := by
  calc
    _ = ‖∑ a : C, ∑ b : C, inc (I := I) a * block A a b * (inc (I := I) b)ᴴ‖ :=
        congrArg norm (assemble A)
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro a _
      apply le_trans (norm_sum_le _ _)
      apply sum_le_sum
      intro b _
      calc
        _ ≤ ‖inc (I := I) a * block A a b‖ * ‖(inc (I := I) b)ᴴ‖ := l2_opNorm_mul _ _
        _ ≤ ‖inc (I := I) a * block A a b‖ :=
            mul_le_of_le_one_right (by rw [l2_opNorm_def]; exact norm_nonneg _) (by
          rw [l2_opNorm_conjTranspose]; exact norm_inc_le b)
        _ ≤ ‖inc (I := I) a‖ * ‖block A a b‖ := l2_opNorm_mul _ _
        _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (norm_inc_le a)

private theorem extract_block (A : Matrix (C × I) (C × I) ℂ) (a b : C) :
    (inc (I := I) a)ᴴ * A * inc (I := I) b = block A a b := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, inc, Matrix.one_apply, conjTranspose_apply,
    mul_ite, ite_mul, Finset.sum_ite_irrel, block, apply_ite (starRingEnd ℂ)]

/-- Taking a coefficient block contracts the full Euclidean operator norm. -/
theorem norm_block_le (A : Matrix (C × I) (C × I) ℂ) (a b : C) : ‖block A a b‖ ≤ ‖A‖ := by
  rw [← extract_block]
  calc
    _ ≤ ‖(inc (I := I) a)ᴴ * A‖ * ‖inc (I := I) b‖ := l2_opNorm_mul _ _
    _ ≤ ‖(inc (I := I) a)ᴴ * A‖ := mul_le_of_le_one_right
      (by rw [l2_opNorm_def]; exact norm_nonneg _) (norm_inc_le _)
    _ ≤ ‖(inc (I := I) a)ᴴ‖ * ‖A‖ := l2_opNorm_mul _ _
    _ ≤ _ := by
      rw [l2_opNorm_conjTranspose]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_inc_le _)

/-- Restrict both site indices while retaining every coefficient coordinate. -/
@[expose] def siteRestrict (A : Matrix (C × I) (C × I) ℂ) (x : I → Bool) :
    Matrix (C × I) (C × I) ℂ :=
  FourierPavingReduction.restrict A (fun z => x z.2) (fun z => x z.2)

omit [Fintype C] [Fintype I] [DecidableEq C] [DecidableEq I] in
private theorem restrict_block (A : Matrix (C × I) (C × I) ℂ) (a b : C) (x : I → Bool) :
    block (siteRestrict A x) a b = FourierPavingReduction.restrict (block A a b) x x := rfl

/-- A common draw serves all coefficient blocks. The union bound uses only the
marginal probability estimates for the individual blocks of this draw. -/
theorem shared_selector_tail (P : Law I Bool) (A : Matrix (C × I) (C × I) ℂ)
    [Nonempty C] {u : ℝ} (B : C → C → ℝ)
    (slices : ∀ a b, mean P (fun x => tail u ‖FourierPavingReduction.restrict (block A a b) x x‖)
      ≤ B a b) :
    mean P (fun x => tail ((Fintype.card C : ℝ)^2 * u) ‖siteRestrict A x‖) ≤ ∑ a, ∑ b, B a b := by
  let U (a b : C) (x : I → Bool) := ‖FourierPavingReduction.restrict (block A a b) x x‖
  have nn (z : ℝ) : 0 ≤ tail u z := by unfold tail; split <;> norm_num
  have point (x : I → Bool) : tail ((Fintype.card C : ℝ)^2*u) ‖siteRestrict A x‖ ≤
      ∑ a, ∑ b, tail u (U a b x) := by
    by_cases e : (Fintype.card C : ℝ)^2*u ≤ ‖siteRestrict A x‖
    · obtain ⟨a,b,large⟩ : ∃ a b, u ≤ U a b x := by
        by_contra! small
        have cap := norm_le_blocks (siteRestrict A x)
        simp_rw [restrict_block] at cap
        have strict : ∑ a, ∑ b, U a b x < ∑ _a : C, ∑ _b : C, u := by
          apply sum_lt_sum_of_nonempty univ_nonempty
          intro a _
          exact sum_lt_sum_of_nonempty univ_nonempty (fun b _ => small a b)
        simp only [sum_const, card_univ, nsmul_eq_mul] at strict
        change ‖siteRestrict A x‖ ≤ ∑ a, ∑ b, U a b x at cap
        nlinarith
      rw [show tail ((Fintype.card C : ℝ)^2*u) ‖siteRestrict A x‖ = 1 from ite_eq_left e]
      calc
        (1:ℝ) = tail u (U a b x) := by simp [tail, large]
        _ ≤ ∑ k, tail u (U a k x) := single_le_sum (fun k _ => nn (U a k x)) (mem_univ b)
        _ ≤ _ := single_le_sum (fun c _ => sum_nonneg (fun k _ => nn (U c k x))) (mem_univ a)
    · rw [show tail ((Fintype.card C : ℝ)^2*u) ‖siteRestrict A x‖ = 0 from ite_eq_right e]
      exact sum_nonneg fun a _ => sum_nonneg fun b _ => nn _
  calc
    _ ≤ mean P (fun x => ∑ a, ∑ b, tail u (U a b x)) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (point x) (mass_nonneg P x)
    _ = ∑ a, ∑ b, mean P (fun x => tail u (U a b x)) := by
      simp only [mean, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ ≤ _ := sum_le_sum fun a _ => sum_le_sum fun b _ => slices a b

/-- The finite paving bound for the packed coefficient-site operator under
one Bernoulli draw per site, allowing all within-site coefficient dependence. -/
theorem block_paving [Nonempty C] (A : Matrix (C × I) (C × I) ℂ)
    (zeroSiteDiag : ∀ a b i, A (a, i) (b, i) = 0) {μ K θ u s t : ℝ}
    (entries : ∀ a b i j, ‖A (a, i) (b, j)‖ ≤ μ) (hK : ‖A‖ ≤ K)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hu : 0 < u) (hs : 0 < s) (ht : 0 < t)
    (threshold : θ * K ^ 2 + t ≤ (u / 8) ^ 2) (p : ℕ) (hp : 0 < p) :
    mean (selectorLaw I hθ hθ')
      (fun x => tail ((Fintype.card C : ℝ)^2*u) ‖siteRestrict A x‖) ≤
      (Fintype.card C : ℝ)^2 * (8*K *
        ((Fintype.card I : ℝ)*(2*p*(4*(θ*K^2+s)*K^2))^p/t^(2*p) +
         (Fintype.card I : ℝ)*((2*p*(4*μ^2*K^2))^p/s^(2*p)))/u) := by
  let R := (Fintype.card I : ℝ)*(2*p*(4*(θ*K^2+s)*K^2))^p/t^(2*p) +
    (Fintype.card I : ℝ)*((2*p*(4*μ^2*K^2))^p/s^(2*p))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have slices (a b : C) :=
    principal_paving (block A a b) (zeroSiteDiag a b)
      (entries a b) ((norm_block_le A a b).trans hK) hθ hθ' hu hs ht threshold p hp
  have bound (a b : C) : 8*‖block A a b‖*R/u ≤ 8*K*R/u := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((norm_block_le A a b).trans hK) (by norm_num)) hR) hu.le
  have h := shared_selector_tail (selectorLaw I hθ hθ') A (fun _ _ => 8*K*R/u)
    (fun a b => (slices a b).trans (bound a b))
  simpa only [sum_const, card_univ, nsmul_eq_mul, pow_two, mul_assoc, R] using h

end FourierPavingReductionBlocks

end

end Papers.fourier_ten_percent
