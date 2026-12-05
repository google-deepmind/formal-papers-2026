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

public import Papers.fourier_ten_percent.FourierMatrixConcentrationSites
public import Papers.fourier_ten_percent.FourierPavingReductionEvents
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith

/-! A Bernoulli restriction of the rows of a bounded complex matrix. Its
individual column energies concentrate under a uniform bound on the entries. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierMatrixConcentrationColumns

open Matrix Finset RandomColorOpenPath RandomHermitianGap FourierMatrixConcentrationSites
  FourierPavingReduction FourierPavingReductionEvents
open scoped ComplexOrder ComplexConjugate Matrix Matrix.Norms.L2Operator Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Squared Euclidean norm of column j after selecting rows. -/
def columnEnergy (A : Matrix I I ℂ) (σ : I → Bool) (j : I) : ℝ :=
  ∑ i, if σ i then ‖A i j‖^2 else 0

theorem column_sq_le (A : Matrix I I ℂ) (j : I) :
    ∑ i, ‖A i j‖^2 ≤ ‖A‖^2 := by
  have hc := positive_shift ((posSemidef_conjTranspose_mul_self A).isHermitian.neg)
    (show ‖-(Aᴴ*A)‖ ≤ ‖A‖^2 by simp [l2_opNorm_conjTranspose_mul_self,pow_two])
  have diag := (Complex.le_def.mp (hc.2 (Pi.single j 1))).1
  simp only [shift,mulVec_single_one, ←Pi.single_star, star_one, single_dotProduct, one_mul,
    Matrix.transpose_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul,
    mul_one, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.zero_re, Matrix.mul_apply,
    conjTranspose_apply, RCLike.star_def, ←Complex.normSq_eq_conj_mul_self, Complex.re_sum,
    Complex.normSq_eq_norm_sq] at diag
  linarith

private def scalarFrame (z : ℂ) : Matrix Unit Unit ℂ := z • 1

private theorem scalar_right (z : ℂ) :
    scalarFrame z * (scalarFrame z)ᴴ = ((‖z‖^2:ℝ):ℂ) • (1:Matrix Unit Unit ℂ) := by
  ext i j
  cases i
  cases j
  simp [scalarFrame,mul_apply,Complex.sq_norm,Complex.mul_conj]

private theorem scalar_left (z : ℂ) :
    (scalarFrame z)ᴴ * scalarFrame z = ((‖z‖^2:ℝ):ℂ) • (1:Matrix Unit Unit ℂ) := by
  ext i j
  cases i
  cases j
  simp [scalarFrame,mul_apply,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]

private theorem norm_scalar (x : ℝ) (hx : 0 ≤ x) :
    ‖(x:ℂ) • (1:Matrix Unit Unit ℂ)‖ = x := by
  simp [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]

/-- The failure probability for the energy of one specified column. -/
theorem single_column_tail (A : Matrix I I ℂ) (j : I) {μ K θ t : ℝ}
    (hm : ∀ i, ‖A i j‖ ≤ μ) (hK : ‖A‖ ≤ K) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (p : ℕ) (hp : 0 < p) (ht : 0 < t) :
    mean (selectorLaw I hθ hθ') (fun σ => tail (θ*K^2+t) (columnEnergy A σ j)) ≤
      (2*p*(4*μ^2*K^2))^p / t^(2*p) := by
  let F (i : I) := scalarFrame (A i j)
  have leverage (i : I) : ‖(F i)ᴴ * F i‖ ≤ μ^2 := by
    rw [show (F i)ᴴ * F i = _ from scalar_left _,norm_scalar _ (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm i) _
  have hcol : ∑ i, ‖A i j‖^2 ≤ K^2 := (column_sq_le A j).trans
    (pow_le_pow_left₀ (norm_nonneg _) hK _)
  have capture : (((K^2:ℝ):ℂ) • (1:Matrix Unit Unit ℂ) - ∑ i, F i*(F i)ᴴ).PosSemidef := by
    simp only [F,scalar_right,←sum_smul,←sub_smul,←Complex.ofReal_sum,←Complex.ofReal_sub]
    exact RandomColorVariance.nonnegative_smul PosSemidef.one (sub_nonneg.mpr hcol)
  have eval (σ : I → Bool) : ‖selectedCapture F σ‖ = columnEnergy A σ j := by
    have form : selectedCapture F σ = (columnEnergy A σ j : ℂ) • (1:Matrix Unit Unit ℂ) := by
      simp only [selectedCapture,F,scalar_right,columnEnergy,Complex.ofReal_sum,sum_smul]
      apply sum_congr rfl
      intro i _
      cases hi : σ i <;> simp
    rw [form,norm_scalar]
    exact sum_nonneg fun i _ => by cases hi : σ i <;> simp [sq_nonneg]
  have h := capture_norm_tail F (sq_nonneg μ) (sq_nonneg K) hθ hθ' leverage capture p hp ht
  simp only [eval,Fintype.card_unit,Nat.cast_one,one_mul] at h
  rw [mean_tail]
  apply le_trans _ h
  apply le_of_eq
  exact sum_congr (by ext; simp) fun _ _ => rfl

end FourierMatrixConcentrationColumns

end

end Papers.fourier_ten_percent
