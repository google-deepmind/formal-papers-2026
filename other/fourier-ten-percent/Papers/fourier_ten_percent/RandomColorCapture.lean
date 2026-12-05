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

public import Papers.fourier_ten_percent.RandomColorVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Matrix Bernstein parameters for the positive, uncolored window capture
in a Bernoulli revelation batch. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace RandomColorCapture
open Matrix Finset RandomColorVariance RandomColorOpenPath
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I D H : Type*} [Fintype I] [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H]

/-- The Bernoulli mass of a Boolean capture outcome. -/
@[expose] def captureP (θ : ℝ) (b : Bool) : ℝ := if b then θ else 1-θ

/-- The centered contribution of a single frame to the capture matrix. -/
@[expose] def difference (F : Matrix H D ℂ) (θ : ℝ) (b : Bool) : Matrix H H ℂ :=
  (((if b then 1 else 0)-θ:ℝ):ℂ) • (F*Fᴴ)

omit [Fintype H] [DecidableEq D] [DecidableEq H] in
theorem capture_mean_zero (F : Matrix H D ℂ) (θ : ℝ) :
    ∑ b:Bool,(captureP θ b:ℂ) • difference F θ b=0 := by
  simp only [Fintype.sum_bool,captureP,difference,Bool.false_eq_true,ite_false,ite_true,zero_sub,
    Complex.ofReal_zero,Complex.ofReal_sub,Complex.ofReal_one,
        smul_smul,←add_smul]
  rw [show (θ:ℂ)*(1-θ)+(1-θ)*(-θ)=0 by ring,zero_smul]

omit [DecidableEq D] in
theorem capture_second (F : Matrix H D ℂ) (θ : ℝ) :
    ∑ b:Bool,(captureP θ b:ℂ) • (difference F θ b)^2 =
      ((θ*(1-θ):ℝ):ℂ) • (F*Fᴴ)^2 := by
  simp only [Fintype.sum_bool,captureP,difference,Bool.false_eq_true,ite_false,ite_true,zero_sub,
    Complex.ofReal_zero,Complex.ofReal_sub,Complex.ofReal_one,
        Complex.ofReal_mul,pow_two,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,←add_smul]
  congr 1
  ring

theorem capture_cap (F : Matrix H D ℂ) {θ ℓ : ℝ} (θ₀ : 0 ≤ θ) (θ₁ : θ ≤ 1)
    (leverage : ‖Fᴴ * F‖ ≤ ℓ) (b : Bool) : ‖difference F θ b‖≤ℓ := by
  have length : ‖F*Fᴴ‖=‖Fᴴ*F‖ := by
    have eq := l2_opNorm_conjTranspose_mul_self Fᴴ
    simpa only [conjTranspose_conjTranspose,l2_opNorm_conjTranspose,
        l2_opNorm_conjTranspose_mul_self]
      using eq
  unfold difference
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,length]
  have coeff : |(if b then 1 else 0)-θ|≤1 := by
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> apply abs_le.mpr <;>
      constructor <;> linarith
  exact (mul_le_of_le_one_left (norm_nonneg _) coeff).trans leverage

/-- Exact Bernoulli covariance and variance parameter, under the actual
compressed-site leverage and eligible-site capture bounds. -/
theorem capture_variance (F : I → Matrix H D ℂ) {ℓ θ : ℝ} (θ₀ : 0 ≤ θ) (θ₁ : θ ≤ 1) (ℓ₀ : 0 ≤ ℓ)
    (leverage : ∀ i, ‖(F i)ᴴ * F i‖ ≤ ℓ) (capture : (1 - ∑ i, F i * (F i)ᴴ).PosSemidef) :
    ‖∑ i,∑ b:Bool,(captureP θ b:ℂ) • (difference (F i) θ b)^2‖ ≤ θ*(1-θ)*ℓ := by
  let P : Law I Unit := ⟨fun _ _ => 1,fun _ _ => zero_le_one,fun _ => by simp⟩
  have normId : ‖(1:Matrix D D ℂ)‖≤(1:ℝ) := by
    nontriviality Matrix D D ℂ
    simp
  have cap := total_variance F P (fun _ _ => (1:Matrix D D ℂ)) (fun _ _ => isHermitian_one)
    (mul_nonneg θ₀ (sub_nonneg.mpr θ₁)) ℓ₀ (fun _ _ => normId) leverage capture
  simp only [P,Fintype.sum_unique,Complex.ofReal_one,one_smul,Matrix.mul_one,one_pow,one_mul] at cap
  simp_rw [capture_second]
  refine norm_le_of_psd_cap ?_ (mul_nonneg (mul_nonneg θ₀ (sub_nonneg.mpr θ₁)) ℓ₀) cap
  apply positive_sum
  intro i
  apply nonnegative_smul _ (mul_nonneg θ₀ (sub_nonneg.mpr θ₁))
  exact (posSemidef_self_mul_conjTranspose _).pow 2

end RandomColorCapture

end

end Papers.fourier_ten_percent
