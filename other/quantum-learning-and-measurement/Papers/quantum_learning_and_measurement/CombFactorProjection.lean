/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.CombFactorSeries

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rank-one projection and the change in squared coefficient norms
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Topology ComplexConjugate

variable {I R : Type} [Fintype R]

theorem kernel_projection {A : Matrix I R ℂ} {x : R → ℂ} (hx : x ≠ 0)
    (h : A *ᵥ x = 0) :
    ∃ P : Matrix R R ℂ, Pᴴ = P ∧ P * P = P ∧ A * P = 0 ∧ P *ᵥ x = x := by
  let d := star x ⬝ᵥ x
  have hd : d ≠ 0 := mt dotProduct_star_self_eq_zero.mp hx
  have hs : star d = d := by unfold d; rw [← star_dotProduct]
  let P := d⁻¹ • vecMulVec x (star x)
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · rw [conjTranspose_smul, star_inv₀, hs, conjTranspose_vecMulVec, star_star]
  · unfold P
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
      smul_smul d⁻¹ d, inv_mul_cancel₀ hd, one_smul]
  · rw [Matrix.mul_smul, mul_vecMulVec, h]
    ext i j
    simp [vecMulVec]
  · rw [Matrix.smul_mulVec, vecMulVec_mulVec]
    funext i
    change d⁻¹ * (x i * d) = x i
    rw [mul_comm (x i), inv_mul_cancel_left₀ hd]

variable [Fintype I]

theorem frob_difference (X Y : Matrix I R ℂ) (a : ℂ) :
    ‖X - a • Y‖^2 - ‖Y - conj a • X‖^2 = (1 - ‖a‖^2) * (‖X‖^2 - ‖Y‖^2) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_sub, ← frob_trace, ← frob_trace, ← frob_trace, ← frob_trace,
    Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_conj,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    trace_sub, trace_smul, smul_eq_mul]
  ring

omit [Fintype I] in
theorem orthogonal_gram {X Y : Matrix I R ℂ} {P : Matrix R R ℂ}
    (hp : Pᴴ = P) (hx : X * P = 0) (hy : Y * P = Y) :
    (X + Y) * (X + Y)ᴴ = X * Xᴴ + Y * Yᴴ := by
  have h : X * Yᴴ = 0 := by
    calc
      X * Yᴴ = X * (Y * P)ᴴ := by rw [hy]
      _ = 0 := by rw [conjTranspose_mul, hp, ← Matrix.mul_assoc, hx, Matrix.zero_mul]
  have h' := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at h'
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h, h',
    add_zero, zero_add]

theorem orthogonal_norm {X Y : Matrix I R ℂ} {P : Matrix R R ℂ}
    (hp : Pᴴ = P) (hx : X * P = 0) (hy : Y * P = Y) :
    ‖X + Y‖^2 = ‖X‖^2 + ‖Y‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← frob_trace, ← frob_trace, ← frob_trace,
    orthogonal_gram hp hx hy, trace_add]

omit [Fintype I] in
theorem reflected_gram {Q : ℕ → Matrix I R ℂ} {a : ℂ} {L : ℕ}
    (h : series L Q a = 0) (z : ℂ) (hz : ‖z‖ = 1) :
    series L (reflect L Q a) z * (series L (reflect L Q a) z)ᴴ =
      series L Q z * (series L Q z)ᴴ := by
  rw [series_reflect h, series_factor h, conjTranspose_smul, conjTranspose_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    smul_smul, smul_smul, Complex.star_def, reflection_norm z a hz]

theorem reflected_norm {Q : ℕ → Matrix I R ℂ} {L n : ℕ} (hn : n < L) (a : ℂ) :
    ‖Q n‖^2 - ‖reflect L Q a n‖^2 =
      (1 - ‖a‖^2) * (‖tail L Q a n‖^2 - ‖tail L Q a (n+1)‖^2) := by
  have h := frob_difference (tail L Q a n) (tail L Q a (n+1)) a
  rw [show tail L Q a n - a • tail L Q a (n+1) = Q n by
    rw [tail_step hn, add_sub_cancel_right]] at h
  exact h

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
