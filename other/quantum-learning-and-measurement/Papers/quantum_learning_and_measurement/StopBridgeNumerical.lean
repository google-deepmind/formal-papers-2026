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

public import Papers.quantum_learning_and_measurement.CertUnitary

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `diagValue` is given by `⟪x,T x⟫_ℂ`. -/
def diagValue (T : E →ₗ[ℂ] E) (x : E) := ⟪x,T x⟫_ℂ

theorem four_terms (T : E →ₗ[ℂ] E) (x y : E) :
    (4:ℂ) * ⟪x,T y⟫_ℂ =
      diagValue T (x+y) - diagValue T (x-y) -
      Complex.I * (diagValue T (x + Complex.I • y) - diagValue T (x - Complex.I • y)) := by
  simp only [diagValue,map_add,map_sub,map_smul,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_I]
  linear_combination 2 * ⟪x,T y⟫_ℂ * Complex.I_mul_I -
    2 * ⟪y,T x⟫_ℂ * Complex.I_mul_I

theorem diagonal_scale {T : E →ₗ[ℂ] E} {r : ℝ}
    (ht : ∀ x, ‖x‖ = 1 → ‖diagValue T x‖ ≤ r) (x : E) :
    ‖diagValue T x‖ ≤ r * ‖x‖^2 := by
  by_cases hx : x = 0
  · simp [hx,diagValue]
  let z := (‖x‖ : ℂ)⁻¹ • x
  have hz : ‖z‖ = 1 := norm_smul_inv_norm (𝕜:=ℂ) hx
  have he : (‖x‖ : ℂ) • z = x := smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr hx)) _
  have hd : ‖diagValue T x‖ = ‖diagValue T z‖ * ‖x‖^2 := by
    conv_lhs => rw [← he]
    rw [diagValue,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      diagValue]
    ring
  exact hd.trans_le (mul_le_mul_of_nonneg_right (ht z hz) (sq_nonneg _))

theorem numerical_inner {T : E →ₗ[ℂ] E} {r : ℝ}
    (ht : ∀ x, ‖x‖ = 1 → ‖diagValue T x‖ ≤ r)
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖⟪x,T y⟫_ℂ‖ ≤ 2*r := by
  have hd (z : E) (hz : ‖z‖ = 1) :
      ‖diagValue T (x+z)-diagValue T (x-z)‖ ≤ r*4 := by
    refine (norm_sub_le _ _).trans ((add_le_add (diagonal_scale ht _) (diagonal_scale ht _)).trans
        ?_)
    rw [← mul_add,parallelogram_law_with_norm ℂ,hx,hz]
    norm_num
  have he := hd (Complex.I • y) (by rw [norm_smul,Complex.norm_I,hy,one_mul])
  have hb := norm_sub_le (diagValue T (x+y)-diagValue T (x-y))
    (Complex.I * (diagValue T (x+Complex.I • y)-diagValue T (x-Complex.I • y)))
  rw [← four_terms,norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num,norm_mul,Complex.norm_I,one_mul] at hb
  linarith only [hb,he,hd y hy]

theorem numerical_bound {T : E →ₗ[ℂ] E} {r : ℝ}
    (hr : 0 ≤ r) (ht : ∀ x, ‖x‖ = 1 → ‖diagValue T x‖ ≤ r)
    (y : E) (hy : ‖y‖ = 1) : ‖T y‖ ≤ 2 * r := by
  by_cases hn : T y = 0
  · rw [hn,norm_zero]; positivity
  let z := (‖T y‖ : ℂ)⁻¹ • T y
  have hz : ‖z‖ = 1 := norm_smul_inv_norm (𝕜:=ℂ) hn
  have h := numerical_inner ht z y hz hy
  have hp := norm_ne_zero_iff.mpr hn
  unfold z at h
  rw [inner_smul_left,map_inv₀,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,norm_mul,norm_inv,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),sq,← mul_assoc,inv_mul_cancel₀ hp,one_mul] at h
  exact h

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
