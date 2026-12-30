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

public import Papers.quantum_learning_and_measurement.StopBridgeModeWeights

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

namespace Quadratures
variable {n m : ℕ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem joint_bound (z w u v : E) (hz : (⟪z, w⟫_ℂ).im = 0) :
    (⟪z,u-v⟫_ℂ).re + (⟪w,Complex.I • (u+v)⟫_ℂ).re ≤
      Real.sqrt (‖z‖^2 + ‖w‖^2) * (‖u‖+‖v‖) := by
  have hm : ‖z - Complex.I • w‖^2 = ‖z‖^2 + ‖w‖^2 := by
    simp [norm_sub_sq (𝕜:=ℂ),inner_smul_right,norm_smul,hz]
  have hp : ‖z + Complex.I • w‖^2 = ‖z‖^2 + ‖w‖^2 := by
    simp [norm_add_sq (𝕜:=ℂ),inner_smul_right,norm_smul,hz]
  have h₁ := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) (z - Complex.I • w) u)
  have h₂ := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) (z + Complex.I • w) (-v))
  rw [← Real.sqrt_sq (norm_nonneg (z - Complex.I • w)),hm] at h₁
  rw [← Real.sqrt_sq (norm_nonneg (z + Complex.I • w)),hp,norm_neg] at h₂
  refine le_trans (le_of_eq ?_) ((add_le_add h₁ h₂).trans_eq (mul_add _ _ _).symm)
  simp [inner_sub_right,inner_add_right,inner_smul_right,inner_add_left,inner_sub_left,
    inner_smul_left]
  ring

/-- `optimum` is given by `n / (2*(m:ℝ)^2*(n+1))`. -/
def optimum (n m : ℕ) : ℝ := n / (2*(m:ℝ)^2*(n+1))

theorem aggregate (hm : 0 < m) {x y s t : ℝ}
    (hr : n * (x + y) ^ 2 ≤ (n : ℝ) + 1)
    (hs : 0 ≤ s + t)
    (h : 1 / (m : ℝ) ≤ Real.sqrt (s + t) * (x + y)) :
    optimum n m ≤ max s t := by
  have hh := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,Real.sq_sqrt hs,div_pow,one_pow] at hh
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ (n:ℝ) by positivity)
  rw [← mul_div_assoc,mul_one] at hh'
  have hh'' : n / (m:ℝ)^2 ≤ (s+t) * (n+1) := by
    refine hh'.trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hr hs
  apply (div_le_iff₀ (show 0 < 2*(m:ℝ)^2*(n+1) by positivity)).mpr
  have ht := (div_le_iff₀ (show 0 < (m:ℝ)^2 by positivity)).mp hh''
  refine ht.trans ?_
  have ho : s+t ≤ 2 * max s t := by linarith [le_max_left s t,le_max_right s t]
  nlinarith only [mul_le_mul_of_nonneg_right ho
    (show 0 ≤ ((n:ℝ)+1)*m^2 by positivity)]

end Quadratures
end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
