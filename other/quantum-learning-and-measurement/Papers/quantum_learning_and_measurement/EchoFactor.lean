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

public import Papers.quantum_learning_and_measurement.UnitaryPureSpace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A contraction from a singular Gram inequality

Factor the positive difference into new rows and extend the resulting
equal-Gram correspondence to an isometry. Keeping its original rows
gives the required contraction. No inverse or rank assumption is used.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {k h g : Type} [Fintype k] [DecidableEq k] [Fintype h] [Fintype g]

theorem echo_energy {C : Matrix h k ℂ} {D : Matrix g k ℂ}
    (he : Cᴴ * C + Dᴴ * D = 1) (x : Ket k) :
    ‖act C x‖ ^ 2 + ‖act D x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h : ⟪act C x,act C x⟫_ℂ + ⟪act D x,act D x⟫_ℂ = ⟪x,x⟫_ℂ := by
    rw [act_inner, act_inner, ← dotProduct_add, ← Matrix.add_mulVec, he, Matrix.one_mulVec,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), ← map_add, h]

theorem echo_contract {C : Matrix h k ℂ} (hc : (1 - Cᴴ * C).PosSemidef) (x : Ket k) :
    ‖act C x‖ ≤ ‖x‖ := by
  have h := hc.re_dotProduct_nonneg x.ofLp
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, map_sub,
    ← act_inner, ← dotProduct_comm x.ofLp, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
  nlinarith only [h, norm_nonneg x]

theorem echo_factor (X : Mat k) (Y : Matrix h k ℂ)
    (he : (Xᴴ * X - Yᴴ * Y).PosSemidef) :
    ∃ C : Matrix h k ℂ, (1 - Cᴴ * C).PosSemidef ∧ C * X = Y := by
  classical
  obtain ⟨Z,hz⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp he.nonneg
  rw [star_eq_conjTranspose] at hz
  have hg : Xᴴ * X = (fromRows Y Z)ᴴ * fromRows Y Z := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
      ← hz, add_sub_cancel]
  have hj : Isometric (fromRows (0 : Matrix h k ℂ) (1 : Mat k)) := by
    rw [Isometric, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows, Matrix.mul_zero, zero_add, conjTranspose_one, Matrix.one_mul]
  obtain ⟨T,ht,heq⟩ := gramIsoEmbedding _ _ _ hj hg
  rw [Isometric, ← fromRows_toRows T, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows] at ht
  rw [← fromRows_toRows T, fromRows_mul] at heq
  refine ⟨T.toRows₁,?_,(fromRows_inj heq).1⟩
  rw [← ht, add_sub_cancel_left]
  exact posSemidef_conjTranspose_mul_self _


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
