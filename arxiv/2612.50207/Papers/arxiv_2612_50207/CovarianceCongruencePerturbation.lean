/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-! # Perturbing the congruence that gives the corrected score covariance -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℝ

private theorem triple_product_le (X Y Z : M) {x y z : ℝ}
    (hX : ‖X‖ ≤ x) (hY : ‖Y‖ ≤ y) (hZ : ‖Z‖ ≤ z) : ‖X*Y*Z‖ ≤ x*y*z :=
  norm_mul_le_of_le (norm_mul_le_of_le hX hY) hZ

/-- Perturbing the trace correction A and training covariance V in AVAᵀ.
The bound uses ‖V‖, ‖V'‖ ≤ 1, as follows from ridge normalization for the fitted scores. -/
theorem covarianceCongruence_sub_opNorm_le (A A' V V' : M) {B : ℝ}
    (ha : ‖A‖ ≤ B) (ha' : ‖A'‖ ≤ B) (hv : ‖V‖ ≤ 1) (hv' : ‖V'‖ ≤ 1) :
    ‖A*V*Aᵀ - A'*V'*A'ᵀ‖ ≤ (2*B)*‖A-A'‖ + B^2*‖V-V'‖ := by
  have ht (X : M) : ‖Xᵀ‖ = ‖X‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose X
  have hId : A*V*Aᵀ - A'*V'*A'ᵀ =
      (A-A')*V*Aᵀ + A'*(V-V')*Aᵀ + A'*V'*(A-A')ᵀ := by
    simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hId]
  have h₁ := triple_product_le (A-A') V Aᵀ le_rfl hv ((ht A).le.trans ha)
  have h₂ := triple_product_le A' (V-V') Aᵀ ha' le_rfl ((ht A).le.trans ha)
  have h₃ := triple_product_le A' V' (A-A')ᵀ ha' hv' (ht (A-A')).le
  apply (norm_add_le _ _).trans
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring)

end Papers.arxiv_2612_50207
