/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.MixedQubitDistance

/-!
# Tensor products and trace distance

The trace-distance identity used in Corollary 16 holds for every independent
ancillary state, including a singular one.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Ancilla

open Matrix MixedQubit
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

variable {B C : Type*} [Fintype B] [Fintype C]

open scoped Classical in
/-- The absolute value factors for a tensor product with a positive semidefinite matrix. -/
theorem abs_product_right (A : Matrix B B ℂ) (ν : Matrix C C ℂ) (hν : ν.PosSemidef) :
    CFC.abs (A ⊗ₖ ν) = CFC.abs A ⊗ₖ ν := by
  classical
  rw [CFC.abs, CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _)
    (((CFC.abs_nonneg A).posSemidef.kronecker hν).nonneg)]
  change (CFC.abs A ⊗ₖ ν) * (CFC.abs A ⊗ₖ ν) = (A ⊗ₖ ν).conjTranspose * (A ⊗ₖ ν)
  rw [conjTranspose_kronecker, hν.isHermitian.eq, ← mul_kronecker_mul, ← mul_kronecker_mul,
    CFC.abs_mul_abs]
  rfl

/-- Tensoring two inputs with the same density matrix preserves their trace distance. -/
theorem traceDistance_product_right (A B' : Matrix B B ℂ) (ν : Matrix C C ℂ)
    (hν : ν.PosSemidef) (ht : ν.trace = 1) :
    traceDistance (A ⊗ₖ ν) (B' ⊗ₖ ν) = traceDistance A B' := by
  have hd : A ⊗ₖ ν - B' ⊗ₖ ν = (A - B') ⊗ₖ ν := by
    ext ⟨i,j⟩ ⟨k,l⟩
    exact (sub_mul _ _ _).symm
  rw [traceDistance, hd, abs_product_right _ _ hν, trace_kronecker, ht, mul_one, traceDistance]

end Papers.arxiv_2611_30220.Ancilla
