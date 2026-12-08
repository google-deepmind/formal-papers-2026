/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CalibratedCurve
public import Papers.arxiv_2611_30220.AncillaTraceDistance

/-! Regrouping the ancilla and the classical label preserves the joint trace distance. -/
public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

namespace Papers.arxiv_2611_30220.ConditionalContinuity
open MixedQubit

/-- Simultaneous reindexing preserves trace distance. -/
theorem traceDistance_reindex {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    (A B : Matrix I I ℂ) : traceDistance (reindex e e A) (reindex e e B) = traceDistance A B := by
  classical
  let f := reindexStarAlgEquiv ℂ ℂ e
  let H := A - B
  have hpos : 0 ≤ f (CFC.abs H) := ((CFC.abs_nonneg H).posSemidef.submatrix e.symm).nonneg
  have hab : CFC.abs (f H) = f (CFC.abs H) := by
    rw [CFC.abs, CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) hpos]
    rw [← map_mul, CFC.abs_mul_abs, map_mul, map_star]
  change (CFC.abs (f A - f B)).trace.re / 2 = (CFC.abs H).trace.re / 2
  rw [← map_sub, show CFC.abs (f (A - B)) = _ from hab]
  have he := e.symm.sum_comp (fun i ↦ CFC.abs H i i)
  exact congrArg (fun z : ℂ ↦ z.re / 2) he

variable {D X : Type*} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]

private def regroup (D X C : Type*) : (D × X) × C ≃ (D × C) × X where
  toFun z := ((z.1.1,z.2),z.1.2)
  invFun z := ((z.1.1,z.2),z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype D] [DecidableEq D] [Fintype X] in
private theorem matrix_regroup {C : Type*} (A : X → Matrix D D ℂ) (T : Matrix C C ℂ) :
    blockDiagonal (fun x ↦ A x ⊗ₖ T) =
      reindex (regroup D X C) (regroup D X C) ((blockDiagonal A) ⊗ₖ T) := by
  ext ⟨⟨i,c⟩,x⟩ ⟨⟨j,d⟩,y⟩
  change blockDiagonal _ ((i,c),x) ((j,d),y) = blockDiagonal A (i,x) (j,y) * T c d
  by_cases h : x = y
  · subst y
    simp only [blockDiagonal_apply_eq, Matrix.kroneckerMap_apply]
  · simp only [blockDiagonal_apply_ne _ _ _ h, zero_mul]

/-- Tensoring each block gives the same subentropy as tensoring the joint matrix. -/
theorem subentropy_ancilla_regroup {C : Type*} [Fintype C] [DecidableEq C] (T : Matrix C C ℂ)
    (A : X → Matrix D D ℂ) :
    Representations.matrixSubentropy (blockDiagonal (fun x ↦ A x ⊗ₖ T)) =
      Representations.matrixSubentropy ((blockDiagonal A) ⊗ₖ T) := by
  rw [matrix_regroup A T, reindex_apply, Ancilla.reindex_subentropy]

omit [DecidableEq D] in
/-- The direct sum of the tensored CQ blocks and the tensor product of the original joint
state with the ancilla give the same joint trace distance. -/
theorem traceDistance_ancilla_regroup {C : Type*} [Fintype C] (T : Matrix C C ℂ)
    (hT : T.PosSemidef) (ht : T.trace = 1) (A B : X → Matrix D D ℂ) :
    traceDistance (blockDiagonal (fun x ↦ A x ⊗ₖ T)) (blockDiagonal (fun x ↦ B x ⊗ₖ T)) =
      traceDistance (blockDiagonal A) (blockDiagonal B) := by
  rw [matrix_regroup A T, matrix_regroup B T, traceDistance_reindex,
    Ancilla.traceDistance_product_right _ _ _ hT ht]

end Papers.arxiv_2611_30220.ConditionalContinuity
