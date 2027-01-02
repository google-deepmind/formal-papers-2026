/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalGaussianRows
public import Papers.arxiv_2612_50207.SphericalRestoredPencil
public import Papers.arxiv_2612_50207.PencilResolventExpansion
public import Papers.arxiv_2612_50207.EmpiricalCutoffTail
import Mathlib.Tactic

/-! # The complex pencil on the full and retained coordinates -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix SphericalDesign

/-- The complex shifted pencil C − z B, with the sign used in the smoothed trace. -/
noncomputable def complexRidgePencil {p q : ℕ}
    (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (x y : ℝ) (z : ℂ) :=
  (ridgeCrossMatrix S).map Complex.ofReal -
    z • (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y).map Complex.ofReal

/-- Deleting the first coordinate of each view commutes with forming C − z B. -/
theorem complexRidgePencil_bulkBlock {p q : ℕ}
    (S : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ) (x y : ℝ) (z : ℂ) :
    ((complexRidgePencil S x y z).submatrix (order p q) (order p q)).toBlocks₂₂ =
      complexRidgePencil (S.submatrix (Sum.map Fin.succ Fin.succ) (Sum.map Fin.succ Fin.succ))
        x y z := by
  ext (a|a) (b|b) <;>
    simp [complexRidgePencil, toBlocks₂₂, order, ridgeMatrix, ridgeCrossMatrix, fromBlocks,
      Matrix.one_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁]

private theorem trace_diagonal_weighted {α : Type*} [Fintype α] [DecidableEq α]
    (u v : α → ℂ) (A B : Matrix α α ℂ) :
    (diagonal u * A * diagonal v * B).trace =
      ∑ i, ∑ a, (u i * A i a * v a) * B a i := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  change ((diagonal u * A * diagonal v) * B) i i = _
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, diagonal_mul]

/-- Zero extension of an inverse in a covariance-weighted trace retains precisely the
principal blocks of the covariance and the two diagonal weights. -/
theorem trace_diagonal_embed_bulk {j k d : Type*} [Fintype j] [Fintype k] [Fintype d]
    [DecidableEq k] [DecidableEq d] (e : j ⊕ k ≃ d) (f g : d → ℂ)
    (Q : Matrix k k ℂ) (S : Matrix d d ℂ) :
    let b := fun i : k ↦ e (Sum.inr i)
    let E := (fromBlocks (0 : Matrix j j ℂ) 0 0 Q).submatrix e.symm e.symm
    (diagonal f * E * diagonal g * S).trace =
      (diagonal (f ∘ b) * Q * diagonal (g ∘ b) * S.submatrix b b).trace := by
  intro b E
  rw [trace_diagonal_weighted, trace_diagonal_weighted]
  rw [← e.sum_comp]
  simp only [Fintype.sum_sum_type]
  have expand (i : j ⊕ k) :
      ∑ a, (f (e i) * E (e i) a * g a) * S a (e i) =
      ∑ a : j ⊕ k, (f (e i) * E (e i) (e a) * g (e a)) * S (e a) (e i) :=
    (e.sum_comp _).symm
  simp_rw [expand]
  simp [E, b, Fintype.sum_sum_type]

/-- The inverse off the real axis uses the same generalized eigenbasis as the real pencil.
The scalar weight is (dⱼ−z)⁻¹, including at repeated roots. -/
theorem OrderedPencilBasis.complex_shifted_inverse_eq_sum {d : Type*}
    [Fintype d] [DecidableEq d] {C B : Matrix d d ℝ} (F : OrderedPencilBasis C B)
    (z : ℂ) (hz : z.im ≠ 0) :
    (C.map Complex.ofReal - z • B.map Complex.ofReal)⁻¹ =
      ∑ j, ((F.root j : ℂ)-z)⁻¹ • (vecMulVec (F.basis j) (F.basis j)).map Complex.ofReal := by
  let V := fun j ↦ vecMulVec (F.basis j) (F.basis j)
  have H (j) : C * V j = F.root j • (B * V j) := by
    simp only [V, mul_vecMulVec, F.eigen, smul_vecMulVec]
  let φ := Complex.ofRealHom.mapMatrix (m := d)
  have hsum : ∑ j, φ (B * V j) = 1 := by
    rw [← map_sum, ← Matrix.mul_sum, ← F.metric_inverse_eq_sum]
    rw [mul_nonsing_inv _ (B.isUnit_iff_isUnit_det.mp F.metric_pos.isUnit), map_one]
  have hprod (j) : (C.map Complex.ofReal - z • B.map Complex.ofReal) *
      (((F.root j:ℂ)-z)⁻¹ • (V j).map Complex.ofReal) = φ (B * V j) := by
    have hne : (F.root j:ℂ)-z ≠ 0 := sub_ne_zero.mpr fun h ↦
      hz (by simpa using (congrArg Complex.im h).symm)
    have hmap : φ (C * V j) = (F.root j : ℂ) • φ (B * V j) := by
      rw [H]
      ext a b
      change ((F.root j * (B * V j) a b : ℝ) : ℂ) = _
      exact Complex.ofReal_mul ..
    change (φ C - z • φ B) * (((F.root j:ℂ)-z)⁻¹ • φ (V j)) = _
    rw [Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, ← map_mul, ← map_mul, hmap,
      ← sub_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_sum]
  exact (Finset.sum_congr rfl fun j _ ↦ hprod j).trans hsum

end Papers.arxiv_2612_50207
