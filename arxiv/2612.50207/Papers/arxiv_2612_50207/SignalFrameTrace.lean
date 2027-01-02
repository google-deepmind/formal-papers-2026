/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignalColumnPencil
public import Papers.arxiv_2612_50207.ComplexRestorationTrace
import Mathlib.Tactic

/-! # Within-view changes of coordinates for the complex ridge trace -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix SphericalDesign
open scoped Matrix.Norms.L2Operator

/-- Orthogonal changes of basis preserve the joint Gram operator norm. -/
theorem realMatrix_orthogonal_opNorm_eq {d : Type*} [Fintype d] [DecidableEq d]
    (U S : Matrix d d ℝ) (hU : Uᵀ*U=1) : ‖Uᵀ*S*U‖ = ‖S‖ := by
  have hstar : star U = Uᵀ := conjTranspose_eq_transpose_of_trivial _
  let V : unitary (Matrix d d ℝ) := ⟨U, Unitary.mem_iff.mpr (by
    rw [hstar]
    exact ⟨hU, mul_eq_one_comm.mp hU⟩)⟩
  change ‖Uᵀ*S*(V : Matrix d d ℝ)‖ = _
  rw [CStarRing.norm_mul_coe_unitary, ← hstar]
  change ‖((star V : unitary _) : Matrix d d ℝ)*S‖ = _
  exact CStarRing.norm_coe_unitary_mul _ _

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q

private theorem frame_blocks (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin q) ℝ)
    (S : Matrix I I ℝ) : (frame A B)ᵀ*S*frame A B =
      fromBlocks (Aᵀ*S.toBlocks₁₁*A) (Aᵀ*S.toBlocks₁₂*B) (Bᵀ*S.toBlocks₂₁*A) (Bᵀ*S.toBlocks₂₂*B) := by
  conv_lhs => enter [1,2]; rw [← fromBlocks_toBlocks S]
  simp [frame, fromBlocks_transpose, fromBlocks_multiply]

/-- All four normalized resolvent traces are invariant under orthogonal changes of
coordinates within either view. This identity holds at every complex argument. -/
theorem complexNormalizedTraceMatrix_frame (n : ℕ) (S : Matrix I I ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin q) ℝ)
    (hA : Aᵀ*A=1) (hB : Bᵀ*B=1) (x y : ℝ) (z : ℂ) :
    let U := frame A B
    let T := Uᵀ*S*U
    complexNormalizedTraceMatrix n (complexRidgePencil T x y z)⁻¹ (T.map Complex.ofReal) =
      complexNormalizedTraceMatrix n (complexRidgePencil S x y z)⁻¹ (S.map Complex.ofReal) := by
  intro U T
  let φ := Complex.ofRealHom.mapMatrix (m := I)
  let rot := fun M : Matrix I I ℂ ↦ φ Uᵀ * M * φ U
  have hU : Uᵀ*U=1 := by simp [U, frame, fromBlocks_transpose, fromBlocks_multiply, hA, hB]
  have hV : U*Uᵀ=1 := mul_eq_one_comm.mp hU
  have hCU : φ Uᵀ*φ U=1 := by rw [← map_mul, hU, map_one]
  have hCV : φ U*φ Uᵀ=1 := by rw [← map_mul, hV, map_one]
  have hcross : ridgeCrossMatrix T = Uᵀ*ridgeCrossMatrix S*U := by
    dsimp only [T, U]
    rw [frame_blocks, frame_blocks]
    simp [ridgeCrossMatrix]
  have hridge : ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y =
      Uᵀ*ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y*U := by
    dsimp only [T, U]
    rw [frame_blocks, frame_blocks]
    simp [ridgeMatrix, Matrix.mul_add, Matrix.add_mul, hA, hB]
  have hpencil : complexRidgePencil T x y z = rot (complexRidgePencil S x y z) := by
    change φ (ridgeCrossMatrix T) - z • φ (ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y) =
      φ Uᵀ * (φ (ridgeCrossMatrix S) - z • φ (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y)) * φ U
    rw [hcross, hridge]
    simp only [map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hinv (M : Matrix I I ℂ) : (rot M)⁻¹ = rot M⁻¹ := by
    simp only [rot, Matrix.mul_inv_rev, inv_eq_left_inv hCU, inv_eq_left_inv hCV, Matrix.mul_assoc]
  have hprod (M N : Matrix I I ℂ) : rot M * rot N = rot (M*N) := by
    dsimp only [rot]
    calc _ = φ Uᵀ * M * (φ U * φ Uᵀ) * N * φ U := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [hCV, Matrix.mul_one, Matrix.mul_assoc _ M N]
  have hproj (i : Fin 2) : rot (complexViewProjection i) = complexViewProjection i := by
    have comm : viewProjection i * U = U * viewProjection i := by
      ext (a|a) (b|b) <;> fin_cases i <;> simp [viewProjection, U, frame, diagonal_mul, mul_diagonal]
    change φ Uᵀ*φ (viewProjection i)*φ U = φ (viewProjection i)
    rw [← map_mul, ← map_mul, Matrix.mul_assoc, comm, ← Matrix.mul_assoc, hU, one_mul]
  have hm : φ T = rot (φ S) := by simp only [T, rot, map_mul]
  have htr (M : Matrix I I ℂ) : (rot M).trace = M.trace := by
    dsimp only [rot]
    rw [trace_mul_cycle, hCV, one_mul]
  ext i j
  change (n:ℂ)⁻¹ * (complexViewProjection i * (complexRidgePencil T x y z)⁻¹ *
    complexViewProjection j * φ T).trace = _
  rw [hpencil, hinv, hm]
  congr 1
  calc _ = (rot (complexViewProjection i) * rot (complexRidgePencil S x y z)⁻¹ *
            rot (complexViewProjection j) * rot (φ S)).trace := by rw [hproj, hproj]
       _ = _ := by rw [hprod, hprod, hprod, htr]; rfl

end Papers.arxiv_2612_50207
