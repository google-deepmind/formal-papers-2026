/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OrdinaryCCAInvariance
public import Papers.arxiv_2612_50207.RidgePencilScaling
import Mathlib.Tactic

/-! # Rotation of a ridge pencil and its leading line -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix

private theorem exists_rotated_basis {d : Type*} [Fintype d] [DecidableEq d]
    {C B : Matrix d d ℝ} (F : OrderedPencilBasis C B) (U : Matrix d d ℝ) (hu : IsUnit U) :
    ∃ G : OrderedPencilBasis (Uᵀ*C*U) (Uᵀ*B*U),
      G.root = F.root ∧ ∀ j, U *ᵥ G.basis j = F.basis j := by
  let e := U.toLinearEquiv' hu.invertible
  let b := F.basis.map e.symm
  have hb (k) : U *ᵥ b k = F.basis k := e.apply_symm_apply (F.basis k)
  have hpos : (Uᵀ * B * U).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      F.metric_pos.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 hu)
  refine ⟨⟨hpos,b,F.root,F.decreasing,?_,?_⟩,rfl,hb⟩
  · intro i j
    rw [← mulVec_mulVec, hb, ← mulVec_mulVec, dotProduct_transpose_mulVec, hb, dotProduct_comm]
    exact F.orth i j
  · intro i
    simp only [← mulVec_mulVec, hb, F.eigen, mulVec_smul]

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ

/-- An orthogonal change of coordinates in each view preserves all ordered ridge roots.
At a simple leading root it preserves the selected direction up to one common sign. -/
theorem ridge_roots_direction_orthogonal (S : M) (hS : S.PosSemidef)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin q) ℝ)
    (hA : Aᵀ*A = 1) (hB : Bᵀ*B = 1) (dim : 2 ≤ Fintype.card I)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let U := fromBlocks A 0 0 B
    let T := Uᵀ * S * U
    let k := (0 : Fin 2).castLE dim
    (∀ j, selectedRidgeRoot x y j T = selectedRidgeRoot x y j S) ∧
      (0 < leadingRidgeGap dim x y S →
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          U *ᵥ selectedRidgeDirection x y k T = s • selectedRidgeDirection x y k S) := by
  intro U T k
  have hu : Uᵀ * U = 1 := by
    simp [U, fromBlocks_transpose, fromBlocks_multiply, hA, hB]
  have hU : IsUnit U := ⟨⟨U,Uᵀ,mul_eq_one_comm.mp hu,hu⟩,rfl⟩
  have hT : T.PosSemidef := by
    simpa only [T, conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same U
  have ht : T = fromBlocks (Aᵀ * S.toBlocks₁₁ * A) (Aᵀ * S.toBlocks₁₂ * B)
      (Bᵀ * S.toBlocks₂₁ * A) (Bᵀ * S.toBlocks₂₂ * B) := by
    change Uᵀ * S * U = _
    conv_lhs => rw [← fromBlocks_toBlocks S]
    simp [U, fromBlocks_transpose, fromBlocks_multiply]
  have hC : ridgeCrossMatrix T = Uᵀ * ridgeCrossMatrix S * U := by
    rw [ht]
    simp [ridgeCrossMatrix, U, fromBlocks_transpose, fromBlocks_multiply]
  have hD : ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y =
      Uᵀ * ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y * U := by
    rw [ht]
    simp [ridgeMatrix, U, fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, hA, hB]
  obtain ⟨F,hr,hw⟩ := selectedRidgeBasis_spec S hS hx hy
  have hex : ∃ G : OrderedPencilBasis (ridgeCrossMatrix T)
      (ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y), G.root = F.root ∧
      ∀ j, U *ᵥ G.basis j = F.basis j := by
    rw [hC,hD]
    exact exists_rotated_basis F U hU
  obtain ⟨G,hGr,hGw⟩ := hex
  obtain ⟨H,hHr,hHw⟩ := selectedRidgeBasis_spec T hT hx hy
  refine ⟨fun j ↦ (hHr j).symm.trans ((congrFun ((H.root_eq G).trans hGr) j).trans (hr j)), ?_⟩
  intro hg
  obtain ⟨s,hs,he⟩ := G.leading_eq_sign H dim (by simpa only [hGr,hr] using (sub_pos.mp hg))
  exact ⟨s,hs,by rw [← hHw,he,mulVec_smul,hGw,hw]⟩

end Papers.arxiv_2612_50207
