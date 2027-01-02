/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ComplexPencilResolventBound
public import Papers.arxiv_2612_50207.SignalColumnEmbeddedTrace
public import Papers.arxiv_2612_50207.SignalColumnPencil
public import Papers.arxiv_2612_50207.ComplexPrincipalResolventRank
import Mathlib.Tactic

/-! # Restoring one coordinate in each view of a ridge pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix SphericalDesign
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin (p+1) ⊕ Fin (q+1)
local notation "keep" => Sum.map (Fin.succ : Fin p → _) (Fin.succ : Fin q → _)

/-- A positive penalty floor controls the inverse of the complex CCA pencil at every
point of the upper half plane, including when the observed Gram matrix is singular. -/
theorem complexRidgePencil_isUnit_norm_inv_le {a b : ℕ}
    (S : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ) (hS : S.PosSemidef)
    {ℓ x y : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (z : ℂ) (hz : 0 < z.im) :
    IsUnit (complexRidgePencil S x y z).det ∧ ‖(complexRidgePencil S x y z)⁻¹‖ ≤ 1/(ℓ*z.im) := by
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  let C := ridgeCrossMatrix S
  have hC : C.IsHermitian := by
    apply IsHermitian.ext
    intro i j
    cases i <;> cases j <;> first | exact hS.isHermitian.apply _ _ | simp [C, ridgeCrossMatrix]
  have hB := ridgeMatrix_lower_bound S.toBlocks₁₁ S.toBlocks₂₂
    (hS.submatrix Sum.inl) (hS.submatrix Sum.inr) hx hy
  obtain ⟨hU,hN⟩ := realPencil_complex_isUnit_and_norm_inv_le B C hℓ hB hC z hz
  have he : complexRidgePencil S x y z = -(z • B.map Complex.ofReal - C.map Complex.ofReal) :=
    (neg_sub ..).symm
  let F := z • B.map Complex.ofReal - C.map Complex.ofReal
  have hinv : (-F)⁻¹ = -F⁻¹ := inv_eq_right_inv (by
    rw [neg_mul_neg, mul_nonsing_inv _ (F.isUnit_iff_isUnit_det.mp hU)])
  rw [he, hinv, norm_neg]
  exact ⟨(-F).isUnit_iff_isUnit_det.mp hU.neg, hN⟩

/-- The full resolvent minus the zero-extended bulk resolvent has complex rank at most
two and Euclidean operator norm at most twice the ridge inverse bound. -/
theorem complexRidgeResolvent_restoration (S : Matrix I I ℝ) (hS : S.PosSemidef)
    {ℓ x y : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (z : ℂ) (hz : 0 < z.im) :
    let A := complexRidgePencil S x y z
    let D := complexRidgePencil (S.submatrix keep keep) x y z
    let E := A⁻¹ - complexEmbedBulk (order p q) D⁻¹
    E.rank ≤ 2 ∧ ‖E‖ ≤ 2/(ℓ*z.im) := by
  intro A D E
  obtain ⟨hA,hNA⟩ := complexRidgePencil_isUnit_norm_inv_le S hS hℓ hx hy z hz
  obtain ⟨hD,hND⟩ := complexRidgePencil_isUnit_norm_inv_le _ (hS.submatrix keep) hℓ hx hy z hz
  have hb : (A.submatrix (order p q) (order p q)).toBlocks₂₂ = D :=
    complexRidgePencil_bulkBlock S x y z
  have hr := complexPrincipalResolvent_reindex_rank_sub_le (order p q) A hA (hb ▸ hD)
  rw [hb, Fintype.card_fin] at hr
  refine ⟨hr, (norm_sub_le ..).trans ?_⟩
  exact (add_le_add hNA ((complexEmbedBulk_norm_le (order p q) D⁻¹).trans hND)).trans_eq (by ring)

/-- For every observed Gram matrix, the entrywise complex trace error is bounded by
4‖S‖/(nℓη), and the operator norm of the real trace error by 8‖S‖/(nℓη).
Both full and bulk traces use the same divisor and the same spectral parameter. -/
theorem signalColumn_trace_restoration_le (n : ℕ) (S : Matrix I I ℝ) (hS : S.PosSemidef)
    {ℓ x y η : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hη : 0 < η) (t : ℝ) :
    let T := S.submatrix keep keep
    let z : ℂ := t + η * Complex.I
    let full := complexNormalizedTraceMatrix n (complexRidgePencil S x y z)⁻¹ (S.map Complex.ofReal)
    let bulk := complexNormalizedTraceMatrix n (complexRidgePencil T x y z)⁻¹ (T.map Complex.ofReal)
    (∀ i j, ‖(full-bulk) i j‖ ≤ 4*‖S‖/(n*ℓ*η)) ∧
      ‖(full-bulk).map Complex.re‖ ≤ 8*‖S‖/(n*ℓ*η) := by
  intro T z full bulk
  let A := complexRidgePencil S x y z
  let D := complexRidgePencil T x y z
  let E := A⁻¹-complexEmbedBulk (order p q) D⁻¹
  have hz : z.im = η := by simp [z]
  obtain ⟨hr, hN⟩ := complexRidgeResolvent_restoration S hS hℓ hx hy z (hz ▸ hη)
  change E.rank ≤ 2 at hr
  change ‖E‖ ≤ 2/(ℓ*z.im) at hN
  rw [hz] at hN
  have he : full-bulk = complexNormalizedTraceMatrix n E (S.map Complex.ofReal) := by
    rw [complexNormalizedTraceMatrix_sub, complexNormalizedTraceMatrix_embed_bulk]
    rfl
  have bound (i j : Fin 2) : ‖(full-bulk) i j‖ ≤ 4*‖S‖/(n*ℓ*η) := by
    rw [he]
    have h := complexNormalizedTraceMatrix_entry_le n E (S.map Complex.ofReal) i j
    rw [realMatrix_complex_opNorm_eq hS.isHermitian] at h
    have h' : (E.rank : ℝ) ≤ 2 := by exact_mod_cast hr
    apply h.trans
    calc ((E.rank:ℝ)/n)*‖E‖*‖S‖ ≤ (2/(n:ℝ))*(2/(ℓ*η))*‖S‖ := by
           gcongr
         _ = _ := by ring
  refine ⟨bound, ?_⟩
  exact (two_opNorm_le_of_entries _ (by positivity : 0 ≤ 4*‖S‖/(n*ℓ*η))
    (fun i j ↦ (Complex.abs_re_le_norm _).trans (bound i j))).trans_eq (by ring)

end Papers.arxiv_2612_50207
