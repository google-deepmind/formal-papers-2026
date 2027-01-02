/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianUniformScoreVariances
public import Papers.arxiv_2612_50207.PencilLeadingCertificate
import Mathlib.Tactic

/-! # Leading ridge directions from a congruence of shifted matrices -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q

/-- If a positive semidefinite shift of a spectral matrix is congruent to a shifted
ridge pencil, every eigenvector attaining the shift gives a leading ridge direction.
The same transformation and positive normalization work at a multiple leading root. -/
theorem spectralRidgeDirection_of_congruence
    (S : Matrix I I ℝ) (hS : S.PosSemidef) (dim : 2 ≤ Fintype.card I)
    {x y κ L : ℝ} (hx : 0 < x) (hy : 0 < y)
    (D W : Matrix I I ℝ) (hD : D.IsHermitian) (hunit : IsUnit D)
    (hshift : (L • (1 : Matrix I I ℝ) - W).PosSemidef)
    (hid : L • (1 : Matrix I I ℝ) - W =
      D * (κ • ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y - ridgeCrossMatrix S) * D)
    (z : I → ℝ) (hz : z ≠ 0) (he : W *ᵥ z = L • z) :
    let w := D *ᵥ z
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S = κ ∧
      ridgeCrossMatrix S *ᵥ w = κ • (B *ᵥ w) ∧
      ∃ a : ℝ, 0 < a ∧ IsNormalizedLeadingRidgeDirection S dim (x,y) (a • w) := by
  intro w B
  let C := ridgeCrossMatrix S
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hw : w ≠ 0 := fun hw0 ↦ hz (inj (hw0.trans (mulVec_zero D).symm))
  have hpos : (κ • B - C).PosSemidef := by
    apply hunit.posSemidef_star_left_conjugate_iff.mp
    rw [Matrix.star_eq_conjTranspose, hD.eq]
    exact hid ▸ hshift
  have hker : (κ • B - C) *ᵥ w = 0 := by
    apply inj
    change D *ᵥ ((κ • B - C) *ᵥ (D *ᵥ z)) = D *ᵥ 0
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hid,
      sub_mulVec, smul_mulVec, one_mulVec, he, sub_self, mulVec_zero]
  have hpair : C *ᵥ w = κ • (B *ᵥ w) := by
    rwa [sub_mulVec, smul_mulVec, sub_eq_zero, eq_comm] at hker
  obtain ⟨F, hr, _⟩ := selectedRidgeBasis_spec S hS hx hy
  have hroot : selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S = κ := by
    rw [← hr]
    exact F.leading_root_eq_of_posSemidef (by omega) hpos hw hpair
  have henergy : 0 < w ⬝ᵥ (B *ᵥ w) := by
    simpa only [star_trivial] using F.metric_pos.dotProduct_mulVec_pos hw
  let r := Real.sqrt (w ⬝ᵥ (B *ᵥ w))
  have hrpos : 0 < r := Real.sqrt_pos.mpr henergy
  have hr2 : r^2 = w ⬝ᵥ (B *ᵥ w) := Real.sq_sqrt henergy.le
  refine ⟨hroot, hpair, r⁻¹, inv_pos.mpr hrpos, ?_, ?_⟩
  · change (r⁻¹ • w) ⬝ᵥ (B *ᵥ (r⁻¹ • w)) = 1
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hr2]
    field_simp [hrpos.ne']
  · change C *ᵥ (r⁻¹ • w) = selectedRidgeRoot x y _ S • (B *ᵥ (r⁻¹ • w))
    rw [hroot, mulVec_smul, mulVec_smul, hpair, smul_comm]

end Papers.arxiv_2612_50207
