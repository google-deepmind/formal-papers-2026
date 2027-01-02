/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SpectralRidgeRepresentation
import Mathlib.Tactic

/-! # Normalizing the spectral coefficients in Corollary C.5 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix

variable {n p q : ℕ}
local notation "J" => Fin p ⊕ Fin q

/-- Transform a spectral eigenvector into ridge coordinates and normalize it in the
ridge metric at the supplied penalties. -/
noncomputable def normalizedSpectralDirection (Z : Matrix (Fin n) J ℝ)
    (pen : ℝ × ℝ) (z : J → ℝ) : J → ℝ :=
  let S := empiricalGram Z
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ pen.1 pen.2
  let w := spectralScale p q ((p : ℝ)/n) ((q : ℝ)/n) *ᵥ z
  (Real.sqrt (w ⬝ᵥ (B *ᵥ w)))⁻¹ • w

/-- For every leading spectral eigenvector at a positive largest eigenvalue, the
explicitly normalized coefficients give a leading ridge direction. Their population
squared correlation equals that of the original two spectral blocks. -/
theorem spectral_normalizedDirection_spec (Z : Matrix (Fin n) J ℝ)
    (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) :
    let dim : 2 ≤ Fintype.card J := by simp; omega
    let gx := (p : ℝ)/n
    let gy := (q : ℝ)/n
    let κ := (gx*gy)^(1/4 : ℝ)
    let W := spectralMatrix Z κ
    let L := (spectralMatrix_isHermitian Z κ).eigenvalues₀ ((0 : Fin 2).castLE dim)
    let pen := (gx*L/κ, gy*L/κ)
    0 < L → ∀ z : J → ℝ, z ≠ 0 → W *ᵥ z = L • z →
      let v := normalizedSpectralDirection Z pen z
      IsNormalizedLeadingRidgeDirection (empiricalGram Z) dim pen v ∧
        ∀ Sxx Sxy Syy, scoreCorrSq Sxx Sxy Syy (v ∘ Sum.inl) (v ∘ Sum.inr) =
          scoreCorrSq Sxx Sxy Syy (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  intro dim gx gy κ W L pen hL z hz he v
  let S := empiricalGram Z
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ pen.1 pen.2
  let w := spectralScale p q gx gy *ᵥ z
  obtain ⟨_,_,_,_,_,hall⟩ := spectralRidge_representation Z hn hp hq hL
  obtain ⟨_,_,_,_,_,r,hr,hfit,hcorr⟩ := hall z hz he
  have hnorm : (r • w) ⬝ᵥ (B *ᵥ (r • w)) = 1 := hfit.1
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hnorm
  have henergy : w ⬝ᵥ (B *ᵥ w) = (r⁻¹)^2 := by
    field_simp [hr.ne']
    nlinarith only [hnorm]
  have hv : v = r • w := by
    change (Real.sqrt (w ⬝ᵥ (B *ᵥ w)))⁻¹ • w = r • w
    rw [henergy, Real.sqrt_sq (inv_pos.mpr hr).le, inv_inv]
  rw [hv]
  exact ⟨hfit, hcorr⟩

end Papers.arxiv_2612_50207
