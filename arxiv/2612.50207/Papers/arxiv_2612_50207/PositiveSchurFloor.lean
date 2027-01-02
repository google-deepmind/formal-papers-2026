/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurTriangularFactor
import Mathlib.Tactic

/-! # Lower bounds for the posterior spectrum from a positive Schur limit -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
local notation "I" => Fin 2 ⊕ ι
local notation "Full" => Matrix I I ℝ

private theorem scalar_form_lower {j : Type*} [Fintype j] [DecidableEq j]
    {A : Matrix j j ℝ} {c : ℝ} (h : c • 1 ≤ A) (x : j → ℝ) :
    c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] using (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg x

/-- If the reference Schur block and the bulk have lower bounds `d` and `b`,
then each eigenvalue of the full matrix has their smaller lower bound after
the triangular change of basis, up to the error in the Schur block. -/
theorem eigenvalues_of_positive_schur (K : Full) (hK : K.IsHermitian) (M : Two)
    {b d C : ℝ} (hb : 0 < b) (hd : 0 < d) (hB : b • 1 ≤ K.toBlocks₂₂)
    (hM : d • 1 ≤ M) (hC : ‖K.toBlocks₁₂‖ ≤ C) (i : Fin (Fintype.card I)) :
    min b d / (1+C/b)^2 - ‖signalSchurComplement K-M‖ ≤ hK.eigenvalues₀ i := by
  let L := signalSchurFactor K
  let D : Full := fromBlocks M 0 0 K.toBlocks₂₂
  let A := L*D*Lᵀ
  let H := 1+C/b
  obtain ⟨hL,hInv,hErr⟩ := signalSchurFactor_comparison K hK M hb hB hC
  have hH : 0 < H := add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg ((norm_nonneg _).trans hC) hb.le)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))
  let v := (hK.eigenvectorBasis (e i)).ofLp
  have hv : ‖toLp 2 v‖ = 1 := (hK.eigenvectorBasis).norm_eq_one _
  have hdot : v ⬝ᵥ v = 1 := by rw [dot_self_eq_normSq, hv, one_pow]
  have he : K *ᵥ v = hK.eigenvalues₀ i • v := by
    simpa only [v, IsHermitian.eigenvalues, e, Equiv.symm_apply_apply] using
      hK.mulVec_eigenvectorBasis (e i)
  let z := Lᵀ *ᵥ v
  have hleft : L⁻¹ᵀ *ᵥ z = v := by
    rw [show L⁻¹ᵀ *ᵥ z = (L * L⁻¹)ᵀ *ᵥ v by rw [transpose_mul, ← mulVec_mulVec]]
    rw [mul_nonsing_inv L (L.isUnit_iff_isUnit_det.mp hL), transpose_one, one_mulVec]
  have hInv' : ‖L⁻¹ᵀ‖ ≤ H := by
    rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hlen : 1 ≤ H * ‖toLp 2 z‖ := calc
    _ = ‖toLp 2 (L⁻¹ᵀ *ᵥ z)‖ := by rw [hleft, hv]
    _ ≤ ‖L⁻¹ᵀ‖ * ‖toLp 2 z‖ := L⁻¹ᵀ.l2_opNorm_mulVec (toLp 2 z)
    _ ≤ _ := mul_le_mul_of_nonneg_right hInv' (norm_nonneg _)
  have hsq : 1 ≤ H^2 * (z ⬝ᵥ z) := by
    simpa only [dot_self_eq_normSq, ← mul_pow, one_pow] using
      (pow_le_pow_left₀ zero_le_one hlen 2)
  have hz : min b d * (z ⬝ᵥ z) ≤ z ⬝ᵥ (D *ᵥ z) := by
    rw [dotProduct_block z z, mul_add]
    simp only [D, fromBlocks_mulVec, dotProduct_block z (Sum.elim _ _), zero_mulVec,
      zero_add, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_right (min_le_right b d) (dotProduct_star_self_nonneg _)).trans
        (scalar_form_lower hM _)
    · exact (mul_le_mul_of_nonneg_right (min_le_left b d) (dotProduct_star_self_nonneg _)).trans
        (scalar_form_lower hB _)
  have ha : min b d / H^2 ≤ v ⬝ᵥ (A *ᵥ v) := calc
    _ ≤ min b d * (z ⬝ᵥ z) := by
      apply (div_le_iff₀ (sq_pos_of_pos hH)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hsq (le_min hb.le hd.le)]
    _ ≤ z ⬝ᵥ (D *ᵥ z) := hz
    _ = v ⬝ᵥ (A *ᵥ v) := by
      simp only [A, ← mulVec_mulVec]
      exact (dotProduct_comm _ _).trans (dotProduct_transpose_mulVec L (D *ᵥ z) v)
  have herr : v ⬝ᵥ (A *ᵥ v) - hK.eigenvalues₀ i ≤ ‖signalSchurComplement K - M‖ := by
    let E := toEuclideanCLM (𝕜 := ℝ) (A-K)
    have h := real_inner_le_norm (toLp 2 v) (E (toLp 2 v))
    rw [show E = toEuclideanCLM (𝕜 := ℝ) (A-K) from rfl, inner_toEuclideanCLM,
      sub_mulVec, dotProduct_sub, he, dotProduct_smul, smul_eq_mul, hdot, mul_one,
      hv, one_mul] at h
    have hn := E.le_opNorm (toLp 2 v)
    change ‖E (toLp 2 v)‖ ≤ ‖A-K‖ * ‖toLp 2 v‖ at hn
    rw [hv, mul_one, norm_sub_rev] at hn
    exact h.trans (hn.trans hErr)
  change min b d / H^2 - _ ≤ _
  linarith only [ha, herr]

end Papers.arxiv_2612_50207
