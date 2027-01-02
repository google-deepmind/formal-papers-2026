/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OrderedPencil
public import Papers.arxiv_2612_50207.ScoreCovarianceNorm
public import Papers.arxiv_2612_50207.SeparatedSmoothing
import Mathlib.Tactic

/-! # Score covariance weights in the edge trace expansion -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix
open scoped Matrix.Norms.L2Operator
variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The two scores formed from one direction of the noise pencil. Their covariance
under the sample Gram matrix is the matrix V_k in the edge trace expansion. -/
noncomputable def edgeModeWeight (S : Matrix I I ℝ) (w : I → ℝ) : Two :=
  scoreCovariance S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)

/-- The two cross entries can be computed using either cross block of the Gram matrix. -/
theorem edgeModeWeight_eq_blocks {S : Matrix I I ℝ} (hS : S.IsHermitian) (w : I → ℝ) :
    let a := w ∘ Sum.inl
    let b := w ∘ Sum.inr
    edgeModeWeight S w =
      !![a ⬝ᵥ S.toBlocks₁₁ *ᵥ a, a ⬝ᵥ S.toBlocks₁₂ *ᵥ b;
         b ⬝ᵥ S.toBlocks₂₁ *ᵥ a, b ⬝ᵥ S.toBlocks₂₂ *ᵥ b] := by
  have he : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
    ext i j
    exact (hS.apply (Sum.inr i) (Sum.inl j)).symm
  dsimp only
  rw [he,dotProduct_transpose_mulVec]
  rfl

/-- Ridge normalization bounds the trace for any choice of generalized
eigenbasis, including in a repeated eigenspace. -/
theorem ordered_edgeModeWeight_bounds {S : Matrix I I ℝ} {x y : ℝ}
    (hS : S.PosSemidef) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (F : OrderedPencilBasis (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y))
    (j : Fin (Fintype.card I)) :
    (edgeModeWeight S (F.basis j)).PosSemidef ∧ (edgeModeWeight S (F.basis j)).trace ≤ 1 := by
  let w := F.basis j
  let a := w ∘ Sum.inl
  let b := w ∘ Sum.inr
  constructor
  · have hs : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
      ext i j
      exact (hS.isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
    rw [edgeModeWeight,scoreCovariance_eq_congruence,← hs,fromBlocks_toBlocks]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same (scoreMap a b)
  · have hn : w ⬝ᵥ (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y *ᵥ w) = 1 := by
      simpa [w] using F.orth j j
    rw [ridgeMatrix,fromBlocks_mulVec,dotProduct_block] at hn
    change a ⬝ᵥ ((S.toBlocks₁₁ + x • 1) *ᵥ a + 0 *ᵥ b) +
      b ⬝ᵥ (0 *ᵥ a + (S.toBlocks₂₂ + y • 1) *ᵥ b) = 1 at hn
    simp only [zero_mulVec,add_zero,zero_add,add_mulVec,smul_mulVec,one_mulVec,
      dotProduct_add,dotProduct_smul,smul_eq_mul] at hn
    have htr : (edgeModeWeight S w).trace =
        a ⬝ᵥ (S.toBlocks₁₁ *ᵥ a) + b ⬝ᵥ (S.toBlocks₂₂ *ᵥ b) := by
      simp [edgeModeWeight,scoreCovariance,trace,Fin.sum_univ_two,a,b]
    change (edgeModeWeight S w).trace ≤ 1
    rw [htr]
    have h₁ : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (a i)
    have h₂ : 0 ≤ b ⬝ᵥ b := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (b i)
    linarith only [hn,mul_nonneg hx h₁,mul_nonneg hy h₂]

private theorem norm_mode_le_one {A : Two} (hA : A.PosSemidef) (ht : A.trace ≤ 1) :
    ‖A‖ ≤ 1 := by
  let h := hA.isHermitian
  have hb (i : Fin 2) : h.eigenvalues i ≤ 1 := by
    apply le_trans _ ht
    rw [h.trace_eq_sum_eigenvalues,Fin.sum_univ_two]
    fin_cases i
    · exact le_add_of_nonneg_right (hA.eigenvalues_nonneg 1)
    · exact le_add_of_nonneg_left (hA.eigenvalues_nonneg 0)
  calc
    ‖A‖ = ‖diagonal h.eigenvalues‖ := by
      conv_lhs => rw [h.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,Function.id_comp,
        ← Unitary.coe_star,CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
    _ ≤ 1 := by
      rw [l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hA.eigenvalues_nonneg i)] using hb i

/-- A nonnegative weighted sum of score covariance matrices of trace at most one
has operator norm at most the sum of the scalar weights. -/
theorem norm_weighted_modes_le {J : Type*} (T : Finset J) (V : J → Two) (c : J → ℝ)
    (hV : ∀ j ∈ T, (V j).PosSemidef) (htr : ∀ j ∈ T, (V j).trace ≤ 1)
    (hc : ∀ j ∈ T, 0 ≤ c j) : ‖∑ j ∈ T, c j • V j‖ ≤ ∑ j ∈ T, c j := by
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_smul,Real.norm_of_nonneg (hc j hj)]
  exact mul_le_of_le_one_right (hc j hj) (norm_mode_le_one (hV j hj) (htr j hj))

/-- At and above the largest root the smoothing kernel is nonnegative and has
a uniform upper bound, including at ties. -/
theorem exterior_smoothed_weight_bounds {η d s t : ℝ} (hη : 0 < η) (hd : d ≤ s) (ht : s ≤ t) :
    0 ≤ smoothedInverseWeight η (t-d) ∧ smoothedInverseWeight η (t-d) ≤ 1/(2*η) := by
  exact ⟨div_nonneg (sub_nonneg.mpr (hd.trans ht)) (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    (le_abs_self _).trans (abs_smoothedInverseWeight_le hη _)⟩

/-- For a mode below the leading root, the reciprocal of its gap gives a bound
uniform in the exterior evaluation point and the smoothing parameter. -/
theorem exterior_smoothed_weight_le_inv_gap {η d s t : ℝ} (hd : d < s) (ht : s ≤ t) :
    smoothedInverseWeight η (t-d) ≤ 1/(s-d) := by
  have hp : 0 < t-d := sub_pos.mpr (hd.trans_le ht)
  have hd' : 0 < s-d := sub_pos.mpr hd
  rw [smoothedInverseWeight,div_le_div_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hp)
    (sq_nonneg _)) hd']
  nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr ht),sq_nonneg η]

end Papers.arxiv_2612_50207.SphericalDesign
