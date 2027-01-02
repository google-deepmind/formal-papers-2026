/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WhitenedLeadingDirection
public import Papers.arxiv_2612_50207.NoiseEdgeSpectralCertificate
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Tactic

/-! # The norm of a polynomial of the whitened noise pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Set Polynomial
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {p q : ℕ}
local notation "K" => Fin p ⊕ Fin q

/-- In the selected orthonormal basis, the whitened ridge pencil is diagonal
with the ordered generalized roots on the diagonal. -/
theorem whitenedRidgePencil_spectrum (S : Matrix K K ℝ) (hS : S.PosSemidef)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    spectrum ℝ (whitenedRidgePencil S x y) = range (fun j ↦ selectedRidgeRoot x y j S) := by
  classical
  let H := whitenedRidgePencil S x y
  obtain ⟨G,hr,_⟩ := selectedWhitenedRidgeBasis_spec S hS hx hy
  have hdiag : H.mulVecLin.toMatrix G.basis G.basis = diagonal G.root := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply]
    change G.basis.repr (whitenedRidgePencil S x y *ᵥ G.basis j) i = _
    rw [G.eigen j, one_mulVec]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  calc
    spectrum ℝ H = spectrum ℝ H.mulVecLin := H.spectrum_mulVecLin.symm
    _ = spectrum ℝ (H.mulVecLin.toMatrix G.basis G.basis) := (H.mulVecLin.spectrum_toMatrix G.basis).symm
    _ = _ := by rw [hdiag, spectrum_diagonal, show G.root = _ from funext hr]

/-- The matrix operator norm of a real polynomial of the whitened pencil
equals the maximum absolute polynomial value on its ordered roots. -/
theorem whitenedRidgePencil_polynomial_norm (S : Matrix K K ℝ) (hS : S.PosSemidef)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (P : Polynomial ℝ) (hd : 0 < Fintype.card K) :
    ‖aeval (whitenedRidgePencil S x y) P‖ =
      sSup (range fun j ↦ |P.eval (selectedRidgeRoot x y j S)|) := by
  classical
  let : Nonempty K := Fintype.card_pos_iff.mp hd
  let H := whitenedRidgePencil S x y
  let W := ridgeWhitening S.toBlocks₁₁ S.toBlocks₂₂ x y
  have hC : (ridgeCrossMatrix S).IsHermitian := by
    apply IsHermitian.ext
    intro a b
    cases a <;> cases b <;> first | exact hS.isHermitian.apply _ _ | simp [ridgeCrossMatrix]
  have hW : W.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hH : H.IsHermitian := by
    change (W * ridgeCrossMatrix S * W).IsHermitian
    simpa only [hW.eq] using isHermitian_mul_mul_conjTranspose W hC
  have hg := IsGreatest.norm_cfc P.eval H P.continuous.continuousOn hH.isSelfAdjoint
  rw [cfc_polynomial P H hH.isSelfAdjoint,
    show spectrum ℝ H = _ from whitenedRidgePencil_spectrum S hS hx hy,
    ← Set.range_comp'] at hg
  simpa only [Real.norm_eq_abs] using hg.csSup_eq.symm

section Inertia
variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem exists_ordered_euclidean_eigenbasis {H : Matrix d d ℝ} (hH : H.IsHermitian) :
    ∃ G : OrderedPencilBasis H 1, G.root = hH.eigenvalues₀ := by
  let hs := isSymmetric_toEuclideanLin_iff.mpr hH
  let b := hs.eigenvectorBasis finrank_euclideanSpace
  let v := b.toBasis.map (WithLp.linearEquiv 2 ℝ (d → ℝ))
  refine ⟨⟨PosDef.one, v, hH.eigenvalues₀, hH.eigenvalues₀_antitone, ?_, ?_⟩, rfl⟩
  · intro i j
    rw [one_mulVec]
    change WithLp.ofLp (b i) ⬝ᵥ WithLp.ofLp (b j) = _
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h
  · intro j
    rw [one_mulVec]
    exact congrArg WithLp.ofLp (hs.apply_eigenvectorBasis finrank_euclideanSpace j)

/-- Each ordered ordinary eigenvalue of C−sB is positive exactly when the
generalized eigenvalue with the same index is greater than s. This also applies
at a repeated threshold root. -/
theorem shiftedPencil_eigenvalue_pos_iff {C B : Matrix d d ℝ}
    (F : OrderedPencilBasis C B) (s : ℝ) (hH : (C - s • B).IsHermitian)
    (j : Fin (Fintype.card d)) :
    0 < hH.eigenvalues₀ j ↔ s < F.root j := by
  obtain ⟨G,hr⟩ := exists_ordered_euclidean_eigenbasis hH
  rw [← hr]
  have hq (v : d → ℝ) (hv : v ≠ 0) :
      0 < generalizedRayleighQuotient (C - s • B) 1 v ↔ s < generalizedRayleighQuotient C B v := by
    have hb : 0 < v ⬝ᵥ (B *ᵥ v) := by
      simpa only [star_trivial] using F.metric_pos.dotProduct_mulVec_pos hv
    have hvv : 0 < v ⬝ᵥ v := by
      simpa only [star_trivial, one_mulVec] using
        (PosDef.one : (1 : Matrix d d ℝ).PosDef).dotProduct_mulVec_pos hv
    simp only [generalizedRayleighQuotient, sub_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, one_mulVec, lt_div_iff₀ hvv, zero_mul, sub_pos, lt_div_iff₀ hb]
  constructor
  · intro h
    obtain ⟨v,hv,hn,hF⟩ := (F.courantFischer j).2 _ (G.leading_finrank j).ge
    exact ((hq v hn).mp (h.trans_le ((G.courantFischer j).1 v hv hn))).trans_le hF
  · intro h
    obtain ⟨v,hv,hn,hG⟩ := (G.courantFischer j).2 _ (F.leading_finrank j).ge
    exact ((hq v hn).mpr (h.trans_le ((F.courantFischer j).1 v hv hn))).trans_le hG

/-- The strict positive eigenvalue count of the ordinary shifted matrix equals
the number of generalized roots above the shift, counted with multiplicities. -/
theorem shiftedPencil_positive_count {C B : Matrix d d ℝ}
    (F : OrderedPencilBasis C B) (s : ℝ) (hH : (C - s • B).IsHermitian) :
    (Finset.univ.filter (fun j ↦ 0 < hH.eigenvalues₀ j)).card =
      (Finset.univ.filter (fun j ↦ s < F.root j)).card := by
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact shiftedPencil_eigenvalue_pos_iff F s hH j

end Inertia

variable {r : ℕ}

private theorem gram_psd (n : ℕ) (W : Matrix (Fin r) K ℝ) : (bulkGram n W).PosSemidef := by
  simpa only [bulkGram, conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_conjTranspose_mul_self W).smul
      (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n:ℝ)⁻¹)

/-- For real data, the ordinary difference C−sB is Hermitian at every real shift. -/
theorem bulkDifferenceHermitian (n : ℕ) (W : Matrix (Fin r) K ℝ) (x y s : ℝ) :
    let S := bulkGram n W
    (ridgeCrossMatrix S - s • ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y).IsHermitian := by
  intro S
  have hS : S.PosSemidef := gram_psd n W
  apply IsHermitian.sub
  · apply IsHermitian.ext
    intro a b
    cases a <;> cases b <;> first | exact hS.isHermitian.apply _ _ | simp [ridgeCrossMatrix]
  · apply IsHermitian.smul _ (show IsSelfAdjoint s from rfl)
    exact ((hS.submatrix Sum.inl).isHermitian.add (isHermitian_one.smul (show IsSelfAdjoint x from rfl))).fromBlocks
      (by simp) ((hS.submatrix Sum.inr).isHermitian.add (isHermitian_one.smul (show IsSelfAdjoint y from rfl)))

/-- The decreasing ordinary eigenvalues of the degree-two matrix C−sB, which is
the negative of the shifted noise pencil. -/
noncomputable def bulkDifferenceEigenvalue (n : ℕ) (W : Matrix (Fin r) K ℝ)
    (x y s : ℝ) (j : Fin (Fintype.card K)) : ℝ := (bulkDifferenceHermitian n W x y s).eigenvalues₀ j

/-- Positive eigenvalues of the ordinary difference matrix correspond, index
by index, to noise roots strictly above s. -/
theorem bulkDifferenceEigenvalue_pos_iff (n : ℕ) (W : Matrix (Fin r) K ℝ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (s : ℝ) (j : Fin (Fintype.card K)) :
    0 < bulkDifferenceEigenvalue n W x y s j ↔ s < selectedRidgeRoot x y j (bulkGram n W) := by
  obtain ⟨F,hr,_⟩ := selectedRidgeBasis_spec (bulkGram n W) (gram_psd n W) hx hy
  rw [← hr j]
  exact shiftedPencil_eigenvalue_pos_iff F s (bulkDifferenceHermitian n W x y s) j

/-- A generalized root exceeding s+ε forces the ordinary eigenvalue of C−sB
with the same index to exceed ε times the ridge lower bound. -/
theorem bulkDifferenceEigenvalue_gt_of_root_gt (n : ℕ) (W : Matrix (Fin r) K ℝ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (s : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (j : Fin (Fintype.card K))
    (hroot : s+ε < selectedRidgeRoot x y j (bulkGram n W)) :
    ε*min x y < bulkDifferenceEigenvalue n W x y s j := by
  let S := bulkGram n W
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  let C := ridgeCrossMatrix S
  have hS : S.PosSemidef := gram_psd n W
  obtain ⟨F,hF,_⟩ := selectedRidgeBasis_spec S hS hx hy
  obtain ⟨G,hG⟩ := exists_ordered_euclidean_eigenbasis (bulkDifferenceHermitian n W x y s)
  obtain ⟨v,hv,hn,hq⟩ := (G.courantFischer j).2 _ (F.leading_finrank j).ge
  have hb : 0 < v ⬝ᵥ (B *ᵥ v) := by
    simpa only [star_trivial] using F.metric_pos.dotProduct_mulVec_pos hn
  have hvv : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial, one_mulVec] using
      (PosDef.one : (1 : Matrix K K ℝ).PosDef).dotProduct_mulVec_pos hn
  have hg : s + ε < generalizedRayleighQuotient C B v :=
    (hroot.trans_eq (hF j).symm).trans_le ((F.courantFischer j).1 v hv hn)
  have hh := (lt_div_iff₀ hb).mp hg
  have hfloor : min x y • 1 ≤ B := ridgeMatrix_lower_bound _ _
    (hS.submatrix Sum.inl) (hS.submatrix Sum.inr) (min_le_left _ _) (min_le_right _ _)
  have hm := (Matrix.le_iff.mp hfloor).dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hm
  change ε*min x y < (bulkDifferenceHermitian n W x y s).eigenvalues₀ j
  rw [← hG]
  apply lt_of_lt_of_le _ hq
  change ε*min x y < generalizedRayleighQuotient (C-s•B) 1 v
  simp only [generalizedRayleighQuotient, sub_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, one_mulVec, lt_div_iff₀ hvv]
  linarith only [hh, mul_le_mul_of_nonneg_left hm hε]

/-- The operator norm of a polynomial of C−sB is its largest absolute value
on the ordinary difference eigenvalues. The matrix inside the polynomial is
itself a degree-two polynomial of the design entries. -/
theorem bulkDifferenceEigenvalue_polynomial_norm (n : ℕ) (W : Matrix (Fin r) K ℝ)
    (x y s : ℝ) (P : Polynomial ℝ) (hd : 0 < Fintype.card K) :
    ‖aeval (-(bulkShiftedPencil n W x y s)) P‖ =
      sSup (range fun j ↦ |P.eval (bulkDifferenceEigenvalue n W x y s j)|) := by
  classical
  let : Nonempty K := Fintype.card_pos_iff.mp hd
  let hH := bulkDifferenceHermitian n W x y s
  have he : -bulkShiftedPencil n W x y s = _ := neg_sub _ _
  rw [he]
  have hr : range hH.eigenvalues = range hH.eigenvalues₀ :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.surjective.range_comp hH.eigenvalues₀
  have hs := hH.spectrum_real_eq_range_eigenvalues.trans hr
  have hh := IsGreatest.norm_cfc P.eval _ P.continuous.continuousOn hH.isSelfAdjoint
  rw [cfc_polynomial P _ hH.isSelfAdjoint, hs, ← Set.range_comp'] at hh
  simpa only [Real.norm_eq_abs, bulkDifferenceEigenvalue, hH] using hh.csSup_eq.symm

/-- The ordinary matrix trace of a polynomial in C−sB sums its scalar values on
all ordinary eigenvalues, including their multiplicities. -/
theorem bulkDifferenceEigenvalue_polynomial_trace (n : ℕ) (W : Matrix (Fin r) K ℝ)
    (x y s : ℝ) (P : Polynomial ℝ) :
    (aeval (-(bulkShiftedPencil n W x y s)) P).trace =
      ∑ j, P.eval (bulkDifferenceEigenvalue n W x y s j) := by
  classical
  let hH := bulkDifferenceHermitian n W x y s
  have he : -bulkShiftedPencil n W x y s = _ := neg_sub _ _
  rw [he, ← cfc_polynomial P _ hH.isSelfAdjoint, hH.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp only [Unitary.coe_star_mul_self, one_mul, trace_diagonal, Function.comp_apply, RCLike.ofReal_real_eq_id,
    id_eq]
  exact (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.sum_comp
    (fun j ↦ P.eval (bulkDifferenceEigenvalue n W x y s j))

end Papers.arxiv_2612_50207.SphericalDesign
