/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedRootCorrection
import Mathlib.Tactic

/-! # The exact deleted score equation in Appendix B.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology Matrix.Norms.L2Operator

section Spectrum
variable {ι : Type*} [Fintype ι] {C B : Matrix ι ι ℝ}
local notation "J" => Fin (Fintype.card ι)

/-- Ridge-metric overlap with a basis vector extracts its coefficient. -/
theorem OrderedPencilBasis.metric_coordinate (F : OrderedPencilBasis C B) (j : J) (v : ι → ℝ) :
    F.basis j ⬝ᵥ (B *ᵥ v) = F.basis.repr v j := by
  conv_lhs => rw [← F.basis.sum_repr v]
  rw [mulVec_sum,dotProduct_sum]
  simp [mulVec_smul,dotProduct_smul,F.orth,mul_ite]

private theorem residual_coordinate (F : OrderedPencilBasis C B) (j : J) (v : ι → ℝ) (t : ℝ) :
    F.basis j ⬝ᵥ pencilResidual C B t v = (F.root j-t)*F.basis.repr v j := by
  have hc : F.basis j ⬝ᵥ (C *ᵥ v) = F.root j * F.basis.repr v j := by
    conv_lhs => rw [← F.basis.sum_repr v]
    rw [mulVec_sum,dotProduct_sum]
    simp [mulVec_smul,F.eigen,dotProduct_smul,F.orth,mul_comm]
  rw [pencilResidual,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,hc,F.metric_coordinate]
  simp only [smul_eq_mul]
  ring

/-- Applying the reduced inverse to the residual recovers exactly the component
off the chosen basis vector. The shift may equal the chosen vector's own root. -/
theorem OrderedPencilBasis.reducedInverse_mulVec_residual (F : OrderedPencilBasis C B)
    (k : J) (t : ℝ) (v : ι → ℝ) (hp : ∀ j : {j : J // j ≠ k}, F.root j.val ≠ t) :
    let W := nonleadingColumns (d := ι) F.basis k
    let D := reducedDiagonalAt (fun j : {j : J // j ≠ k} ↦ F.root j.val) t
    (W*D*Wᵀ) *ᵥ pencilResidual C B t v = v - (F.basis k ⬝ᵥ (B *ᵥ v)) • F.basis k := by
  intro W D
  let c := F.basis.repr v
  let r := pencilResidual C B t v
  have hcoords : D *ᵥ (Wᵀ *ᵥ r) = fun j ↦ c j.val := by
    funext j
    change (diagonal _ *ᵥ _) j = _
    rw [mulVec_diagonal]
    change (F.root j.val-t)⁻¹ * (F.basis j.val ⬝ᵥ r) = c j.val
    rw [show F.basis j.val ⬝ᵥ r = (F.root j.val-t)*c j.val from residual_coordinate F j.val v t]
    exact inv_mul_cancel_left₀ (sub_ne_zero.mpr (hp j)) _
  have htail : W *ᵥ (fun j ↦ c j.val) = ∑ j : {j : J // j ≠ k}, c j.val • F.basis j.val := by
    ext a
    simp [W,nonleadingColumns,mulVec,dotProduct,Finset.sum_apply,mul_comm]
  rw [← mulVec_mulVec,← mulVec_mulVec,hcoords,htail,F.metric_coordinate]
  apply eq_sub_iff_add_eq.mpr
  rw [← Finset.sum_subtype (Finset.univ.erase k) (fun j ↦ by simp : ∀ j : J, j ∈ Finset.univ.erase k ↔ j ≠ k)
    (fun j ↦ c j • F.basis j),Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  exact F.basis.sum_repr v

end Spectrum

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation:max "Tail" dim:arg => {j : Fin N // j ≠ Fin.castLE dim (0 : Fin 2)}
local notation "design" r => viewData (observationColumns r) id

private theorem selected_reduced_residual (dim : 2 ≤ N) {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (S : Matrix I I ℝ) (hS : S.PosSemidef) (v : I → ℝ)
    (hp : ∀ j : Tail dim, selectedRidgeRoot x y j.val S ≠ t) :
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    let w := selectedRidgeDirection x y ((0 : Fin 2).castLE dim) S
    reducedRidgeInverseAt dim x y S t *ᵥ pencilResidual (ridgeCrossMatrix S) B t v =
      v - (w ⬝ᵥ (B *ᵥ v)) • w := by
  obtain ⟨F,hr,hw⟩ := selectedRidgeBasis_spec S hS hx hy
  let k := (0 : Fin 2).castLE dim
  have h := F.reducedInverse_mulVec_residual k t v (fun j ↦ (hr j.val) ▸ hp j)
  dsimp only at h ⊢
  have hb : ⇑F.basis = fun j ↦ selectedRidgeDirection x y j S := funext hw
  simpa only [hb,hr,reducedRidgeInverseAt,k] using h

/-- Unnormalized equations for any eigenvector of the actual deleted pencil.
Keeping its leading coefficient here allows us to prove that rescaling is possible. -/
private theorem deleted_equations (dim : 2 ≤ N) {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) (v : I → ℝ)
    (hp : ∀ j : Tail dim, selectedRidgeRoot x y j.val (empiricalGram Z) ≠ t) :
    let S := empiricalGram Z
    let T := leaveOneOutGram Z i
    let w := selectedRidgeDirection x y ((0 : Fin 2).castLE dim) S
    let c := w ⬝ᵥ (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y *ᵥ v)
    let U := rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) i
    let R := reducedRidgeInverseAt dim x y S t
    let q := Uᵀ *ᵥ v
    ridgeCrossMatrix T *ᵥ v = t • (ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y *ᵥ v) →
      v = c • w - R *ᵥ (U *ᵥ (deletionScoreMatrix t *ᵥ q)) ∧
      rowCorrectionAt dim x y Z i t *ᵥ q = c • (Uᵀ *ᵥ w) := by
  intro S T w c U R q he
  have h := selected_reduced_residual dim hx hy S (empiricalGram_posSemidef Z) v hp
  dsimp only at h
  rw [leaveOneOut_pencilResidual_eq Z i x y t v he,mulVec_neg] at h
  change -(R *ᵥ (U *ᵥ (deletionScoreMatrix t *ᵥ q))) = v-c • w at h
  have hv : v = c • w - R *ᵥ (U *ᵥ (deletionScoreMatrix t *ᵥ q)) := by
    rw [← sub_add_cancel v (c • w),← h]
    abel
  refine ⟨hv,?_⟩
  have hq := congrArg (Uᵀ *ᵥ ·) hv
  simp only [mulVec_sub,mulVec_smul] at hq
  change q = c • (Uᵀ *ᵥ w) - Uᵀ *ᵥ (R *ᵥ (U *ᵥ (deletionScoreMatrix t *ᵥ q))) at hq
  rw [rowCorrectionAt_eq_sandwich,add_mulVec,one_mulVec]
  simp only [← mulVec_mulVec]
  exact eq_sub_iff_add_eq.mp hq

/-- Both identities in eq:loo-correction for a deleted eigenpair. Invertibility of
the score factor and separation from the nonleading poles imply a nonzero leading
coefficient, so the normalized direction is well defined. -/
theorem leaveOneOut_normalized_score_equations (dim : 2 ≤ N) {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) (v : I → ℝ) (hv : v ≠ 0)
    (hp : ∀ j : Tail dim, selectedRidgeRoot x y j.val (empiricalGram Z) ≠ t)
    (hQ : IsUnit (rowCorrectionAt dim x y Z i t)) :
    let S := empiricalGram Z
    let T := leaveOneOutGram Z i
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    let w := selectedRidgeDirection x y ((0 : Fin 2).castLE dim) S
    let c := w ⬝ᵥ (B *ᵥ v)
    let k := c⁻¹ • v
    let U := rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) i
    let h := Uᵀ *ᵥ w
    let q := Uᵀ *ᵥ k
    ridgeCrossMatrix T *ᵥ v = t • (ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y *ᵥ v) →
      c ≠ 0 ∧ w ⬝ᵥ (B *ᵥ k) = 1 ∧
      k = w - reducedRidgeInverseAt dim x y S t *ᵥ (U *ᵥ (deletionScoreMatrix t *ᵥ q)) ∧
      q = (rowCorrectionAt dim x y Z i t)⁻¹ *ᵥ h := by
  intro S T B w c k U h q he
  let Q := rowCorrectionAt dim x y Z i t
  let vq := Uᵀ *ᵥ v
  obtain ⟨hv',hq'⟩ := deleted_equations dim hx hy Z i v hp he
  change Q *ᵥ vq = c • h at hq'
  have hc : c ≠ 0 := by
    intro hz
    have hzq : vq = 0 := (mulVec_injective_iff_isUnit.mpr hQ) (by
      rw [show Q *ᵥ vq = c • h from hq',hz,zero_smul,mulVec_zero])
    change v = c • w - _ *ᵥ (U *ᵥ (deletionScoreMatrix t *ᵥ vq)) at hv'
    rw [hz,hzq,zero_smul,mulVec_zero,mulVec_zero,mulVec_zero,sub_zero] at hv'
    exact hv hv'
  have hnorm : w ⬝ᵥ (B *ᵥ k) = 1 := by
    change w ⬝ᵥ (B *ᵥ (c⁻¹ • v)) = 1
    rw [mulVec_smul,dotProduct_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hc
  have hek : ridgeCrossMatrix T *ᵥ k = t • (ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y *ᵥ k) := by
    dsimp only [k]
    rw [mulVec_smul,mulVec_smul,he,smul_comm]
  obtain ⟨hk,hscore⟩ := deleted_equations dim hx hy Z i k hp hek
  change k = (w ⬝ᵥ (B *ᵥ k)) • w - _ at hk
  change Q *ᵥ q = (w ⬝ᵥ (B *ᵥ k)) • h at hscore
  rw [hnorm,one_smul] at hk hscore
  refine ⟨hc,hnorm,hk,?_⟩
  calc
    q = Q⁻¹ *ᵥ (Q *ᵥ q) := by rw [mulVec_mulVec,nonsing_inv_mul Q (Q.isUnit_iff_isUnit_det.mp hQ),one_mulVec]
    _ = Q⁻¹ *ᵥ h := by rw [hscore]

/-- The coefficient of the selected deleted leading direction along the full leading
direction in the full ridge metric. -/
noncomputable def deletedLeadingCoefficient (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) : ℝ :=
  let j := (0 : Fin 2).castLE dim
  let S := empiricalGram Z
  let w := selectedRidgeDirection x y j S
  let v := selectedRidgeDirection x y j (leaveOneOutGram Z i)
  w ⬝ᵥ (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y *ᵥ v)

/-- The paper's kᵢ, rescaled from the retained-data fit by the full-metric coefficient. -/
noncomputable def rescaledDeletedDirection (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) : I → ℝ :=
  (deletedLeadingCoefficient dim x y Z i)⁻¹ •
    selectedRidgeDirection x y ((0 : Fin 2).castLE dim) (leaveOneOutGram Z i)

/-- The actual full and held-out scores, both using divisor √n, satisfy eq:exactq.
The event includes the conditions under which the ordinary inverses exist. -/
def allDeletedScoreIdentities (dim : 2 ≤ N) (x y : ℝ)
    (r : Fin n → EuclideanSpace ℝ I) : Prop :=
  let Z := design r
  let S := empiricalGram Z
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  let w := selectedRidgeDirection x y ((0 : Fin 2).castLE dim) S
  ∀ i : Fin n, let U := rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) i
    let t := deletedLeadingRoot dim x y Z i
    let k := rescaledDeletedDirection dim x y Z i
    let h := Uᵀ *ᵥ w
    let q := Uᵀ *ᵥ k
    let Q := deletedRootCorrectionMatrix dim x y Z i
    (∀ j : Tail dim, selectedRidgeRoot x y j.val S ≠ t) ∧ IsUnit Q ∧
      deletedLeadingCoefficient dim x y Z i ≠ 0 ∧ w ⬝ᵥ (B *ᵥ k) = 1 ∧
      k = w - reducedRidgeInverseAt dim x y S t *ᵥ (U *ᵥ (deletionScoreMatrix t *ᵥ q)) ∧
      q = Q⁻¹ *ᵥ h

private theorem selected_deleted_equations (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) :
    let T := leaveOneOutGram Z i
    let t := deletedLeadingRoot dim x y Z i
    let v := selectedRidgeDirection x y ((0 : Fin 2).castLE dim) T
    v ≠ 0 ∧ ridgeCrossMatrix T *ᵥ v = t • (ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y *ᵥ v) := by
  intro T t v
  let k := (0 : Fin 2).castLE dim
  have hT : T.PosSemidef := retainedGram_posSemidef _ (fun j ↦ Z j.val) id
  obtain ⟨D,hr,hw⟩ := selectedRidgeBasis_spec T hT hx hy
  constructor
  · change selectedRidgeDirection x y k T ≠ 0
    rw [← hw k]
    exact D.basis.ne_zero k
  · change ridgeCrossMatrix T *ᵥ selectedRidgeDirection x y k T =
      selectedRidgeRoot x y k T • (ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y *ᵥ selectedRidgeDirection x y k T)
    rw [← hr k,← hw k]
    exact D.eigen k

/-- Pole avoidance and invertibility suffice for the identities, including the
normalization, for the selected leading eigenvectors. -/
theorem allDeletedScoreIdentities_iff (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (r : Fin n → EuclideanSpace ℝ I) : allDeletedScoreIdentities dim x y r ↔
      ∀ i : Fin n, (∀ j : Tail dim, selectedRidgeRoot x y j.val (empiricalGram (design r)) ≠
        deletedLeadingRoot dim x y (design r) i) ∧ IsUnit (deletedRootCorrectionMatrix dim x y (design r) i) := by
  refine ⟨fun h i ↦ ⟨(h i).1,(h i).2.1⟩,?_⟩
  intro h i
  let Z := design r
  let v := selectedRidgeDirection x y ((0 : Fin 2).castLE dim) (leaveOneOutGram Z i)
  obtain ⟨hp,hQ⟩ := h i
  obtain ⟨hv,he⟩ := selected_deleted_equations dim hx hy Z i
  exact ⟨hp,hQ,leaveOneOut_normalized_score_equations dim hx hy Z i v hv hp hQ he⟩

/-- The event on which all actual row scores satisfy the identities is Borel. -/
theorem measurableSet_allDeletedScoreIdentities (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    MeasurableSet {r : Fin n → EuclideanSpace ℝ I | allDeletedScoreIdentities dim x y r} := by
  simp_rw [allDeletedScoreIdentities_iff dim hx hy]
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hGram : Measurable (fun r : Fin n → EuclideanSpace ℝ I ↦ empiricalGram (design r)) := by
    apply measurable_jointGram.comp
    unfold observationColumns; fun_prop
  have ht : Measurable (fun r : Fin n → EuclideanSpace ℝ I ↦ deletedLeadingRoot dim x y (design r) i) :=
    (measurable_selectedRidgeRoot _ _ _).comp (measurable_leaveOneOutGram_rows i)
  have hp (j : Tail dim) := (measurableSet_eq_fun
    ((measurable_selectedRidgeRoot x y j.val).comp hGram) ht).compl
  have hsep : MeasurableSet {r : Fin n → EuclideanSpace ℝ I | ∀ j : Tail dim,
      selectedRidgeRoot x y j.val (empiricalGram (design r)) ≠ deletedLeadingRoot dim x y (design r) i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter hp
  have hu : MeasurableSet {M : Matrix (Fin 2) (Fin 2) ℝ | IsUnit M} := by
    simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact (measurableSet_eq_fun continuous_id.matrix_det.measurable measurable_const).compl
  exact hsep.inter (measurable_deletedRootCorrectionMatrix dim x y i hu)

/-- The checked event for the exact inverses implies the score and direction
identities simultaneously for all leading deleted fits. -/
theorem allDeletedScoreIdentities_of_correctionBounds (dim : 2 ≤ N) {x y γ B ε η : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hγ : 0 < γ) (r : Fin n → EuclideanSpace ℝ I)
    (hb : exactDeletedCorrectionBounds dim x y γ B ε η r) : allDeletedScoreIdentities dim x y r := by
  apply (allDeletedScoreIdentities_iff dim hx hy r).mpr
  intro i
  obtain ⟨hsep,hQ,_⟩ := hb.2.2 i
  exact ⟨fun j ↦ (sub_pos.mp (hγ.trans_le (hsep j))).ne,hQ⟩

section Limit
variable {pDim qDim : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "Idx" n => Fin (pDim n) ⊕ Fin (qDim n)

/-- For known means and the original divisor n, the selected fits satisfy both exact
identities simultaneously for all rows with probability tending to one. -/
theorem gaussian_allDeletedScoreIdentities_tendsto_one
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ L g D : ℝ}
    (hx : ∀ n, x n ∈ Icc ℓ L) (hy : ∀ n, y n ∈ Icc ℓ L) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω | g ≤ leadingRidgeGap (dim n) (x n) (y n)
      (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (P n).real {ω | allDeletedScoreIdentities (dim n) (x n) (y n)
      (fun i ↦ R n i ω)}) atTop (𝓝 1) := by
  obtain ⟨B,C,J,_,_,_,h⟩ := gaussian_exactDeletedCorrectionBounds_tendsto_one
    P R S hS hi hlaw dim x y hx hy hℓ hσ hM hg hD hd hgap
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · exact .of_forall fun n ↦ measureReal_mono fun ω he ↦
      allDeletedScoreIdentities_of_correctionBounds (dim n) (hℓ.trans_le (hx n).1)
        (hℓ.trans_le (hy n).1) (half_pos hg) (fun i ↦ R n i ω) he
  · exact .of_forall fun _ ↦ measureReal_le_one

end Limit
end Papers.arxiv_2612_50207
