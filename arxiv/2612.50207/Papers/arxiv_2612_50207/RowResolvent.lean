/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedCompression
import Mathlib.Tactic

/-! # The row matrices of the reduced inverse in Appendix B.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp Real MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation:max "Tail" dim:arg => {j : Fin N // j ≠ Fin.castLE dim (0 : Fin 2)}

/-- The two by two matrix Gᵢ = Zᵢᵀ D₋⁻¹ Zᵢ with the original divisor n. -/
noncomputable def rowResolventGram (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) : Matrix (Fin 2) (Fin 2) ℝ :=
  let t := fun j ↦ selectedRidgeRoot x y j (empiricalGram Z)
  let D := diagonal (fun j : Tail dim ↦ t j.val - t ((0 : Fin 2).castLE dim))
  let V := projectedDeletion dim x y Z i
  Vᵀ * D⁻¹ * V

theorem rowCorrectionMatrix_eq_rowResolventGram (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) :
    rowCorrectionMatrix dim x y Z i = 1 + rowResolventGram dim x y Z i *
      deletionScoreMatrix (selectedRidgeRoot x y ((0 : Fin 2).castLE dim) (empiricalGram Z)) := rfl

/-- The mean of the actual row matrices, including the factor 1/n. -/
noncomputable def meanRowResolventGram (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) := (n : ℝ)⁻¹ • ∑ i, rowResolventGram dim x y Z i

/-- The rows of this matrix give one component of the projected row scores in the
full nonleading basis. Each column rotates with the observations. -/
noncomputable def nonleadingScores (dim : 2 ≤ N) (x y : ℝ) (z : I → E) (a : Fin 2) :
    Matrix (Fin n) (Tail dim) ℝ := fun i j ↦
  fittedRowScore (selectedRidgeDirection x y j.val) z i a

theorem nonleadingScores_eq_projectedDeletion (dim : 2 ≤ N) (x y : ℝ) (z : I → E)
    (i : Fin n) (a : Fin 2) (j : Tail dim) :
    nonleadingScores dim x y z a i j = projectedDeletion dim x y (viewData z id) i j a := by
  let w := selectedRidgeDirection x y j.val (empiricalGram (viewData z id))
  let U := rowDeletionMatrix (viewData z Sum.inl) (viewData z Sum.inr) i
  exact dotProduct_comm (Uᵀ a) w

theorem nonleadingScores_opNorm_le_one (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (z : I → E) (a : Fin 2) : ‖nonleadingScores dim x y z a‖ ≤ 1 := by
  let Z := viewData z id
  let S := empiricalGram Z
  let k := (0 : Fin 2).castLE dim
  let X := viewData z Sum.inl
  let Y := viewData z Sum.inr
  obtain ⟨F, _, hw⟩ := selectedRidgeBasis_spec S (empiricalGram_posSemidef Z) hx hy
  let W := nonleadingColumns (d := I) F.basis k
  have hW : (fun j ↦ selectedRidgeDirection x y j S) = ⇑F.basis := funext fun j ↦ (hw j).symm
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  let w := W *ᵥ ofLp v
  have he := F.nonleading_energy k (ofLp v)
  have hb := ridge_quadratic_eq_sum_rowScore_normSq X Y w x y
  change w ⬝ᵥ (_ *ᵥ w) = ‖v‖^2 at he
  change w ⬝ᵥ (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y *ᵥ w) =
    (∑ i, ‖rowScore X Y w i‖^2) + x * ‖toLp 2 (w ∘ Sum.inl)‖^2 +
      y * ‖toLp 2 (w ∘ Sum.inr)‖^2 at hb
  have hr : ∑ i, ‖rowScore X Y w i‖^2 ≤ ‖v‖^2 := by
    linarith only [he, hb, mul_nonneg hx.le (sq_nonneg ‖toLp 2 (w ∘ Sum.inl)‖),
      mul_nonneg hy.le (sq_nonneg ‖toLp 2 (w ∘ Sum.inr)‖)]
  have heq (i : Fin n) :
      (nonleadingScores dim x y z a *ᵥ ofLp v) i = rowScore X Y w i a := by
    change (∑ j, nonleadingScores dim x y z a i j * v j) = _
    simp_rw [nonleadingScores_eq_projectedDeletion]
    let U := rowDeletionMatrix X Y i
    change ((nonleadingColumns (d := I) (fun j ↦ selectedRidgeDirection x y j S) k)ᵀ * U)ᵀ a
      ⬝ᵥ ofLp v = (Uᵀ *ᵥ (W *ᵥ ofLp v)) a
    rw [hW, transpose_mul, transpose_transpose, mulVec_mulVec]
    rfl
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖toLp 2 (nonleadingScores dim x y z a *ᵥ ofLp v)‖^2 ≤ _
  rw [EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hr
  rw [show toLp 2 (nonleadingScores dim x y z a *ᵥ ofLp v) i = rowScore X Y w i a from heq i,
    ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (rowScore X Y w i) a) 2

/-- The bounded weights equal the ordinary reduced inverse whenever the leading gap is at least g. -/
noncomputable def boundedReducedWeight (dim : 2 ≤ N) (x y g : ℝ)
    (S : Matrix I I ℝ) (j : Tail dim) : ℝ :=
  -(max g (selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S - selectedRidgeRoot x y j.val S))⁻¹

theorem boundedReducedWeight_eq_inverse (dim : 2 ≤ N) {x y g : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hg : 0 < g) (S : Matrix I I ℝ) (hS : S.PosSemidef) (hgap : g ≤ leadingRidgeGap dim x y S) :
    let t := fun j ↦ selectedRidgeRoot x y j S
    (diagonal (fun j : Tail dim ↦ t j.val - t ((0 : Fin 2).castLE dim)))⁻¹ =
      diagonal (boundedReducedWeight dim x y g S) := by
  intro t
  obtain ⟨F, hr, _⟩ := selectedRidgeBasis_spec S hS hx hy
  let k := (0 : Fin 2).castLE dim
  let l := (1 : Fin 2).castLE dim
  have hsep (j : Tail dim) : g ≤ t k - t j.val := by
    have hj : l ≤ j.val := by
      change 1 ≤ j.val.val
      by_contra! h
      exact j.property (Fin.ext (by change j.val.val = 0; omega))
    have h := F.decreasing hj
    rw [hr,hr] at h
    change g ≤ t k - t l at hgap
    change t j.val ≤ t l at h
    linarith only [hgap,h]
  apply inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  have hd (j : Tail dim) :
      (t j.val - t k) * boundedReducedWeight dim x y g S j = 1 := by
    change _ * -(max g (t k - t j.val))⁻¹ = _
    rw [max_eq_right (hsep j), ← neg_sub (t k) (t j.val), neg_mul_neg,
      mul_inv_cancel₀ (hg.trans_le (hsep j)).ne']
  change diagonal (fun j : Tail dim ↦ (t j.val - t k) * boundedReducedWeight dim x y g S j) = _
  simp only [hd, diagonal_one]

local notation:max "gramOf" z:arg => empiricalGram (viewData z id)

/-- The observation-space matrix whose diagonal gives one entry of the bounded row matrix. -/
noncomputable def rowKernel (dim : 2 ≤ N) (x y g : ℝ) (z : I → E) (a b : Fin 2) :=
  nonleadingScores dim x y z a * diagonal (boundedReducedWeight dim x y g (gramOf z)) *
    (nonleadingScores dim x y z b)ᵀ

private theorem rowKernel_apply (dim : 2 ≤ N) (x y g : ℝ) (z : I → E) (a b : Fin 2)
    (u : E) :
    toEuclideanCLM (𝕜 := ℝ) (rowKernel dim x y g z a b) u =
      ∑ j : Tail dim, (boundedReducedWeight dim x y g (gramOf z) j *
        ⟪toLp 2 ((nonleadingScores dim x y z b)ᵀ j),u⟫) •
          toLp 2 ((nonleadingScores dim x y z a)ᵀ j) := by
  let A := nonleadingScores dim x y z a
  let B := nonleadingScores dim x y z b
  let w := boundedReducedWeight dim x y g (gramOf z)
  have hb (j : Tail dim) : (Bᵀ *ᵥ ofLp u) j = ⟪toLp 2 (Bᵀ j),u⟫ := by
    simp [mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  ext i
  change ((A * diagonal w * Bᵀ) *ᵥ ofLp u) i = _
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  change (∑ j, A i j * (diagonal w *ᵥ (Bᵀ *ᵥ ofLp u)) j) = _
  simp only [mulVec_diagonal, hb, ofLp_sum, Finset.sum_apply, ofLp_smul, Pi.smul_apply,
    smul_eq_mul, transpose_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

private theorem column_measurable (dim : 2 ≤ N) (x y : ℝ) (a : Fin 2) (j : Tail dim) :
    Measurable (fun z : I → E ↦ toLp 2 ((nonleadingScores dim x y z a)ᵀ j)) := by
  apply (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp
  apply Measurable.of_eval
  intro i
  exact (by fun_prop : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v a)).comp
    (measurable_fittedRowScore _ (measurable_selectedRidgeDirection _ _ _) i)

private theorem weight_measurable (dim : 2 ≤ N) (x y g : ℝ) (j : Tail dim) :
    Measurable (fun z : I → E ↦ boundedReducedWeight dim x y g (gramOf z) j) := by
  have hm (k : Fin N) := (measurable_selectedRidgeRoot x y k).comp (measurable_jointGram (n := n))
  unfold boundedReducedWeight
  fun_prop

private theorem kernel_measurable (dim : 2 ≤ N) (x y g : ℝ) (a b : Fin 2) (u : E) :
    Measurable (fun z : I → E ↦ toEuclideanCLM (𝕜 := ℝ) (rowKernel dim x y g z a b) u) := by
  simp_rw [rowKernel_apply]
  have hcol := column_measurable (n := n) dim x y
  have hw := weight_measurable (n := n) dim x y g
  fun_prop

private theorem kernel_rotate (dim : 2 ≤ N) (x y g : ℝ) (a b : Fin 2)
    (O : E ≃ₗᵢ[ℝ] E) (z : I → E) (u : E) :
    toEuclideanCLM (𝕜 := ℝ) (rowKernel dim x y g (fun j ↦ O (z j)) a b) (O u) =
      O (toEuclideanCLM (𝕜 := ℝ) (rowKernel dim x y g z a b) u) := by
  have hcol (l : Fin 2) (j : Tail dim) :
      toLp 2 ((nonleadingScores dim x y (fun j ↦ O (z j)) l)ᵀ j) =
        O (toLp 2 ((nonleadingScores dim x y z l)ᵀ j)) :=
    fittedScoreColumn_rotate (selectedRidgeDirection x y j.val) l z O
  simp only [rowKernel_apply, empiricalGram_rotateRows, hcol, O.inner_map_map, map_sum, map_smul]

private theorem kernel_opNorm (dim : 2 ≤ N) {x y g : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hg : 0 < g) (z : I → E) (a b : Fin 2) : ‖rowKernel dim x y g z a b‖ ≤ 1/g := by
  let A := nonleadingScores dim x y z a
  let B := nonleadingScores dim x y z b
  let D := diagonal (boundedReducedWeight dim x y g (gramOf z))
  have hD : ‖D‖ ≤ 1/g := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    simp only [boundedReducedWeight, norm_neg, Real.norm_eq_abs, abs_inv,
      abs_of_pos (lt_of_lt_of_le hg (le_max_left _ _)), one_div]
    exact inv_anti₀ hg (le_max_left _ _)
  have hB : ‖Bᵀ‖ ≤ 1 := by
    simpa only [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] using
      nonleadingScores_opNorm_le_one dim hx hy z b
  have hA := nonleadingScores_opNorm_le_one dim hx hy z a
  have hAD := (l2_opNorm_mul A D).trans (mul_le_mul hA hD (norm_nonneg _) zero_le_one)
  exact (l2_opNorm_mul (A*D) Bᵀ).trans ((mul_le_mul hAD hB (norm_nonneg _) (by positivity)).trans_eq
    (by ring))

/-- Symmetrizing the observation-space matrix doubles its diagonal. -/
noncomputable def symmetricRowKernel (dim : 2 ≤ N) (x y g : ℝ) (a b : Fin 2)
    (z : I → E) := toEuclideanCLM (𝕜 := ℝ) (rowKernel dim x y g z a b) +
      toEuclideanCLM (𝕜 := ℝ) (rowKernel dim x y g z b a)

theorem symmetricRowKernel_properties (dim : 2 ≤ N) {x y g : ℝ} (hx : 0 < x)
    (hy : 0 < y) (hg : 0 < g) (a b : Fin 2) :
    let A := symmetricRowKernel (n := n) dim x y g a b
    (∀ u, Measurable (fun z ↦ A z u)) ∧
    (∀ O : E ≃ₗᵢ[ℝ] E, ∀ z u, A (fun j ↦ O (z j)) (O u) = O (A z u)) ∧
    (∀ z u v, ⟪u,A z v⟫ = ⟪v,A z u⟫) ∧ ∀ z, ‖A z‖ ≤ 2/g := by
  intro A
  refine ⟨fun u ↦ (kernel_measurable dim x y g a b u).add (kernel_measurable dim x y g b a u),
    ?_, ?_, ?_⟩
  · intro O z u
    simp only [A, symmetricRowKernel, _root_.add_apply, map_add, kernel_rotate]
  · intro z u v
    have h (l m : Fin 2) : ⟪u,toEuclideanCLM (𝕜 := ℝ) (rowKernel dim x y g z l m) v⟫ =
        ⟪v,toEuclideanCLM (𝕜 := ℝ) (rowKernel dim x y g z m l) u⟫ := by
      simp only [rowKernel_apply, inner_sum, real_inner_smul_right]
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_comm u, real_inner_comm v]
      ring
    simp only [A, symmetricRowKernel, _root_.add_apply, inner_add_right]
    rw [h a b, h b a, add_comm]
  · intro z
    apply (norm_add_le _ _).trans
    rw [l2_opNorm_toEuclideanCLM, l2_opNorm_toEuclideanCLM]
    exact (add_le_add (kernel_opNorm dim hx hy hg z a b) (kernel_opNorm dim hx hy hg z b a)).trans_eq (by ring)

theorem symmetricRowKernel_diagonal (dim : 2 ≤ N) {x y g : ℝ} (hx : 0 < x)
    (hy : 0 < y) (hg : 0 < g) (z : I → E) (a b : Fin 2) (i : Fin n)
    (hgap : g ≤ leadingRidgeGap dim x y (empiricalGram (viewData z id))) :
    let e := EuclideanSpace.single i (1 : ℝ)
    ⟪e,symmetricRowKernel dim x y g a b z e⟫ = 2 * rowResolventGram dim x y (viewData z id) i a b := by
  intro e
  simp only [rowResolventGram]
  rw [boundedReducedWeight_eq_inverse dim hx hy hg _ (empiricalGram_posSemidef _) hgap]
  simp only [symmetricRowKernel, _root_.add_apply, inner_add_right, rowKernel_apply, inner_sum]
  simp only [e, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, transpose_apply]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]
  simp only [ofLp_smul, Pi.smul_apply, smul_eq_mul, transpose_apply, nonleadingScores_eq_projectedDeletion]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem measurable_sandwich_inv {ι k Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (V : Ω → Matrix ι k ℝ) (D : Ω → Matrix ι ι ℝ)
    (hV : ∀ j a, Measurable (fun z ↦ V z j a)) (hD : Measurable D) :
    Measurable (fun z ↦ (V z)ᵀ * (D z)⁻¹ * V z) := by
  have hdet := (continuous_id.matrix_det (n := ι) (R := ℝ)).measurable.comp hD
  have hadj := (continuous_id.matrix_adjugate (n := ι) (R := ℝ)).measurable.comp hD
  have hinv (j l : ι) : Measurable (fun z ↦ ((D z)⁻¹) j l) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact hdet.inv.mul ((measurable_pi_apply l).comp ((measurable_pi_apply j).comp hadj))
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro b
  simp only [Matrix.mul_apply, transpose_apply]
  exact Finset.measurable_fun_sum _ fun l _ ↦
    (Finset.measurable_fun_sum _ fun j _ ↦ (hV j a).mul (hinv j l)).mul (hV l b)

/-- Gram selection and the ordinary matrix inverse give a Borel row statistic, also at ties. -/
theorem measurable_rowResolventGram (dim : 2 ≤ N) (x y : ℝ) (i : Fin n) :
    Measurable (fun z : I → E ↦ rowResolventGram dim x y (viewData z id) i) := by
  let k := (0 : Fin 2).castLE dim
  let V (z : I → E) := projectedDeletion dim x y (viewData z id) i
  let D (z : I → E) := diagonal (fun j : Tail dim ↦ selectedRidgeRoot x y j.val (gramOf z) -
    selectedRidgeRoot x y k (gramOf z))
  have hV (j : Tail dim) (a : Fin 2) : Measurable (fun z ↦ V z j a) := by
    simp only [V, ← nonleadingScores_eq_projectedDeletion]
    exact (by fun_prop : Measurable (fun v : E ↦ v i)).comp (column_measurable dim x y a j)
  have ht (j : Fin N) : Measurable (fun z : I → E ↦ selectedRidgeRoot x y j (gramOf z)) :=
    (measurable_selectedRidgeRoot x y j).comp measurable_jointGram
  apply measurable_sandwich_inv V D hV
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro l
  by_cases h : j = l
  · subst l
    simp only [D, diagonal_apply_eq]
    exact (ht j.val).sub (ht k)
  · simp only [D, diagonal_apply_ne _ h]
    exact measurable_const

end Papers.arxiv_2612_50207
