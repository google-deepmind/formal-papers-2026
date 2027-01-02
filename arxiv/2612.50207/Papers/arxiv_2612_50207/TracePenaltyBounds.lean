/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.NormalizedTraceBounds
public import Papers.arxiv_2612_50207.ReducedInversePerturbation
import Mathlib.Tactic

/-! # The normalized trace and the correction matrix along the penalty path -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped Matrix.Norms.L2Operator NNReal

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ
local notation "N" => Fintype.card I
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The four normalized block traces of the reduced inverse for the fitted Gram matrix. -/
noncomputable def ridgeTraceMatrix (n : ℕ) (S : M) (dim : 2 ≤ N) (x y : ℝ) : Two :=
  normalizedTraceMatrix n (reducedRidgeInverse dim x y S) S

/-- The matrix I + G₀ Eₛ before inversion in the covariance correction. -/
noncomputable def ridgeTraceFactor (n : ℕ) (S : M) (dim : 2 ≤ N) (x y : ℝ) : Two :=
  1 + ridgeTraceMatrix n S dim x y *
    deletionScoreMatrix (selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S)

/-- On observed data this is the matrix inverted by the estimator. -/
theorem ridgeTraceFactor_empiricalGram {n : ℕ} (dim : 2 ≤ N) (x y : ℝ) (Z : Matrix (Fin n) I ℝ) :
    ridgeTraceFactor n (empiricalGram Z) dim x y = traceCorrectionMatrix dim x y Z := rfl

/-- An operator-norm bound on the change in G₀ per unit change in the two penalties. -/
noncomputable def traceMatrixLipschitzBound (D M₀ ℓ g : ℝ) : ℝ :=
  (2*D*M₀) * reducedInverseLipschitzBound M₀ ℓ g

/-- A bound for the change in I + G₀ Eₛ, accounting also for the change in s. -/
noncomputable def traceFactorLipschitzBound (D M₀ ℓ g : ℝ) : ℝ :=
  2*traceMatrixLipschitzBound D M₀ ℓ g + (2*D*M₀*(1/(ℓ*g)))*(M₀/ℓ^2)

theorem traceFactorLipschitzBound_nonneg {D M₀ ℓ g : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M₀)
    (hℓ : 0 < ℓ) (hg : 0 < g) : 0 ≤ traceFactorLipschitzBound D M₀ ℓ g := by
  unfold traceFactorLipschitzBound traceMatrixLipschitzBound reducedInverseLipschitzBound
  positivity

private theorem ratio_coeff_le (n : ℕ) (S : M) {D M₀ : ℝ} (hD : ((p:ℝ)+q)/n ≤ D)
    (hM : ‖S‖ ≤ M₀) : (2*(((p:ℝ)+q)/n))*‖S‖ ≤ 2*D*M₀ := by
  have hb : 0 ≤ D := (by positivity : 0 ≤ ((p:ℝ)+q)/n).trans hD
  exact mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num)) hM (norm_nonneg _) (by positivity)

/-- A uniform norm bound for G₀ on the separated part of the penalty path. -/
theorem ridgeTraceMatrix_opNorm_le (n : ℕ) (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {D M₀ g ℓ x y : ℝ} (hD : ((p:ℝ)+q)/n ≤ D) (hM : ‖S‖ ≤ M₀) (hg : 0 < g)
    (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hgap : g ≤ leadingRidgeGap dim x y S) :
    ‖ridgeTraceMatrix n S dim x y‖ ≤ 2*D*M₀*(1/(ℓ*g)) := by
  have hC := ratio_coeff_le n S hD hM
  have hC₀ : 0 ≤ 2*D*M₀ := (by positivity : 0 ≤ (2*(((p:ℝ)+q)/n))*‖S‖).trans hC
  exact (normalizedTraceMatrix_opNorm_le n (reducedRidgeInverse dim x y S) S).trans
    (mul_le_mul hC (reducedRidgeInverse_opNorm_le S hS dim hg hℓ hx hy hgap) (norm_nonneg _) hC₀)

/-- Each of the four entries is Lipschitz in the two penalties under a common gap. -/
theorem ridgeTraceMatrix_sub_entry_le_penalty (n : ℕ) (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {D M₀ g ℓ x y x' y' : ℝ} (hD : ((p:ℝ)+q)/n ≤ D) (hM : ‖S‖ ≤ M₀)
    (hg : 0 < g) (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hx' : ℓ ≤ x') (hy' : ℓ ≤ y')
    (hgap : g ≤ leadingRidgeGap dim x y S) (hgap' : g ≤ leadingRidgeGap dim x' y' S)
    (i j : Fin 2) :
    |(ridgeTraceMatrix n S dim x y - ridgeTraceMatrix n S dim x' y') i j| ≤
      (D*M₀*reducedInverseLipschitzBound M₀ ℓ g)*max |x-x'| |y-y'| := by
  have hb : 0 ≤ D := (by positivity : 0 ≤ ((p:ℝ)+q)/n).trans hD
  have hC := mul_le_mul hD hM (norm_nonneg _) hb
  have hR := reducedRidgeInverse_sub_opNorm_le_penalty S hS dim hM hg hℓ hx hy hx' hy' hgap hgap'
  have hM₀ := (norm_nonneg S).trans hM
  apply (normalizedTraceMatrix_sub_entry_le n (reducedRidgeInverse dim x y S)
    (reducedRidgeInverse dim x' y' S) S i j).trans
  exact (mul_le_mul hC hR (norm_nonneg _) (mul_nonneg hb hM₀)).trans_eq (by ring)

/-- When (p+q)/n is bounded, the operator-norm Lipschitz constant is independent of dimension. -/
theorem ridgeTraceMatrix_sub_opNorm_le_penalty (n : ℕ) (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {D M₀ g ℓ x y x' y' : ℝ} (hD : ((p:ℝ)+q)/n ≤ D) (hM : ‖S‖ ≤ M₀)
    (hg : 0 < g) (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hx' : ℓ ≤ x') (hy' : ℓ ≤ y')
    (hgap : g ≤ leadingRidgeGap dim x y S) (hgap' : g ≤ leadingRidgeGap dim x' y' S) :
    ‖ridgeTraceMatrix n S dim x y - ridgeTraceMatrix n S dim x' y'‖ ≤
      traceMatrixLipschitzBound D M₀ ℓ g * max |x-x'| |y-y'| := by
  have hC := ratio_coeff_le n S hD hM
  have hC₀ : 0 ≤ 2*D*M₀ := (by positivity : 0 ≤ (2*(((p:ℝ)+q)/n))*‖S‖).trans hC
  have hR := reducedRidgeInverse_sub_opNorm_le_penalty S hS dim hM hg hℓ hx hy hx' hy' hgap hgap'
  apply (normalizedTraceMatrix_sub_opNorm_le n (reducedRidgeInverse dim x y S)
    (reducedRidgeInverse dim x' y' S) S).trans
  exact (mul_le_mul hC hR (norm_nonneg _) hC₀).trans_eq (mul_assoc ..).symm

/-- The four traces form a Lipschitz matrix-valued map on a uniformly separated search set. -/
theorem ridgeTraceMatrix_lipschitzOnWith (n : ℕ) (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {D M₀ g ℓ : ℝ} (hD : ((p:ℝ)+q)/n ≤ D) (hM : ‖S‖ ≤ M₀) (hg : 0 < g) (hℓ : 0 < ℓ)
    (K : Set (ℝ × ℝ)) (hk : ∀ z ∈ K, ℓ ≤ z.1 ∧ ℓ ≤ z.2 ∧ g ≤ leadingRidgeGap dim z.1 z.2 S) :
    LipschitzOnWith (Real.toNNReal (traceMatrixLipschitzBound D M₀ ℓ g))
      (fun z : ℝ × ℝ ↦ ridgeTraceMatrix n S dim z.1 z.2) K := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz t ht
  obtain ⟨hx, hy, hgap⟩ := hk z hz
  obtain ⟨hx', hy', hgap'⟩ := hk t ht
  have hD₀ : 0 ≤ D := (by positivity : 0 ≤ ((p:ℝ)+q)/n).trans hD
  have hM₀ := (norm_nonneg S).trans hM
  have hc : 0 ≤ traceMatrixLipschitzBound D M₀ ℓ g := by
    unfold traceMatrixLipschitzBound reducedInverseLipschitzBound
    positivity
  rw [dist_eq_norm, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hc]
  exact ridgeTraceMatrix_sub_opNorm_le_penalty n S hS dim hD hM hg hℓ hx hy hx' hy' hgap hgap'

/-- The exchange matrix cancels, so a change in Eₛ has norm equal to the change in s. -/
theorem deletionScoreMatrix_sub_opNorm_eq (s t : ℝ) : ‖deletionScoreMatrix s - deletionScoreMatrix t‖ =
    |s-t| := by
  have h : deletionScoreMatrix s - deletionScoreMatrix t = (s-t) • (1 : Two) := by
    simp only [deletionScoreMatrix, sub_smul]
    abel
  rw [h, norm_smul, Real.norm_eq_abs, norm_one, mul_one]

/-- Lipschitz estimate for the matrix inverted by the trace correction on a separated path. -/
theorem ridgeTraceFactor_sub_opNorm_le_penalty (n : ℕ) (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {D M₀ g ℓ x y x' y' : ℝ} (hD : ((p:ℝ)+q)/n ≤ D) (hM : ‖S‖ ≤ M₀)
    (hg : 0 < g) (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hx' : ℓ ≤ x') (hy' : ℓ ≤ y')
    (hgap : g ≤ leadingRidgeGap dim x y S) (hgap' : g ≤ leadingRidgeGap dim x' y' S) :
    ‖ridgeTraceFactor n S dim x y - ridgeTraceFactor n S dim x' y'‖ ≤
      traceFactorLipschitzBound D M₀ ℓ g * max |x-x'| |y-y'| := by
  let G := ridgeTraceMatrix n S dim x y
  let G' := ridgeTraceMatrix n S dim x' y'
  let k := (0 : Fin 2).castLE dim
  let s := selectedRidgeRoot x y k S
  let t := selectedRidgeRoot x' y' k S
  let d := max |x-x'| |y-y'|
  have hd : 0 ≤ d := (abs_nonneg _).trans (le_max_left _ _)
  have hE : ‖deletionScoreMatrix s‖ ≤ 2 := by
    obtain ⟨F,hr,_⟩ := selectedRidgeBasis_spec S hS (hℓ.trans_le hx) (hℓ.trans_le hy)
    have hroot := (isRidgeRoot_iff_exists_ordered_root S F).2 ⟨k,rfl⟩
    have hs := abs_le.mpr (ridgeRoot_mem_Icc S hS (hℓ.trans_le hx) (hℓ.trans_le hy) hroot)
    rw [deletionScoreMatrix_opNorm, show s = F.root k from (hr k).symm]
    linarith
  have hE' : ‖deletionScoreMatrix s - deletionScoreMatrix t‖ ≤ M₀/ℓ^2*d := by
    rw [deletionScoreMatrix_sub_opNorm_eq]
    exact (selectedRidgeRoot_sub_le_penalty S hS hℓ hx hy hx' hy' k).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        ((ridgeCrossMatrix_opNorm_le S).trans hM) (sq_nonneg ℓ)) hd)
  have hG := ridgeTraceMatrix_sub_opNorm_le_penalty n S hS dim hD hM hg hℓ hx hy hx' hy' hgap hgap'
  have hG' := ridgeTraceMatrix_opNorm_le n S hS dim hD hM hg hℓ hx' hy' hgap'
  have heq : ridgeTraceFactor n S dim x y - ridgeTraceFactor n S dim x' y' =
      (G-G')*deletionScoreMatrix s + G'*(deletionScoreMatrix s-deletionScoreMatrix t) := by
    change (1+G*deletionScoreMatrix s)-(1+G'*deletionScoreMatrix t) = _
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [heq]
  apply (norm_add_le _ _).trans
  have h₁ := (l2_opNorm_mul (G-G') (deletionScoreMatrix s)).trans
    (mul_le_mul hG hE (norm_nonneg _) ((norm_nonneg (G-G')).trans hG))
  have h₂ := (l2_opNorm_mul G' (deletionScoreMatrix s-deletionScoreMatrix t)).trans
    (mul_le_mul hG' hE' (norm_nonneg _) ((norm_nonneg G').trans hG'))
  exact (add_le_add h₁ h₂).trans_eq (by dsimp [traceFactorLipschitzBound, d]; ring)

/-- On a uniformly separated search set the same constant works for every pair of penalties. -/
theorem ridgeTraceFactor_lipschitzOnWith (n : ℕ) (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {D M₀ g ℓ : ℝ} (hD : ((p:ℝ)+q)/n ≤ D) (hM : ‖S‖ ≤ M₀) (hg : 0 < g) (hℓ : 0 < ℓ)
    (K : Set (ℝ × ℝ)) (hk : ∀ z ∈ K, ℓ ≤ z.1 ∧ ℓ ≤ z.2 ∧ g ≤ leadingRidgeGap dim z.1 z.2 S) :
    LipschitzOnWith (Real.toNNReal (traceFactorLipschitzBound D M₀ ℓ g))
      (fun z : ℝ × ℝ ↦ ridgeTraceFactor n S dim z.1 z.2) K := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz t ht
  obtain ⟨hx, hy, hgap⟩ := hk z hz
  obtain ⟨hx', hy', hgap'⟩ := hk t ht
  have hD₀ : 0 ≤ D := (by positivity : 0 ≤ ((p:ℝ)+q)/n).trans hD
  rw [dist_eq_norm, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
    Real.coe_toNNReal _ (traceFactorLipschitzBound_nonneg hD₀ ((norm_nonneg S).trans hM) hℓ hg)]
  exact ridgeTraceFactor_sub_opNorm_le_penalty n S hS dim hD hM hg hℓ hx hy hx' hy' hgap hgap'

end Papers.arxiv_2612_50207
