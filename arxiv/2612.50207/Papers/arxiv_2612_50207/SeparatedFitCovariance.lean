/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianUniformScoreVariances
public import Papers.arxiv_2612_50207.FittedCovariancePenalty
public import Papers.arxiv_2612_50207.SimpleLeadingDirection
import Mathlib.Tactic

/-! # Fresh-score covariance for arbitrary leading directions at separated penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ

/-- With a positive leading gap, the outer product of every metric-normalized leading
direction equals that of the selected direction. -/
theorem IsNormalizedLeadingRidgeDirection.outer_eq_selected {S : M} (hS : S.PosSemidef)
    {dim : 2 ≤ Fintype.card I} {z : ℝ × ℝ} {w : I → ℝ}
    (hw : IsNormalizedLeadingRidgeDirection S dim z w) (hx : 0 < z.1) (hy : 0 < z.2)
    (hgap : 0 < leadingRidgeGap dim z.1 z.2 S) :
    unitVectorProjector w = ridgeCoefficientOuter S dim z.1 z.2 := by
  let f := (0 : Fin 2).castLE dim
  obtain ⟨F,hr,hv⟩ := selectedRidgeBasis_spec S hS hx hy
  have hsep : F.root ((1 : Fin 2).castLE dim) < F.root f := by
    rw [hr,hr]
    exact sub_pos.mp hgap
  have hne : w ≠ 0 := by
    intro h
    have hnorm := hw.1
    simp [h] at hnorm
  obtain ⟨a,_,he⟩ := F.exists_nonzero_smul_leading_of_eigen dim hsep w hne (by
    rw [hr]; exact hw.2)
  have ha : a*a = 1 := by
    have hn := hw.1
    rw [he,mulVec_smul,dotProduct_smul,smul_dotProduct,F.orth,ite_eq_left rfl] at hn
    simpa only [smul_eq_mul,mul_one] using hn
  change unitVectorProjector w = unitVectorProjector (selectedRidgeDirection z.1 z.2 f S)
  rw [← hv f,he]
  ext i j
  change (a * F.basis f i) * (a * F.basis f j) = F.basis f i * F.basis f j
  linear_combination F.basis f i * F.basis f j * ha

/-- On a separated set of penalties the same covariance modulus holds for every
normalized leading fit at each of the two penalties. -/
theorem fittedScoreEntry_sub_le_penalty_of_gap {S H : M} (hS : S.PosSemidef)
    (hH : H.IsHermitian) {dim : 2 ≤ Fintype.card I} {B ℓ d : ℝ}
    (hB : ‖S‖ ≤ B) (hℓ : 0 < ℓ) (hd : 0 < d) {z y : ℝ × ℝ}
    (hz : ℓ ≤ z.1 ∧ ℓ ≤ z.2) (hy : ℓ ≤ y.1 ∧ ℓ ≤ y.2)
    (hgz : d ≤ leadingRidgeGap dim z.1 z.2 S) (hgy : d ≤ leadingRidgeGap dim y.1 y.2 S)
    {w v : I → ℝ} (hw : IsNormalizedLeadingRidgeDirection S dim z w)
    (hv : IsNormalizedLeadingRidgeDirection S dim y v) (i j : Fin 2) :
    let V := fun a : I → ℝ ↦
      scoreCovariance H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (a ∘ Sum.inl) (a ∘ Sum.inr)
    |V w i j - V v i j| ≤ (4*‖H‖*coefficientOuterLipschitzBound B ℓ d)*dist z y := by
  intro V
  let A := V w - V v
  let e := EuclideanSpace.single j (1 : ℝ)
  let b := toLp 2 (A *ᵥ ofLp e)
  have hb : |b i| ≤ ‖b‖ := PiLp.norm_apply_le b i
  have he : |A i j| ≤ ‖A‖ := by
    simpa [e,b,EuclideanSpace.single,PiLp.ofLp_single,PiLp.norm_single] using
      hb.trans (A.l2_opNorm_mulVec e)
  have hcov := scoreCovariance_sub_opNorm_le_outer H hH w v
  rw [hw.outer_eq_selected hS (hℓ.trans_le hz.1) (hℓ.trans_le hz.2) (hd.trans_le hgz),
    hv.outer_eq_selected hS (hℓ.trans_le hy.1) (hℓ.trans_le hy.2) (hd.trans_le hgy)] at hcov
  have houter := ridgeCoefficientOuter_sub_opNorm_le_penalty S hS dim hB hd hℓ
    hz.1 hz.2 hy.1 hy.2 hgz
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,mul_assoc]
  exact he.trans (hcov.trans (mul_le_mul_of_nonneg_left houter (by positivity)))

end Papers.arxiv_2612_50207
