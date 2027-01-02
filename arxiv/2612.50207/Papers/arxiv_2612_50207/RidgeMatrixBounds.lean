/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeNormalization
public import Papers.arxiv_2612_50207.GaussianSampleCovariance
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith

/-! # Uniform bounds for the ridge normalization matrix

This is the matrix B in eq:pencil. Its lower bound and the bound on its inverse
hold on every sample. The upper bound uses the sample covariance event in Appendix B.1.
-/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Matrix WithLp Set MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

variable {p q : ℕ}

/-- The block diagonal normalization matrix of the ridge CCA pencil. -/
noncomputable def ridgeMatrix
    (Sxx : Matrix (Fin p) (Fin p) ℝ) (Syy : Matrix (Fin q) (Fin q) ℝ) (x y : ℝ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  fromBlocks (Sxx + x • 1) 0 0 (Syy + y • 1)

private theorem scalar_blocks (r : ℝ) :
    fromBlocks (r • (1 : Matrix (Fin p) (Fin p) ℝ)) 0 0 (r • (1 : Matrix (Fin q) (Fin q) ℝ)) =
      r • 1 := by
  simpa only [fromBlocks_one, smul_zero] using
    (fromBlocks_smul r (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 (1 : Matrix (Fin q) (Fin q) ℝ)).symm

private theorem blocks_mono {A B : Matrix (Fin p) (Fin p) ℝ} {D E : Matrix (Fin q) (Fin q) ℝ}
    (h₁ : A ≤ B) (h₂ : D ≤ E) : fromBlocks A 0 0 D ≤ fromBlocks B 0 0 E := by
  apply Matrix.le_iff.mpr
  have hd : fromBlocks B 0 0 E - fromBlocks A 0 0 D = fromBlocks (B-A) 0 0 (E-D) := by
    ext (i|i) (j|j) <;> simp
  rw [hd]
  have hB := Matrix.le_iff.mp h₁
  have hE := Matrix.le_iff.mp h₂
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (hB.isHermitian.fromBlocks (by simp) hE.isHermitian) fun v ↦ ?_
  rw [star_trivial, fromBlocks_mulVec, dotProduct_block]
  simpa using add_nonneg (hB.dotProduct_mulVec_nonneg (v ∘ Sum.inl))
    (hE.dotProduct_mulVec_nonneg (v ∘ Sum.inr))

private theorem scalar_id_mono {ι : Type*} [DecidableEq ι] {r s : ℝ} (h : r ≤ s) :
    r • (1 : Matrix ι ι ℝ) ≤ s • 1 := by
  rw [Matrix.le_iff, ← sub_smul]
  exact PosSemidef.one.smul (sub_nonneg.mpr h)

private theorem covariance_le_scalar_id (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A.PosSemidef) {C : ℝ} (hC : ‖A‖ ≤ C) : A ≤ C • 1 := by
  have hI : (C • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef :=
    PosSemidef.one.smul ((norm_nonneg A).trans hC)
  apply Matrix.le_iff.mpr
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hI.isHermitian.sub hA.isHermitian) fun v ↦ ?_
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dot_self_eq_normSq, sub_nonneg]
  exact (quadratic_le_opNorm A v).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))

/-- The ridge penalties alone provide the lower bound, even for singular sample covariances. -/
theorem ridgeMatrix_lower_bound (Sxx : Matrix (Fin p) (Fin p) ℝ) (Syy : Matrix (Fin q) (Fin q) ℝ)
    (hx : Sxx.PosSemidef) (hy : Syy.PosSemidef) {ℓ x y : ℝ} (h₁ : ℓ ≤ x) (h₂ : ℓ ≤ y) :
    ℓ • 1 ≤ ridgeMatrix Sxx Syy x y := by
  rw [← scalar_blocks (p := p) (q := q), ridgeMatrix]
  exact blocks_mono ((scalar_id_mono h₁).trans (le_add_of_nonneg_left hx.nonneg))
    ((scalar_id_mono h₂).trans (le_add_of_nonneg_left hy.nonneg))

/-- A positive lower bound in the Löwner order proves invertibility and controls the
Euclidean operator norm of the ordinary matrix inverse. -/
theorem posDef_and_inverse_norm_of_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hlower : ℓ • 1 ≤ A) :
    A.PosDef ∧ ‖A⁻¹‖ ≤ 1 / ℓ := by
  have hdiff := Matrix.le_iff.mp hlower
  have hpos : A.PosDef := by
    simpa only [sub_add_cancel] using PosDef.posSemidef_add hdiff (PosDef.one.smul hℓ)
  refine ⟨hpos, ?_⟩
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let y := toEuclideanCLM (𝕜 := ℝ) A⁻¹ x
  have hy : toEuclideanCLM (𝕜 := ℝ) A y = x := by
    change (toEuclideanCLM (𝕜 := ℝ) A * toEuclideanCLM (𝕜 := ℝ) A⁻¹) x = x
    rw [← map_mul, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hpos.isUnit), map_one]
    rfl
  have hform := hdiff.dotProduct_mulVec_nonneg (ofLp y)
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dot_self_eq_normSq, sub_nonneg] at hform
  have hquad : ℓ * ‖y‖ ^ 2 ≤ ⟪y, x⟫ := by
    rw [← hy, inner_toEuclideanCLM]
    exact hform
  have hprod := hquad.trans (real_inner_le_norm y x)
  change ‖y‖ ≤ (1 / ℓ) * ‖x‖
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hℓ]
  by_cases hzero : ‖y‖ = 0
  · simp [hzero]
  have h : ‖y‖ * (‖y‖ * ℓ) ≤ ‖y‖ * ‖x‖ := by linarith only [hprod]
  exact le_of_mul_le_mul_left h (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hzero))

/-- The two order bounds, positive definiteness, and the inverse norm bound
hold for every penalty pair in the closed square with endpoints ℓ and L. -/
def HasUniformRidgeBounds (Sxx : Matrix (Fin p) (Fin p) ℝ)
    (Syy : Matrix (Fin q) (Fin q) ℝ) (ℓ L C : ℝ) : Prop :=
  ∀ x ∈ Icc ℓ L, ∀ y ∈ Icc ℓ L, let B := ridgeMatrix Sxx Syy x y
    ℓ • 1 ≤ B ∧ B ≤ (C+L) • 1 ∧ B.PosDef ∧ ‖B⁻¹‖ ≤ 1 / ℓ

/-- Uniform deterministic bounds on the event that both marginal norms are at most C. -/
theorem ridgeMatrix_uniform_bounds (Sxx : Matrix (Fin p) (Fin p) ℝ)
    (Syy : Matrix (Fin q) (Fin q) ℝ) (hx : Sxx.PosSemidef) (hy : Syy.PosSemidef)
    {ℓ L C : ℝ} (hℓ : 0 < ℓ) (hCx : ‖Sxx‖ ≤ C) (hCy : ‖Syy‖ ≤ C) :
    HasUniformRidgeBounds Sxx Syy ℓ L C := by
  intro x h₁ y h₂
  have hlo := ridgeMatrix_lower_bound Sxx Syy hx hy h₁.1 h₂.1
  refine ⟨hlo, ?_, posDef_and_inverse_norm_of_lower_bound _ hℓ hlo⟩
  rw [ridgeMatrix, ← scalar_blocks (p := p) (q := q)]
  simp only [add_smul]
  exact blocks_mono (add_le_add (covariance_le_scalar_id Sxx hx hCx) (scalar_id_mono h₁.2))
    (add_le_add (covariance_le_scalar_id Syy hy hCy) (scalar_id_mono h₂.2))

/-- Both marginal ridge matrices come from the same rectangular data matrix. -/
theorem empirical_ridgeMatrix_uniform_bounds {ι : Type*} {n : ℕ}
    (Z : Matrix (Fin n) ι ℝ) (f : Fin p ↪ ι) (g : Fin q ↪ ι) {ℓ L C : ℝ} (hℓ : 0 < ℓ)
    (hC : maxMarginalNorm f g (empiricalGram Z) ≤ C) :
    HasUniformRidgeBounds ((empiricalGram Z).submatrix f f) ((empiricalGram Z).submatrix g g)
      ℓ L C := by
  obtain ⟨hCx, hCy⟩ := max_le_iff.mp hC
  exact ridgeMatrix_uniform_bounds _ _
    (empiricalGram_posSemidef (Z.submatrix id f)) (empiricalGram_posSemidef (Z.submatrix id g))
    hℓ hCx hCy

/-- With probability tending to one the bounds hold for every penalty pair, for both
subtraction of the known mean and sample centering, on the same Gaussian sample. -/
theorem gaussian_ridgeMatrix_uniform_bounds_tendsto_one
    {J W : ℕ → Type*} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    [∀ n, MeasurableSpace (W n)] (μ : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (μ n)]
    {p q : ℕ → ℕ} (f : ∀ n, Fin (p n) ↪ J n) (g : ∀ n, Fin (q n) ↪ J n)
    (m : ∀ n, EuclideanSpace ℝ (J n)) (S : ∀ n, Matrix (J n) (J n) ℝ)
    (X : ∀ n, Fin n → W n → EuclideanSpace ℝ (J n))
    (hS : ∀ n, (S n).PosSemidef) (hi : ∀ n, iIndepFun (X n) (μ n))
    (hlaw : ∀ n i, HasLaw (X n i) (multivariateGaussian (m n) (S n)) (μ n))
    {D M ℓ L : ℝ} (hD : 0 ≤ D) (hd : ∀ n, 0 < n → (Fintype.card (J n) : ℝ) ≤ D * n)
    (hM : ∀ n, ‖S n‖ ≤ M) (hℓ : 0 < ℓ) :
    let bounds := fun n (A : Matrix (J n) (J n) ℝ) ↦
      HasUniformRidgeBounds (A.submatrix (f n) (f n)) (A.submatrix (g n) (g n))
        ℓ L ((gaussianDesignBound D M)^2)
    Tendsto (fun n ↦ (μ n).real {ω |
      bounds n (empiricalGram (rowData (fun i η ↦ X n i η - m n) ω)) ∧
      bounds n (empiricalGram (sampleCenter n * rowData (X n) ω))}) atTop (𝓝 1) := by
  have hlim := gaussian_marginal_sampleCovariances_tendsto_one μ f g m S X hS hi hlaw hD hd hM
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
  · intro n
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    exact ⟨empirical_ridgeMatrix_uniform_bounds _ (f n) (g n) hℓ hω.1,
      empirical_ridgeMatrix_uniform_bounds _ (f n) (g n) hℓ hω.2⟩
  · exact fun _ ↦ measureReal_le_one

end Papers.arxiv_2612_50207
