/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.TracePenaltyBounds
import Mathlib.Tactic

/-! # Smoothing the reduced inverse under a leading gap (Appendix B.1) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp Real
open scoped Matrix.Norms.L2Operator

/-- The real spectral weight used by the smoothed trace estimator. -/
noncomputable def smoothedInverseWeight (η u : ℝ) : ℝ := u / (u^2 + η^2)

@[simp] theorem smoothedInverseWeight_zero (η : ℝ) : smoothedInverseWeight η 0 = 0 := by
  simp [smoothedInverseWeight]

/-- This bound also applies at ties and in arbitrarily small gaps. -/
theorem abs_smoothedInverseWeight_le {η : ℝ} (hη : 0 < η) (u : ℝ) :
    |smoothedInverseWeight η u| ≤ 1/(2*η) := by
  have hd := add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hη)
  rw [smoothedInverseWeight, abs_div, abs_of_pos hd, div_le_div_iff₀ hd (by positivity)]
  nlinarith only [sq_nonneg (|u| - η), sq_abs u]

theorem abs_smoothedInverseWeight_sub_inv (η : ℝ) {u : ℝ} (hu : u ≠ 0) :
    |smoothedInverseWeight η u - u⁻¹| = η^2 / (|u| * (u^2 + η^2)) := by
  have hd := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg η)
  have he : smoothedInverseWeight η u - u⁻¹ = -(η^2 / (u * (u^2 + η^2))) := by
    unfold smoothedInverseWeight
    field_simp [hu, hd.ne']
    ring
  rw [he, abs_neg, abs_div, abs_mul, abs_of_nonneg (sq_nonneg η), abs_of_pos hd]

/-- Away from the leading root the error is quadratic in the bandwidth. -/
theorem abs_smoothedInverseWeight_sub_inv_le (η : ℝ) {g u : ℝ} (hg : 0 < g)
    (hgap : g ≤ |u|) : |smoothedInverseWeight η u - u⁻¹| ≤ η^2/g^3 := by
  rw [abs_smoothedInverseWeight_sub_inv η (abs_pos.mp (hg.trans_le hgap))]
  apply div_le_div_of_nonneg_left (sq_nonneg η) (by positivity)
  have hsq := pow_le_pow_left₀ hg.le hgap 2
  rw [sq_abs] at hsq
  calc
    g^3 = g*g^2 := by ring
    _ ≤ |u| * (u^2 + η^2) := mul_le_mul hgap (by linarith only [hsq, sq_nonneg η])
      (sq_nonneg g) (abs_nonneg u)

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ
local notation "N" => Fintype.card I
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
local notation:max "Tail" dim:arg => {j : Fin N // j ≠ Fin.castLE dim (0 : Fin 2)}

/-- The smoothed reduced inverse in the original coefficient coordinates. -/
noncomputable def smoothedReducedRidgeInverse (dim : 2 ≤ N) (x y η : ℝ) (S : M) : M :=
  let k := (0 : Fin 2).castLE dim
  let t := fun j ↦ selectedRidgeRoot x y j S
  let V := nonleadingColumns (d := I) (fun j ↦ selectedRidgeDirection x y j S) k
  V * diagonal (fun j : Tail dim ↦ smoothedInverseWeight η (t j.val - t k)) * Vᵀ

/-- The full spectral sum, including the leading mode and all tied roots with weight zero. -/
theorem smoothedReducedRidgeInverse_entry (dim : 2 ≤ N) (x y η : ℝ) (S : M) (a b : I) :
    let k := (0 : Fin 2).castLE dim
    let t := fun j ↦ selectedRidgeRoot x y j S
    let w := fun j ↦ selectedRidgeDirection x y j S
    smoothedReducedRidgeInverse dim x y η S a b =
      ∑ j, smoothedInverseWeight η (t j - t k) * w j a * w j b := by
  intro k t w
  let f := fun j ↦ smoothedInverseWeight η (t j - t k) * w j a * w j b
  have ht : ∑ j, f j = ∑ j : Tail dim, f j.val := by
    rw [← Finset.sum_subtype (Finset.univ.erase k)
      (fun j ↦ by simp : ∀ j : Fin N, j ∈ Finset.univ.erase k ↔ j ≠ k) f,
      ← Finset.sum_erase_add _ f (Finset.mem_univ k)]
    simp [f]
  change _ = ∑ j, f j
  rw [ht, smoothedReducedRidgeInverse, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_diagonal, transpose_apply, nonleadingColumns, f, t, k, w]
  ring

/-- The columns of the generalized eigenbasis are obtained by unwhitening an isometry. -/
private theorem nonleadingColumns_norm_le (S : M) (hS : S.PosSemidef) (k : Fin N)
    {ℓ x y : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) :
    ‖nonleadingColumns (d := I) (fun j ↦ selectedRidgeDirection x y j S) k‖ ≤ 1/√ℓ := by
  obtain ⟨G, _, _, hw⟩ := selectedWhitenedRidgeBasis_spec S hS (hℓ.trans_le hx) (hℓ.trans_le hy)
  let Q := nonleadingColumns (d := I) G.basis k
  let W := ridgeWhitening S.toBlocks₁₁ S.toBlocks₂₂ x y
  have he : nonleadingColumns (d := I) (fun j ↦ selectedRidgeDirection x y j S) k = W * Q := by
    ext i j
    exact (congrFun (hw j.val) i).symm
  have hQ : ‖Q‖ ≤ 1 := by
    rw [l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    change ‖toLp 2 (Q *ᵥ ofLp v)‖ ≤ ‖v‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (show ‖toLp 2 (Q *ᵥ ofLp v)‖^2 = ‖v‖^2 by
      simpa only [Q, one_mulVec, dot_self_eq_normSq, toLp_ofLp] using G.nonleading_energy k (ofLp v)).le
  rw [he]
  exact ((l2_opNorm_mul W Q).trans (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))).trans
    (by rw [mul_one]; exact ridgeWhitening_opNorm_le _ _ (hS.submatrix Sum.inl) (hS.submatrix Sum.inr) hℓ hx hy)

/-- The gap controls every nonleading weight. Whitening costs at most 1/ℓ in the sandwich. -/
theorem smoothedReducedRidgeInverse_sub_opNorm_le (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    (η : ℝ) {g ℓ x y : ℝ} (hg : 0 < g) (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y)
    (hgap : g ≤ leadingRidgeGap dim x y S) :
    ‖smoothedReducedRidgeInverse dim x y η S - reducedRidgeInverse dim x y S‖ ≤ η^2/(ℓ*g^3) := by
  let k := (0 : Fin 2).castLE dim
  let t := fun j ↦ selectedRidgeRoot x y j S
  let δ := fun j : Tail dim ↦ t j.val - t k
  let V := nonleadingColumns (d := I) (fun j ↦ selectedRidgeDirection x y j S) k
  obtain ⟨F,hr,_⟩ := selectedRidgeBasis_spec S hS (hℓ.trans_le hx) (hℓ.trans_le hy)
  have hs (j : Tail dim) : g ≤ |δ j| := by
    let l := (1 : Fin 2).castLE dim
    have hj : l ≤ j.val := by
      change 1 ≤ j.val.val
      by_contra! h
      exact j.property (Fin.ext (by change j.val.val = 0; omega))
    have hd := F.decreasing hj
    rw [hr, hr] at hd
    have h : g ≤ t k - t j.val := hgap.trans (sub_le_sub_left hd _)
    simpa only [δ, abs_sub_comm (t j.val), abs_of_pos (hg.trans_le h)] using h
  have hi : (diagonal δ)⁻¹ = diagonal (fun j ↦ (δ j)⁻¹) := by
    apply inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    simp only [fun j ↦ mul_inv_cancel₀ (abs_pos.mp (hg.trans_le (hs j))), diagonal_one]
  let D := diagonal (fun j ↦ smoothedInverseWeight η (δ j)) - diagonal (fun j ↦ (δ j)⁻¹)
  have he : smoothedReducedRidgeInverse dim x y η S - reducedRidgeInverse dim x y S = V*D*Vᵀ := by
    simp only [smoothedReducedRidgeInverse, reducedRidgeInverse, V, D, Matrix.sub_mul,
      Matrix.mul_sub, δ, t, k] at hi ⊢
    rw [hi]
  have hD : ‖D‖ ≤ η^2/g^3 := by
    dsimp only [D]
    rw [diagonal_sub, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun j ↦ abs_smoothedInverseWeight_sub_inv_le η hg (hs j)
  have hv := nonleadingColumns_norm_le S hS k hℓ hx hy
  have ht : ‖Vᵀ‖ ≤ 1/√ℓ := by
    simpa only [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] using hv
  rw [he]
  have hvd := (l2_opNorm_mul V D).trans (mul_le_mul hv hD (norm_nonneg _) (by positivity))
  apply ((l2_opNorm_mul (V*D) Vᵀ).trans (mul_le_mul hvd ht (norm_nonneg _) (by positivity))).trans_eq
  calc
    _ = η^2/((√ℓ)^2*g^3) := by ring
    _ = _ := by rw [sq_sqrt hℓ.le]

/-- Gη with the observation divisor used in the four block traces. -/
noncomputable def smoothedRidgeTraceMatrix (ν : ℕ) (S : M) (dim : 2 ≤ N)
    (x y η : ℝ) : Two := normalizedTraceMatrix ν (smoothedReducedRidgeInverse dim x y η S) S

private theorem traceMatrix_error_le (ν : ℕ) (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    (η : ℝ) {g ℓ D M₀ x y : ℝ} (hg : 0 < g) (hℓ : 0 < ℓ) (hD : ((p:ℝ)+q)/ν ≤ D)
    (hM : ‖S‖ ≤ M₀) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hgap : g ≤ leadingRidgeGap dim x y S) :
    ‖smoothedRidgeTraceMatrix ν S dim x y η - ridgeTraceMatrix ν S dim x y‖ ≤
      (2*D*M₀)*(η^2/(ℓ*g^3)) := by
  have hD₀ : 0 ≤ D := (by positivity : 0 ≤ ((p:ℝ)+q)/ν).trans hD
  have hM₀ := (norm_nonneg S).trans hM
  apply (normalizedTraceMatrix_sub_opNorm_le ν _ _ S).trans
  exact mul_le_mul (mul_le_mul (by linarith only [hD]) hM (norm_nonneg _) (by positivity))
    (smoothedReducedRidgeInverse_sub_opNorm_le S hS dim η hg hℓ hx hy hgap)
    (norm_nonneg _) (by positivity)

/-- One bound for the trace error at every penalty pair in a separated search set. -/
theorem smoothedRidgeTraceMatrix_uniform_le (ν : ℕ) (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    (η : ℝ) {g ℓ D M₀ : ℝ} (hg : 0 < g) (hℓ : 0 < ℓ) (hD : ((p:ℝ)+q)/ν ≤ D)
    (hM : ‖S‖ ≤ M₀) (K : Set (ℝ × ℝ))
    (hk : ∀ z ∈ K, ℓ ≤ z.1 ∧ ℓ ≤ z.2 ∧ g ≤ leadingRidgeGap dim z.1 z.2 S) :
    ∀ z ∈ K, ‖smoothedRidgeTraceMatrix ν S dim z.1 z.2 η - ridgeTraceMatrix ν S dim z.1 z.2‖ ≤
      (2*D*M₀)*(η^2/(ℓ*g^3)) := by
  intro z hz
  obtain ⟨hx, hy, hgap⟩ := hk z hz
  exact traceMatrix_error_le ν S hS dim η hg hℓ hD hM hx hy hgap

/-- The matrix inverted in the smoothed score correction. -/
noncomputable def smoothedRidgeTraceFactor (ν : ℕ) (S : M) (dim : 2 ≤ N)
    (x y η : ℝ) : Two :=
  1 + smoothedRidgeTraceMatrix ν S dim x y η *
    deletionScoreMatrix (selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S)

/-- A small trace error preserves invertibility and controls the actual correction Aη. -/
theorem smoothedRidgeTraceFactor_inverse_stable (ν : ℕ) (S : M) (hS : S.PosSemidef)
    (dim : 2 ≤ N) {x y B δ : ℝ} (η : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hunit : IsUnit (ridgeTraceFactor ν S dim x y)) (hB : ‖(ridgeTraceFactor ν S dim x y)⁻¹‖ ≤ B)
    (hδ : ‖smoothedRidgeTraceMatrix ν S dim x y η - ridgeTraceMatrix ν S dim x y‖ ≤ δ)
    (hsmall : B*(2*δ) ≤ 1/2) :
    let T := smoothedRidgeTraceFactor ν S dim x y η
    IsUnit T ∧ ‖T⁻¹‖ ≤ 2*B ∧ ‖T⁻¹ - (ridgeTraceFactor ν S dim x y)⁻¹‖ ≤ 4*B^2*δ := by
  let k := (0 : Fin 2).castLE dim
  let s := selectedRidgeRoot x y k S
  obtain ⟨F, hr, _⟩ := selectedRidgeBasis_spec S hS hx hy
  have hs := abs_le.mpr (ridgeRoot_mem_Icc S hS hx hy
    ((isRidgeRoot_iff_exists_ordered_root S F).2 ⟨k,rfl⟩))
  have hE : ‖deletionScoreMatrix s‖ ≤ 2 := by
    rw [deletionScoreMatrix_opNorm, show s = F.root k from (hr k).symm]
    linarith
  let G := smoothedRidgeTraceMatrix ν S dim x y η
  let G₀ := ridgeTraceMatrix ν S dim x y
  have he : ‖ridgeTraceFactor ν S dim x y - smoothedRidgeTraceFactor ν S dim x y η‖ ≤ 2*δ := by
    rw [norm_sub_rev]
    change ‖(1+G*deletionScoreMatrix s)-(1+G₀*deletionScoreMatrix s)‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← Matrix.sub_mul]
    exact ((l2_opNorm_mul _ _).trans (mul_le_mul hδ hE (norm_nonneg _)
      ((norm_nonneg _).trans hδ))).trans_eq (mul_comm ..)
  obtain ⟨hT, hn, he'⟩ := correction_inverse_perturbation _ _ hunit hB he hsmall
  refine ⟨hT, hn, ?_⟩
  rw [norm_sub_rev]
  exact he'.trans_eq (by ring)

open MeasureTheory ProbabilityTheory in
/-- Outside an event of probability at most exp(-n), the trace bound holds simultaneously
for both centering conventions, all bandwidths, and all penalty pairs with the stated gap.
The data have arbitrary common mean μ and centered Gaussian residuals R. Both fitted Grams
use divisor n. Sample centering changes the divisor in the trace to n−1. -/
theorem gaussian_smoothedRidgeTraceMatrix_tail {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hn : 2 ≤ n) (dim : 2 ≤ N)
    (μ : I → ℝ) (R : Fin n → Ω → EuclideanSpace ℝ I) (Cov : M) (hCov : Cov.PosSemidef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 Cov) P)
    {D M₀ ℓ g : ℝ} (hD : 0 ≤ D) (hd : (N : ℝ) ≤ D*n) (hM : ‖Cov‖ ≤ M₀)
    (hℓ : 0 < ℓ) (hg : 0 < g) :
    let C := 4*D*(gaussianDesignBound D M₀)^2/(ℓ*g^3)
    let good := fun (ν : ℕ) (S : M) ↦ ∀ x y η : ℝ, ℓ ≤ x → ℓ ≤ y →
      g ≤ leadingRidgeGap dim x y S →
      ‖smoothedRidgeTraceMatrix ν S dim x y η - ridgeTraceMatrix ν S dim x y‖ ≤ C*η^2
    P.real {ω | ¬ (good n (empiricalGram (rowData R ω)) ∧ good (n-1)
      (empiricalGram (sampleCenter n * (Matrix.of fun i j ↦ rowData R ω i j + μ j))))} ≤
      exp (-(n:ℝ)) := by
  intro C good
  have hn' : 0 < n := by omega
  have hr : ((p:ℝ)+q) ≤ D*n := by simpa using hd
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hrc : 0 < ((n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have hrn : ((p:ℝ)+q)/n ≤ 2*D := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hr, mul_nonneg hD (Nat.cast_nonneg n)]
  have hrm : ((p:ℝ)+q)/((n-1:ℕ):ℝ) ≤ 2*D := by
    apply (div_le_iff₀ hrc).2
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    nlinarith only [hr, mul_nonneg hD (sub_nonneg.mpr hnR)]
  have hb (ν : ℕ) (S : M) (hp : S.PosSemidef) (hratio : ((p:ℝ)+q)/ν ≤ 2*D)
      (hbound : ‖S‖ ≤ (gaussianDesignBound D M₀)^2) : good ν S := by
    intro x y η hx hy hgap
    exact (traceMatrix_error_le ν S hp dim η hg hℓ hratio hbound hx hy hgap).trans_eq
      (by dsimp [C]; ring)
  apply le_trans (measureReal_mono ?_) (gaussian_sampleCovariance_tail hCov hn' R hi hlaw hD hd hM)
  intro ω hbad
  by_contra h
  change ¬ (_ ∧ _) at hbad
  rw [sampleCenter_add_mean hn'] at hbad
  apply hbad
  have bounds : ‖empiricalGram (rowData R ω)‖ ≤ (gaussianDesignBound D M₀)^2 ∧
      ‖empiricalGram (sampleCenter n * rowData R ω)‖ ≤ (gaussianDesignBound D M₀)^2 := by
    simpa only [Set.mem_ofPred_eq, not_or, not_lt] using h
  exact ⟨hb n _ (empiricalGram_posSemidef _) hrn bounds.1,
    hb (n-1) _ (empiricalGram_posSemidef _) hrm bounds.2⟩

end Papers.arxiv_2612_50207
