/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalGaussianRows
public import Papers.arxiv_2612_50207.SphericalPathSeparation
import Mathlib.Tactic

/-! # Population and penalty bounds for the spherical path in Proposition B.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalPath
open Matrix WithLp SphericalDesign Set Filter
open scoped Topology Matrix.Norms.L2Operator MatrixOrder
variable {p q : ℕ}

private theorem unit_projection_sq {k : ℕ} (u : EuclideanSpace ℝ (Fin k))
    (hu : ‖u‖ = 1) (x : Fin k → ℝ) :
    (x ⬝ᵥ (u : Fin k → ℝ)) ^ 2 ≤ x ⬝ᵥ x := by
  have hU : (u : Fin k → ℝ) ⬝ᵥ (u : Fin k → ℝ) = 1 := by
    rw [dot_self_eq_normSq, toLp_ofLp, hu, one_pow]
  simpa only [star_trivial, one_mulVec, hU, mul_one, sq] using
    (show (1 : Matrix (Fin k) (Fin k) ℝ).PosDef from .one).star_dotProduct_mulVec_mul_le
      x (u : Fin k → ℝ)

private theorem rank_one_form {i j : Type*} [Fintype i] [Fintype j]
    (u x : i → ℝ) (v y : j → ℝ) :
    x ⬝ᵥ (((4/5 : ℝ) • vecMulVec u v) *ᵥ y) = (4/5) * (x ⬝ᵥ u) * (y ⬝ᵥ v) := by
  rw [smul_mulVec, dotProduct_smul, vecMulVec_mulVec, dotProduct_smul]
  change (4/5) * ((x ⬝ᵥ u) * (v ⬝ᵥ y)) = _
  rw [dotProduct_comm v y]
  ring

/-- Along the spherical design the joint covariance is positive semidefinite, with
Euclidean operator norm at most two, uniformly in the dimensions and signal directions. -/
theorem model_covariance_bounds (u : EuclideanSpace ℝ (Fin (p+1)))
    (v : EuclideanSpace ℝ (Fin (q+1))) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (covariance (4/5) u v).PosSemidef ∧ ‖covariance (4/5) u v‖ ≤ 2 := by
  let S := covariance (4/5) u v
  have hquad (z : Fin (p+1) ⊕ Fin (q+1) → ℝ) :
      0 ≤ z ⬝ᵥ (S *ᵥ z) ∧ z ⬝ᵥ (S *ᵥ z) ≤ 2 * (z ⬝ᵥ z) := by
    let x := z ∘ Sum.inl
    let y := z ∘ Sum.inr
    let a := x ⬝ᵥ (u : Fin (p+1) → ℝ)
    let b := y ⬝ᵥ (v : Fin (q+1) → ℝ)
    have ha : a^2 ≤ x ⬝ᵥ x := unit_projection_sq u hu x
    have hb : b^2 ≤ y ⬝ᵥ y := unit_projection_sq v hv y
    have hform : z ⬝ᵥ (S *ᵥ z) = x ⬝ᵥ x + y ⬝ᵥ y + 2*(4/5)*(a*b) := by
      unfold S covariance
      rw [fromBlocks_mulVec, dotProduct_block]
      change x ⬝ᵥ (1 *ᵥ x + ((4/5:ℝ) • vecMulVec u v) *ᵥ y) +
        y ⬝ᵥ (((4/5:ℝ) • vecMulVec v u) *ᵥ x + 1 *ᵥ y) = _
      rw [dotProduct_add, dotProduct_add, one_mulVec, one_mulVec, rank_one_form, rank_one_form]
      dsimp only [a,b]
      ring
    rw [hform, show z ⬝ᵥ z = x ⬝ᵥ x + y ⬝ᵥ y from dotProduct_block z z]
    constructor <;> nlinarith only [ha, hb, sq_nonneg (a+b), sq_nonneg (a-b), sq_nonneg a,
      sq_nonneg b]
  have hS : S.PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · apply PosDef.one.isHermitian.fromBlocks _ PosDef.one.isHermitian
      ext i j
      simp [conjTranspose_apply, vecMulVec_apply, mul_comm]
    · intro z
      rw [star_trivial]
      exact (hquad z).1
  refine ⟨hS, ?_⟩
  let h := hS.isHermitian
  have he (i) := (hquad (h.eigenvectorBasis i)).2
  simp only [h.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, dot_self_eq_normSq,
    toLp_ofLp, OrthonormalBasis.norm_eq_one, one_pow, mul_one] at he
  calc
    ‖S‖ = ‖diagonal h.eigenvalues‖ := by
      conv_lhs => rw [h.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
        ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    _ ≤ _ := by
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hS.eigenvalues_nonneg i)] using he i

/-- Both population marginals are identity matrices. -/
theorem model_marginals (u : EuclideanSpace ℝ (Fin (p+1)))
    (v : EuclideanSpace ℝ (Fin (q+1))) :
    (covariance (4/5) u v).toBlocks₁₁ = 1 ∧ (covariance (4/5) u v).toBlocks₂₂ = 1 := ⟨rfl,rfl⟩

/-- The compact path is contained in the positive penalty square with endpoints 1/50 and 2. -/
theorem path_penalty_bounds : path.Nonempty ∧ IsCompact path ∧ ∀ z ∈ path,
    z.1 ∈ Icc (1/50 : ℝ) 2 ∧ z.2 ∈ Icc (1/50 : ℝ) 2 := by
  refine ⟨⟨_, 3, ⟨by norm_num, le_rfl⟩, rfl⟩,
    isCompact_Icc.image (show Continuous penalty by unfold penalty; fun_prop), ?_⟩
  rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
  unfold penalty
  exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, ⟨by dsimp; linarith, by dsimp; linarith⟩⟩

/-- With the two stated aspect ratios the total dimension is eventually at most the sample size. -/
theorem total_dimension_bound {p q : ℕ → ℕ}
    (hp : Tendsto (fun n ↦ ((p n+1 : ℕ) : ℝ)/n) atTop (𝓝 (1/5 : ℝ)))
    (hq : Tendsto (fun n ↦ ((q n+1 : ℕ) : ℝ)/n) atTop (𝓝 (3/5 : ℝ))) :
    ∀ᶠ n in atTop, (Fintype.card (Fin (p n+1) ⊕ Fin (q n+1)) : ℝ) ≤ 1*n := by
  filter_upwards [(hp.add hq).eventually_lt_const (show (1/5 : ℝ)+3/5 < 1 by norm_num),
    eventually_gt_atTop (0 : ℕ)] with n h hn
  change ((p n+1 : ℕ) : ℝ)/n + ((q n+1 : ℕ) : ℝ)/n < 1 at h
  rw [← add_div, div_lt_one (by exact_mod_cast hn : 0 < (n : ℝ))] at h
  simpa only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one, one_mul] using h.le

end Papers.arxiv_2612_50207.SphericalPath
