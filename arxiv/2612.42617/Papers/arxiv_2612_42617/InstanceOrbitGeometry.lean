/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.RotationSeparation
public import Papers.arxiv_2612_42617.SphericalPacking
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Module

/-! # Rotation geometry for a fixed signal and a general testing direction -/

@[expose] public section

open Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

/-- Rotate the plane of two orthonormal vectors, starting from an arbitrary axis. -/
noncomputable def instancePlaneRotation (w v : Fin p → ℝ) (t : ℝ) : Covariance p :=
  1 + Real.sin t • (vecMulVec v w - vecMulVec w v) +
    (Real.cos t - 1) • (vecMulVec w w + vecMulVec v v)

private theorem instancePlaneRotation_apply (w v x : Fin p → ℝ) (t : ℝ) :
    instancePlaneRotation w v t *ᵥ x =
      x + ((Real.cos t - 1) * (w ⬝ᵥ x) - Real.sin t * (v ⬝ᵥ x)) • w +
        ((Real.cos t - 1) * (v ⬝ᵥ x) + Real.sin t * (w ⬝ᵥ x)) • v := by
  ext i
  simp [instancePlaneRotation, add_mulVec, sub_mulVec, smul_mulVec, vecMulVec_mulVec,
    smul_eq_mul]
  ring

theorem instancePlaneRotation_transpose (w v : Fin p → ℝ) (t : ℝ) :
    (instancePlaneRotation w v t)ᵀ = instancePlaneRotation w v (-t) := by
  simp only [instancePlaneRotation, transpose_add, transpose_one, transpose_smul, transpose_sub,
    transpose_vecMulVec, Real.sin_neg, Real.cos_neg]
  rw [← neg_sub, smul_neg, neg_smul]

theorem instancePlaneRotation_orthogonal (w v : Fin p → ℝ) (t : ℝ)
    (hw : w ⬝ᵥ w = 1) (hv : v ⬝ᵥ v = 1) (hwv : w ⬝ᵥ v = 0) :
    instancePlaneRotation w v t * (instancePlaneRotation w v t)ᵀ = 1 := by
  have hvw := (dotProduct_comm v w).trans hwv
  apply ext_iff_mulVec.mpr
  intro x
  rw [instancePlaneRotation_transpose, ← mulVec_mulVec, one_mulVec]
  simp only [instancePlaneRotation_apply, Real.sin_neg, Real.cos_neg, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hw, hv, hwv, hvw, mul_zero, mul_one, add_zero]
  have h := Real.sin_sq_add_cos_sq t
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (w i * (w ⬝ᵥ x) + v i * (v ⬝ᵥ x)) * h

/-- Exact coefficient separation. The fixed coefficient need not be a coordinate vector. -/
theorem instancePlaneRotation_separation (w v u : Fin p → ℝ) (β : Feature p) (t : ℝ)
    (hv : v ⬝ᵥ β.ofLp = 0) (hu : u ⬝ᵥ β.ofLp = 0) :
    ‖rotateFeature (instancePlaneRotation w v t) β -
        rotateFeature (instancePlaneRotation w u t) β‖ ^ 2 =
      (w ⬝ᵥ β.ofLp)^2 * Real.sin t ^ 2 * ‖(WithLp.toLp 2 (v-u) : Feature p)‖^2 := by
  have hdiff : rotateFeature (instancePlaneRotation w v t) β -
      rotateFeature (instancePlaneRotation w u t) β =
      (Real.sin t * (w ⬝ᵥ β.ofLp)) • (WithLp.toLp 2 (v-u) : Feature p) := by
    apply WithLp.ofLp_injective
    simp only [rotateFeature, WithLp.ofLp_sub, WithLp.ofLp_smul,
      instancePlaneRotation_apply, hv, hu, mul_zero, sub_zero, zero_add]
    module
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
  ring

/-- Intersecting a subspace with one orthogonality condition costs at most one dimension. -/
private theorem finrank_le_perp_add_one (T : Submodule ℝ (Feature p)) (w : Feature p) :
    Module.finrank ℝ T ≤ Module.finrank ℝ ↥(T ⊓ (ℝ ∙ w)ᗮ) + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq T (ℝ ∙ w)ᗮ
  have hperp := (ℝ ∙ w).finrank_add_finrank_orthogonal
  have hsup := (T ⊔ (ℝ ∙ w)ᗮ).finrank_le
  have hline : Module.finrank ℝ (ℝ ∙ w) ≤ 1 := by
    by_cases hw : w = 0
    · subst w
      rw [Submodule.span_zero_singleton, finrank_bot]
      decide
    · rw [finrank_span_singleton hw]
  omega

/-- Pack in the weak subspace after imposing both orthogonality conditions. For
dimension four this still supplies four alternatives, as required by Fano. -/
theorem exists_fixedSignal_tailPacking (T : Submodule ℝ (Feature p)) (w β : Feature p)
    (hT : 4 ≤ Module.finrank ℝ T) :
    ∃ (M : ℕ) (v : Fin M → Feature p), 4 ≤ M ∧
      (Real.log 2 / 8) * ((Module.finrank ℝ T : ℝ) - 2) ≤ Real.log (M : ℝ) ∧
      (∀ i, v i ∈ T ∧ ⟪w, v i⟫ = 0 ∧ ⟪β, v i⟫ = 0 ∧ ‖v i‖ = 1) ∧
      ∀ i j, j ≠ i → 1 / 2 ≤ ‖v j - v i‖ ^ 2 := by
  classical
  let S := T ⊓ (ℝ ∙ w)ᗮ
  let V := S ⊓ (ℝ ∙ β)ᗮ
  let m := Module.finrank ℝ V
  have hcodim : Module.finrank ℝ T ≤ m + 2 := by
    have h₁ := finrank_le_perp_add_one T w
    have h₂ := finrank_le_perp_add_one S β
    change Module.finrank ℝ T ≤ Module.finrank ℝ S + 1 at h₁
    change Module.finrank ℝ S ≤ m + 1 at h₂
    omega
  obtain ⟨M, a, hM, hlog, _, hunit, hsep⟩ := exists_supported_sphericalPacking
    (Finset.univ : Finset (Fin m)) (by simpa using (show 2 ≤ m by omega))
  let e := (stdOrthonormalBasis ℝ V).repr.symm
  let u (i : Fin M) : V := e (WithLp.toLp 2 (a i))
  refine ⟨M, fun i => (u i : Feature p), hM, ?_, ?_, ?_⟩
  · simp only [Finset.card_univ, Fintype.card_fin] at hlog
    have hm : (Module.finrank ℝ T : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast hcodim
    exact (mul_le_mul_of_nonneg_left (by linarith : (Module.finrank ℝ T : ℝ)-2 ≤ m)
      (by positivity)).trans hlog
  · intro i
    have hi : (u i : Feature p) ∈ V := (u i).property
    refine ⟨hi.1.1, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hi.1.2,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hi.2, ?_⟩
    change ‖e (WithLp.toLp 2 (a i))‖ = 1
    rw [e.norm_map]
    have hs : ‖(WithLp.toLp 2 (a i) : Feature m)‖^2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa only [dotProduct, pow_two] using hunit i
    nlinarith [norm_nonneg (WithLp.toLp 2 (a i) : Feature m)]
  · intro i j hji
    change 1/2 ≤ ‖u j - u i‖^2
    simpa only [u, ← map_sub, ← WithLp.toLp_sub, e.norm_map] using hsep i j hji

end Papers.arxiv_2612_42617
