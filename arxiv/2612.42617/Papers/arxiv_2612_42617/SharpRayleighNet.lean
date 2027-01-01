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

public import Papers.arxiv_2612_42617.GaussianNet

/-!
# A quadratic approximation bound for Rayleigh quotients

Normalizing the nonzero points of a quarter-net of the ball gives directions whose
squared sine of the angle to any unit vector is at most 1/16. At an eigenvector
the first-order variation of the Rayleigh quotient vanishes.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2612_42617

variable {m : ℕ}

private theorem exists_angle_net (m : ℕ) :
    ∃ N : Finset (Feature m), N.card ≤ 9^m ∧ (∀ w ∈ N, ‖w‖ = 1) ∧
      ∀ u : Feature m, ‖u‖ = 1 → ∃ w ∈ N, 1 - ⟪u, w⟫^2 ≤ 1/16 := by
  classical
  obtain ⟨S, hcard, _, hcover⟩ := exists_quarter_net m
  let D := S.filter (fun x => x ≠ 0)
  let unit (x : Feature m) := ‖x‖⁻¹ • x
  have hunit (x : Feature m) (hx : x ≠ 0) : ‖unit x‖ = 1 := by
    simp [unit, norm_smul, norm_ne_zero_iff.mpr hx]
  refine ⟨D.image unit, (Finset.card_image_le.trans (Finset.card_filter_le ..)).trans hcard, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    exact hunit x (Finset.mem_filter.mp hx).2
  · intro u hu
    obtain ⟨x, hxS, hx⟩ := hcover u hu.le
    have hne : x ≠ 0 := by
      rintro rfl
      simp [hu] at hx
      norm_num at hx
    have hin : x ∈ D := Finset.mem_filter.mpr ⟨hxS, hne⟩
    refine ⟨unit x, Finset.mem_image_of_mem unit hin, ?_⟩
    have hscale : ‖x‖ • unit x = x := by
      simp [unit, smul_smul, norm_ne_zero_iff.mpr hne]
    have hd := sq_le_sq' (by linarith [norm_nonneg (u - x)] : -(1/4 : ℝ) ≤ ‖u - x‖) hx
    have hexp := norm_sub_sq_real u (‖x‖ • unit x)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (norm_nonneg x), hunit x hne,
      mul_one, hu, hscale] at hexp
    nlinarith [sq_nonneg (‖x‖ - ⟪u, unit x⟫)]

/-- An eigenvalue differs from the Rayleigh quotient of a nearby unit direction
by at most twice the operator norm times the squared sine of their angle. -/
private theorem eigenvalue_rayleigh_error {E : Covariance m} (hE : E.IsHermitian) (i : Fin m)
    {w : Feature m} (hw : ‖w‖ = 1) :
    |hE.eigenvalues i - quadraticLoss E w| ≤
      2 * ‖E‖ * (1 - ⟪hE.eigenvectorBasis i, w⟫^2) := by
  let T := toEuclideanCLM (𝕜 := ℝ) (n := Fin m) E
  let u := hE.eigenvectorBasis i
  let t := hE.eigenvalues i
  let c := ⟪u, w⟫
  let z := w - c • u
  have hu : ‖u‖ = 1 := hE.eigenvectorBasis.orthonormal.1 i
  have heu : T u = t • u := by
    apply WithLp.ofLp_injective
    exact hE.mulVec_eigenvectorBasis i
  have hself : IsSelfAdjoint T := hE.isSelfAdjoint.map _
  have hsym : ⟪u, T w⟫ = t * c := by
    calc _ = ⟪T u, w⟫ := (hself.isSymmetric u w).symm
         _ = _ := by rw [heu, real_inner_smul_left]
  have hzz : ‖z‖^2 = 1 - c^2 := by
    rw [show z = w - c • u from rfl, norm_sub_sq_real, real_inner_smul_right, real_inner_comm u w,
      norm_smul, hw, hu, Real.norm_eq_abs, mul_one, sq_abs]
    change _ = 1 - ⟪u, w⟫ ^ 2
    dsimp [c]
    ring
  have hq : ⟪z, T z⟫ = ⟪w, T w⟫ - t*c^2 := by
    simp only [z, map_sub, map_smul, heu, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu, hsym, real_inner_comm u w]
    change _ = _ - t * ⟪u, w⟫^2
    dsimp [c]
    ring
  have hz : |⟪z, T z⟫| ≤ ‖E‖ * ‖z‖^2 := by
    calc _ ≤ ‖z‖ * ‖T z‖ := abs_real_inner_le_norm ..
         _ ≤ ‖z‖ * (‖T‖ * ‖z‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
         _ = _ := by change ‖z‖ * (‖E‖ * ‖z‖) = _; ring
  have ht := T.le_opNorm u
  rw [heu, norm_smul, hu, mul_one, mul_one, Real.norm_eq_abs] at ht
  change |t| ≤ ‖E‖ at ht
  rw [quadraticLoss, ← inner_toEuclideanCLM]
  change |t - ⟪w, T w⟫| ≤ 2 * ‖E‖ * (1 - c^2)
  rw [show t - ⟪w, T w⟫ = t * (1-c^2) + (-⟪z, T z⟫) by rw [hq]; ring]
  calc _ ≤ |t * (1-c^2)| + |-⟪z, T z⟫| := abs_add_le ..
       _ = |t| * ‖z‖^2 + |⟪z, T z⟫| := by rw [← hzz, abs_mul,
         abs_of_nonneg (sq_nonneg ‖z‖), abs_neg]
       _ ≤ ‖E‖ * ‖z‖^2 + ‖E‖ * ‖z‖^2 := by gcongr
       _ = _ := by rw [hzz]; ring

/-- At most `9^m` unit directions control the absolute Rayleigh quotient of
every real symmetric matrix in dimension `m`, with approximation factor `8/7`. -/
theorem exists_sharp_quarter_net (m : ℕ) :
    ∃ N : Finset (Feature m), N.card ≤ 9^m ∧ (∀ w ∈ N, ‖w‖ = 1) ∧
      ∀ E : Covariance m, E.IsHermitian → ∀ a : ℝ, 0 ≤ a →
        (∀ w ∈ N, |quadraticLoss E w| ≤ a) → (7/8 : ℝ) * ‖E‖ ≤ a := by
  obtain ⟨N, hcard, hunit, hcover⟩ := exists_angle_net m
  refine ⟨N, hcard, hunit, ?_⟩
  intro E hE a ha hbound
  have hnorm : ‖E‖ ≤ a + ‖E‖/8 := by
    conv_lhs => rw [← cfc_id ℝ E hE.isSelfAdjoint]
    refine norm_cfc_le (by positivity) fun x hx => ?_
    obtain ⟨i, rfl⟩ := hE.spectrum_real_eq_range_eigenvalues ▸ hx
    obtain ⟨w, hw, hwangle⟩ := hcover (hE.eigenvectorBasis i) (hE.eigenvectorBasis.orthonormal.1 i)
    have herr := eigenvalue_rayleigh_error hE i (hunit w hw)
    change |hE.eigenvalues i| ≤ _
    calc _ ≤ |hE.eigenvalues i - quadraticLoss E w| + |quadraticLoss E w| := by
              simpa using abs_add_le (hE.eigenvalues i - quadraticLoss E w) (quadraticLoss E w)
         _ ≤ (2*‖E‖)*(1/16) + a := add_le_add (herr.trans (by gcongr)) (hbound w hw)
         _ = _ := by ring
  linarith

end Papers.arxiv_2612_42617
