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

public import Papers.arxiv_2612_42617.CompanionColumnRank
public import Mathlib.Analysis.Matrix.Order

/-! # Operator-norm comparison for companion matrices with nearly unit tail weights -/

@[expose] public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

private theorem weightedCompanion_sub (X : Matrix (Fin n) (Fin p) ℝ) (u v : Fin p → ℝ) :
    weightedCompanion X u - weightedCompanion X v = weightedCompanion X (u - v) := by
  simp [weightedCompanion, sub_smul, Finset.sum_sub_distrib]

private theorem weightedCompanion_smul (X : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ) (s : ℝ) :
    s • weightedCompanion X v = weightedCompanion X (s • v) := by
  simp [weightedCompanion, Finset.smul_sum, smul_smul]

/-- Increasing the column weights increases the companion in Loewner order. -/
theorem weightedCompanion_mono (X : Matrix (Fin n) (Fin p) ℝ) {u v : Fin p → ℝ} (h : u ≤ v) :
    weightedCompanion X u ≤ weightedCompanion X v := by
  rw [Matrix.le_iff, weightedCompanion_sub]
  exact weightedCompanion_posSemidef _ _ fun j => sub_nonneg.mpr (h j)

/-- On the tail outside `H`, replacing weights in `[1,1+ε]` by one produces a
positive error bounded above by ε times the unweighted tail companion. -/
theorem tailCompanion_sub_order (X : Matrix (Fin n) (Fin p) ℝ) {t ε : ℝ} (ht : 0 ≤ t)
    (γ : Fin p → ℝ) (H : Finset (Fin p)) (hγ : ∀ j ∉ H, 1 ≤ γ j ∧ γ j ≤ 1 + ε) :
    0 ≤ tailCompanion X t γ H - tailCompanion X t (fun _ => 1) H ∧
      tailCompanion X t γ H - tailCompanion X t (fun _ => 1) H ≤
        ε • tailCompanion X t (fun _ => 1) H := by
  unfold tailCompanion
  constructor
  · apply sub_nonneg.mpr (weightedCompanion_mono X ?_)
    intro j
    by_cases hj : j ∈ H
    · simp [hj]
    · simpa only [ite_eq_right hj] using mul_le_mul_of_nonneg_left (hγ j hj).1 ht
  · rw [weightedCompanion_sub, weightedCompanion_smul]
    apply weightedCompanion_mono X
    intro j
    by_cases hj : j ∈ H
    · simp [hj]
    · simp only [Pi.sub_apply, Pi.smul_apply, ite_eq_right hj, smul_eq_mul, mul_one]
      linarith [mul_le_mul_of_nonneg_left (hγ j hj).2 ht]

private theorem real_opNorm_mono {A B : Matrix (Fin n) (Fin n) ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    ‖A‖ ≤ ‖B‖ := by
  have hB := hA.trans hAB
  have hBnorm : B ≤ algebraMap ℝ _ ‖B‖ := le_algebraMap_of_spectrum_le
    (fun x hx => (Real.le_norm_self x).trans
      (IsometricContinuousFunctionalCalculus.norm_spectrum_le B hx (IsSelfAdjoint.of_nonneg hB)))
    (IsSelfAdjoint.of_nonneg hB)
  have hspec := (le_algebraMap_iff_spectrum_le (IsSelfAdjoint.of_nonneg hA)).mp
    (hAB.trans hBnorm)
  rw [← cfc_id' ℝ A (IsSelfAdjoint.of_nonneg hA)]
  exact norm_cfc_le (norm_nonneg _) fun x hx => by
    simpa only [Real.norm_of_nonneg (spectrum_nonneg_of_nonneg hA hx)] using hspec x hx

/-- The real operator-norm error of replacing the tail weights by one. -/
theorem tailCompanion_sub_opNorm_le (X : Matrix (Fin n) (Fin p) ℝ) {t ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (γ : Fin p → ℝ) (H : Finset (Fin p))
    (hγ : ∀ j ∉ H, 1 ≤ γ j ∧ γ j ≤ 1 + ε) :
    ‖tailCompanion X t γ H - tailCompanion X t (fun _ => 1) H‖ ≤
      ε * ‖tailCompanion X t (fun _ => 1) H‖ := by
  obtain ⟨h₀, hle⟩ := tailCompanion_sub_order X ht γ H hγ
  simpa only [norm_smul, Real.norm_of_nonneg hε] using real_opNorm_mono h₀ hle

/-- Complexification of a real symmetric matrix is norm-contractive. -/
theorem opNorm_map_ofReal_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ‖A.map Complex.ofReal‖ ≤ ‖A‖ := by
  let F : Matrix (Fin n) (Fin n) ℝ →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (Algebra.ofId ℝ ℂ).mapMatrix
  have hF := (hA.map Complex.ofReal (by intro x; simp)).isSelfAdjoint
  rw [← cfc_id' ℝ _ hF]
  exact norm_cfc_le (norm_nonneg _) fun _ hx =>
    IsometricContinuousFunctionalCalculus.norm_spectrum_le A
      (AlgHom.spectrum_apply_subset F A hx) hA.isSelfAdjoint

/-- The complexified perturbation obeys the same bound in terms of the real
unweighted tail, so it can be used inside complex resolvent products. -/
theorem tailCompanion_sub_complex_opNorm_le (X : Matrix (Fin n) (Fin p) ℝ) {t ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (γ : Fin p → ℝ) (H : Finset (Fin p))
    (hγ : ∀ j ∉ H, 1 ≤ γ j ∧ γ j ≤ 1 + ε) :
    ‖(tailCompanion X t γ H).map Complex.ofReal -
        (tailCompanion X t (fun _ => 1) H).map Complex.ofReal‖ ≤
      ε * ‖tailCompanion X t (fun _ => 1) H‖ := by
  have h₀ := (tailCompanion_sub_order X ht γ H hγ).1
  have h := (opNorm_map_ofReal_le h₀.posSemidef.isHermitian).trans
    (tailCompanion_sub_opNorm_le X ht hε γ H hγ)
  let F : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix
  change ‖F _ - F _‖ ≤ _
  rw [← map_sub]
  exact h

end Papers.arxiv_2612_42617
