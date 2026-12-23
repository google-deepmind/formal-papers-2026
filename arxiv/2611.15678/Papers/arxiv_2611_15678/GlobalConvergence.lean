/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim,
   Hung V. Tran, Yuming P. Zhang, "Newton's Method and Policy Iterations for Viscous
   Hamilton--Jacobi Equations", arXiv:2611.15678 (v2), https://arxiv.org/abs/2611.15678.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_15678.NewtonSetup

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Global `L^∞` Convergence of Newton's Method (Theorem 3.1)

This file formalizes Section 3.1 (`\ref{thm:main1}` in `GGKTZ_revised.tex:731-866`),
establishing the global
exponential convergence
`‖u^k - u‖_{L^∞(ℝⁿ × [0, T])} ≤ C(T, ‖D_p H‖_{L^∞}) ‖Du^0 - Du‖_{L^∞(ℝⁿ × [0, T])} 2^{-k}`
for all `k ≥ 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_15678

open Set Metric TauCeti ParabolicSpaceTime ParabolicC2HolderSpace ContinuousLinearMap
open scoped NNReal BoundedContinuousFunction InnerProductSpace

/-- Auxiliary quadratic energy `φ^k = (1/2) (u^k - u)^2 ∈ X_T`. -/
private def errEnergy {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    (v : XT n hT α) : XT n hT α :=
  (1 / 2 : ℝ) • ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα1 v v)

@[simp]
private theorem errEnergy_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    (v : XT n hT α) (p : Slab n T) :
    errEnergy hα1 v p = 1 / 2 * (v p) ^ 2 := by
  simp [errEnergy, sq]

private theorem errEnergy_nonneg {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    (v : XT n hT α) (p : Slab n T) : 0 ≤ errEnergy hα1 v p := by
  rw [errEnergy_apply]
  positivity

private theorem errEnergy_spatialTrace_eq_zero {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (hα1 : α ≤ 1) {v : XT n hT α} (hv : v.spatialTrace (initTime hT) = 0) :
    (errEnergy hα1 v).spatialTrace (initTime hT) = 0 := by
  rw [errEnergy, spatialTrace_smul,
    ContinuousLinearMap.spatialTrace_compParabolicC2Holder₂_eq_zero _ hα1 v hv, smul_zero]

private theorem heatOp_errEnergy {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    (v : XT n hT α) (p : Slab n T) :
    heatOp hα1 (errEnergy hα1 v) p = v p * heatOp hα1 v p - ‖gradVec v p‖ ^ 2 := by
  have hmul : ∀ φ : XT n hT α,
      timeDerivL ((1 / 2 : ℝ) • φ) p = 1 / 2 * timeDerivL φ p := fun φ ↦ by
    simp [map_smul, HolderSpace.smul_apply, smul_eq_mul]
  have hlap : ∀ φ : XT n hT α,
      laplVal ((1 / 2 : ℝ) • φ) p = 1 / 2 * laplVal φ p := fun φ ↦ by
    simp [laplVal_smul]
  rw [heatOp_apply, errEnergy, hmul, hlap, timeDerivL_compParabolicC2Holder₂]
  simp only [ContinuousLinearMap.mul_apply']
  have hlap2 :
      laplVal ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα1 v v) p =
        2 * (v p * laplVal v p) + 2 * ‖gradVec v p‖ ^ 2 := by
    simp only [laplVal_def, spatialSecondFDerivL_compParabolicC2Holder₂,
      ContinuousLinearMap.mul_apply']
    have hnorm : ‖gradVec v p‖ ^ 2 =
        ∑ i : Fin n, spatialFDerivL v p (EuclideanSpace.single i 1) *
          spatialFDerivL v p (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq]
    rw [hnorm]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hlap2, heatOp_apply]
  ring

private theorem heatOp_expMul {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    (C : ℝ) (φ : XT n hT α) (p : Slab n T) :
    heatOp hα1 ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα1
        (expTimeParabolic hT hα1 C) φ) p =
      Real.exp (-C * slabTimeVal p) * (heatOp hα1 φ p - C * φ p) := by
  rw [heatOp_apply, timeDerivL_compParabolicC2Holder₂]
  simp only [ContinuousLinearMap.mul_apply', expTimeParabolic_apply, timeDerivL_expTimeParabolic]
  have hlap :
      laplVal ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα1
        (expTimeParabolic hT hα1 C) φ) p =
        Real.exp (-C * slabTimeVal p) * laplVal φ p := by
    simp only [laplVal_def, spatialSecondFDerivL_compParabolicC2Holder₂,
      ContinuousLinearMap.mul_apply', expTimeParabolic_apply, spatialFDerivL_expTimeParabolic,
      HolderSpace.zero_apply, _root_.zero_apply, zero_mul, add_zero,
      spatialSecondFDerivL_expTimeParabolic]
    rw [← Finset.mul_sum]
  rw [hlap, heatOp_apply]
  ring

/-- Squared Euclidean gradient norm `|Dv|²` in `HolderSpace α (Slab n T) ℝ`. -/
private def gradSqHolder {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    (v : XT n hT α) : HolderSpace α (Slab n T) ℝ :=
  ∑ i : Fin n,
    let gi : HolderSpace α (Slab n T) ℝ :=
      HolderSpace.compLeftL (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) (gradVecHolderL hα1 v)
    (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ gi gi

@[simp]
private theorem gradSqHolder_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    (v : XT n hT α) (p : Slab n T) :
    gradSqHolder hα1 v p = ‖gradVec v p‖ ^ 2 := by
  rw [gradSqHolder, HolderSpace.sum_apply, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
    HolderSpace.compLeftL_apply, gradVecHolderL_apply, innerSL_apply_apply]
  rw [real_inner_comm, inner_gradVec_eq_spatialFDerivL, gradVec_apply, Real.norm_eq_abs, sq_abs, sq]

private theorem H_lip_p_of_bound {n : ℕ} {H : Euc n → Euc n → ℝ}
    (hdiff : Differentiable ℝ (Function.uncurry H))
    {M₁ : ℝ} (_hM₁ : 0 ≤ M₁) (hDp : ∀ x p : Euc n, ‖gradP H x p‖ ≤ M₁)
    (x p q : Euc n) :
    |H x p - H x q| ≤ M₁ * ‖p - q‖ := by
  have hS : Convex ℝ (univ : Set (Euc n)) := convex_univ
  have hx : Differentiable ℝ (H x) := fun r ↦
    (hdiff (x, r)).comp r ((differentiableAt_const x).prodMk differentiableAt_id)
  have hbd : ∀ r ∈ (univ : Set (Euc n)), ‖fderiv ℝ (H x) r‖ ≤ M₁ := fun r _ ↦ by
    rw [← norm_gradP]
    exact hDp x r
  simpa [Real.norm_eq_abs] using
    hS.norm_image_sub_le_of_norm_fderiv_le (fun r _ ↦ hx r) hbd (mem_univ q) (mem_univ p)

private theorem spatialTrace_eval {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (u : XT n hT α) (x : Euc n) :
    u (slabMk x (initTime hT)) = u.spatialTrace (initTime hT) x := by
  rw [spatialTrace_apply]

private theorem heatOp_nonpos_le_zero {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    {w : XT n hT α} (hpde : ∀ q : Slab n T, heatOp hα1 w q ≤ 0)
    (hinit : ∀ x : Euc n, w (slabMk x (initTime hT)) ≤ 0) (p : Slab n T) :
    w p ≤ 0 := by
  have hw_le := le_exp_mul_mul_add_mul_of_euclideanParabolicOperatorL_le hα1
    (a := idCoeff n α) (b := 0) (c := 0) (γ := 0) (M := 0) (K := 0)
    (fun q ξ ↦ (idCoeff_lower q ξ |> le_trans (by positivity)))
    (fun _ ↦ by simp) le_rfl le_rfl le_rfl w
    (fun q ↦ by rw [← heatOp_eq_euclideanParabolicOperatorL]; exact hpde q)
    (fun x ↦ by rw [← initTime_eq]; exact hinit x)
    p
  simp only [zero_mul, Real.exp_zero, mul_zero, add_zero] at hw_le
  exact hw_le

private theorem heatOp_le_zero_nonneg {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    {w : XT n hT α} (hpde : ∀ q : Slab n T, 0 ≤ heatOp hα1 w q)
    (hinit : ∀ x : Euc n, 0 ≤ w (slabMk x (initTime hT))) (p : Slab n T) :
    0 ≤ w p := by
  have hneg := heatOp_nonpos_le_zero hα1 (w := -w)
    (fun q ↦ by rw [map_neg, HolderSpace.neg_apply]; linarith only [hpde q])
    (fun x ↦ by rw [ParabolicC2HolderSpace.neg_apply]; linarith only [hinit x]) p
  rw [ParabolicC2HolderSpace.neg_apply] at hneg
  linarith only [hneg]

private theorem newtonErr_phi_ineq {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hDp : ∀ x p : Euc n, ‖gradP H x p‖ ≤ M₁)
    (hdiff : Differentiable ℝ (Function.uncurry H))
    {g : InitSpace n α} {u : XT n hT α} (hu : IsClassicalHJBSol H g u)
    (u₀ : XT n hT α) {C : ℝ} (hC17 : 17 * M₁ ^ 2 ≤ C) (j : ℕ) (p : Slab n T) :
    heatOp hα₁.le (errEnergy hα₁.le (newtonSeq hα₀ hα₁ hH g u₀ (j + 1) - u)) p -
        C * errEnergy hα₁.le (newtonSeq hα₀ hα₁ hH g u₀ (j + 1) - u) p ≤
      -(1 / 2) * ‖gradVec (newtonSeq hα₀ hα₁ hH g u₀ (j + 1) - u) p‖ ^ 2 +
        1 / 8 * ‖gradVec (newtonSeq hα₀ hα₁ hH g u₀ j - u) p‖ ^ 2 := by
  let seq := newtonSeq hα₀ hα₁ hH g u₀
  let v := fun k ↦ seq k - u
  let phi := fun k ↦ errEnergy hα₁.le (v k)
  have hv_pde :
      heatOp hα₁.le (v (j + 1)) p =
        -(⟪gradP H (slabSpace p) (gradVec (seq j) p), gradVec (v (j + 1)) p⟫_ℝ +
          (H (slabSpace p) (gradVec (seq j) p) - H (slabSpace p) (gradVec u p) -
            ⟪gradP H (slabSpace p) (gradVec (seq j) p), gradVec (v j) p⟫_ℝ)) := by
    have hp1 := newtonStep_pde hα₀ hα₁ hH g (seq j) p
    have hp2 := hu.pde p
    have hseq1 : seq (j + 1) = newtonStep hα₀ hα₁ hH g (seq j) := newtonSeq_succ hα₀ hα₁ hH g u₀ j
    rw [heatOp_apply]
    have htd : timeDerivL (v (j + 1)) p = timeDerivL (seq (j + 1)) p - timeDerivL u p := by
      simp [v, map_sub]
    have hlp : laplVal (v (j + 1)) p = laplVal (seq (j + 1)) p - laplVal u p := by
      simp [v]
    have hgd : gradVec (v (j + 1)) p = gradVec (seq (j + 1)) p - gradVec u p := by
      simp [v]
    have hgd0 : gradVec (v j) p = gradVec (seq j) p - gradVec u p := by
      simp [v]
    rw [htd, hlp, hgd, hgd0, hseq1, inner_sub_right, inner_sub_right]
    linarith only [hp1, hp2]
  have hRk :
      |H (slabSpace p) (gradVec (seq j) p) - H (slabSpace p) (gradVec u p) -
          ⟪gradP H (slabSpace p) (gradVec (seq j) p), gradVec (v j) p⟫_ℝ| ≤
        2 * M₁ * ‖gradVec (v j) p‖ := by
    have h1 := H_lip_p_of_bound hdiff hM₁ hDp (slabSpace p) (gradVec (seq j) p) (gradVec u p)
    have h2 : |⟪gradP H (slabSpace p) (gradVec (seq j) p), gradVec (v j) p⟫_ℝ| ≤
        M₁ * ‖gradVec (v j) p‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hDp _ _) (norm_nonneg _))
    have hgd0 : gradVec (seq j) p - gradVec u p = gradVec (v j) p := by simp [v]
    rw [hgd0] at h1
    calc |H (slabSpace p) (gradVec (seq j) p) - H (slabSpace p) (gradVec u p) -
          ⟪gradP H (slabSpace p) (gradVec (seq j) p), gradVec (v j) p⟫_ℝ|
        ≤ |H (slabSpace p) (gradVec (seq j) p) - H (slabSpace p) (gradVec u p)| +
            |⟪gradP H (slabSpace p) (gradVec (seq j) p), gradVec (v j) p⟫_ℝ| := abs_sub _ _
      _ ≤ M₁ * ‖gradVec (v j) p‖ + M₁ * ‖gradVec (v j) p‖ := add_le_add h1 h2
      _ = 2 * M₁ * ‖gradVec (v j) p‖ := by ring
  have hbk : |⟪gradP H (slabSpace p) (gradVec (seq j) p), gradVec (v (j + 1)) p⟫_ℝ| ≤
      M₁ * ‖gradVec (v (j + 1)) p‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hDp _ _) (norm_nonneg _))
  have hheat :
      heatOp hα₁.le (phi (j + 1)) p ≤
        M₁ * |v (j + 1) p| * ‖gradVec (v (j + 1)) p‖ +
          2 * M₁ * |v (j + 1) p| * ‖gradVec (v j) p‖ - ‖gradVec (v (j + 1)) p‖ ^ 2 := by
    rw [show phi (j + 1) = errEnergy hα₁.le (v (j + 1)) from rfl, heatOp_errEnergy, hv_pde]
    have hneg1 : -(v (j + 1) p * ⟪gradP H (slabSpace p) (gradVec (seq j) p),
        gradVec (v (j + 1)) p⟫_ℝ) ≤ M₁ * |v (j + 1) p| * ‖gradVec (v (j + 1)) p‖ := by
      calc -(v (j + 1) p * ⟪gradP H (slabSpace p) (gradVec (seq j) p),
            gradVec (v (j + 1)) p⟫_ℝ)
          ≤ |v (j + 1) p * ⟪gradP H (slabSpace p) (gradVec (seq j) p),
              gradVec (v (j + 1)) p⟫_ℝ| := neg_le_abs _
        _ = |v (j + 1) p| * |⟪gradP H (slabSpace p) (gradVec (seq j) p),
              gradVec (v (j + 1)) p⟫_ℝ| := abs_mul _ _
        _ ≤ |v (j + 1) p| * (M₁ * ‖gradVec (v (j + 1)) p‖) := by gcongr
        _ = M₁ * |v (j + 1) p| * ‖gradVec (v (j + 1)) p‖ := by ring
    have hneg2 : -(v (j + 1) p * (H (slabSpace p) (gradVec (seq j) p) -
        H (slabSpace p) (gradVec u p) - ⟪gradP H (slabSpace p) (gradVec (seq j) p),
          gradVec (v j) p⟫_ℝ)) ≤ 2 * M₁ * |v (j + 1) p| * ‖gradVec (v j) p‖ := by
      calc -(v (j + 1) p * (H (slabSpace p) (gradVec (seq j) p) -
            H (slabSpace p) (gradVec u p) - ⟪gradP H (slabSpace p) (gradVec (seq j) p),
              gradVec (v j) p⟫_ℝ))
          ≤ |v (j + 1) p * (H (slabSpace p) (gradVec (seq j) p) -
              H (slabSpace p) (gradVec u p) - ⟪gradP H (slabSpace p) (gradVec (seq j) p),
                gradVec (v j) p⟫_ℝ)| := neg_le_abs _
        _ = |v (j + 1) p| * |H (slabSpace p) (gradVec (seq j) p) -
              H (slabSpace p) (gradVec u p) - ⟪gradP H (slabSpace p) (gradVec (seq j) p),
                gradVec (v j) p⟫_ℝ| := abs_mul _ _
        _ ≤ |v (j + 1) p| * (2 * M₁ * ‖gradVec (v j) p‖) := by gcongr
        _ = 2 * M₁ * |v (j + 1) p| * ‖gradVec (v j) p‖ := by ring
    linarith only [hneg1, hneg2]
  have hy1 : M₁ * |v (j + 1) p| * ‖gradVec (v (j + 1)) p‖ ≤
      1 / 2 * ‖gradVec (v (j + 1)) p‖ ^ 2 + 1 / 2 * M₁ ^ 2 * (v (j + 1) p) ^ 2 := by
    have hsq : 0 ≤ (‖gradVec (v (j + 1)) p‖ - M₁ * |v (j + 1) p|) ^ 2 := sq_nonneg _
    have habs : |v (j + 1) p| ^ 2 = (v (j + 1) p) ^ 2 := sq_abs _
    nlinarith only [hsq, habs]
  have hy2 : 2 * M₁ * |v (j + 1) p| * ‖gradVec (v j) p‖ ≤
      1 / 8 * ‖gradVec (v j) p‖ ^ 2 + 8 * M₁ ^ 2 * (v (j + 1) p) ^ 2 := by
    have hsq : 0 ≤ (‖gradVec (v j) p‖ - 8 * M₁ * |v (j + 1) p|) ^ 2 := sq_nonneg _
    have habs : |v (j + 1) p| ^ 2 = (v (j + 1) p) ^ 2 := sq_abs _
    nlinarith only [hsq, habs]
  have hphi_eq : phi (j + 1) p = 1 / 2 * (v (j + 1) p) ^ 2 := errEnergy_apply hα₁.le _ p
  have hvsq : 0 ≤ (v (j + 1) p) ^ 2 := sq_nonneg _
  nlinarith only [hheat, hy1, hy2, hphi_eq, hC17, hvsq]

/-- **Theorem 3.1 (Global `L^∞` convergence)** (`\ref{thm:main1}` in `GGKTZ_revised.tex:733-746`):
For any `T > 0` and global gradient bound `M₁ ≥ ‖D_p H‖_{L^∞}`, there exists `C > 0` depending
only on `(T, M₁)` such that for any classical solution `u ∈ X_T`, admissible guess `u^0 ∈ X_T`,
and `k ≥ 1`, `|u^k - u|_0 ≤ C |Du^0 - Du|_0 2^{-k}`. -/
theorem theorem_3_1_global_Linfty_convergence
    {T M₁ : ℝ} (hT : 0 < T) (hM₁ : 0 ≤ M₁) :
    ∃ C_T : ℝ, 0 < C_T ∧ ∀ {n : ℕ} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
      {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H)
      (_hDp : ∀ x p : Euc n, ‖gradP H x p‖ ≤ M₁)
      {g : InitSpace n α} {u : XT n hT α} (_hu : IsClassicalHJBSol H g u)
      {u₀ : XT n hT α} (_hu₀ : IsAdmissibleInit g u₀)
      (k : ℕ) (_hk : 1 ≤ k),
      spatialSupNorm (newtonSeq hα₀ hα₁ hH g u₀ k - u) ≤
        C_T * gradSupNorm (u₀ - u) * (2 : ℝ) ^ (-(k : ℤ)) := by
  let C : ℝ := max 1 (17 * M₁ ^ 2)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_T : ℝ := Real.sqrt (Real.exp (C * T) / C)
  have hCT_pos : 0 < C_T := Real.sqrt_pos.mpr (div_pos (Real.exp_pos _) hC)
  refine ⟨C_T, hCT_pos, ?_⟩
  intro n α hα₀ hα₁ H hH hDp g u hu u₀ hu₀ k hk
  have hdiff : Differentiable ℝ (Function.uncurry H) := hH.smooth.differentiable (by positivity)
  let seq : ℕ → XT n hT α := newtonSeq hα₀ hα₁ hH g u₀
  let v : ℕ → XT n hT α := fun j ↦ seq j - u
  have hv_init : ∀ j : ℕ, (v j).spatialTrace (initTime hT) = 0 := by
    intro j
    cases j with
    | zero =>
      dsimp only [v, seq]
      rw [newtonSeq_zero, spatialTrace_sub, hu₀.eq, hu.init, sub_self]
    | succ m =>
      dsimp only [v, seq]
      rw [newtonSeq_succ, spatialTrace_sub, newtonStep_init, hu.init, sub_self]
  let phi : ℕ → XT n hT α := fun j ↦ errEnergy hα₁.le (v j)
  let psi : ℕ → XT n hT α := fun j ↦
    (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα₁.le
      (expTimeParabolic hT hα₁.le C) (phi j)
  let xi : ℕ → XT n hT α := fun j ↦
    (euclideanCauchyDataCLE hT hα₀ hα₁ (idCoeff n α) 0 0 zero_lt_one idCoeff_lower).symm
      ((1 / 2 : ℝ) • ((ContinuousLinearMap.mul ℝ ℝ).compHolder₂
        (expTimeHolder hT hα₁.le C) (gradSqHolder hα₁.le (v j))), 0)
  have hxi_pde : ∀ j p,
      heatOp hα₁.le (xi j) p = 1 / 2 * Real.exp (-C * slabTimeVal p) * ‖gradVec (v j) p‖ ^ 2 := by
    intro j p
    have hiff := (euclideanCauchyDataCLE_symm_eq_iff hT hα₀ hα₁ (idCoeff n α) 0 0
      zero_lt_one idCoeff_lower
      ((1 / 2 : ℝ) • ((ContinuousLinearMap.mul ℝ ℝ).compHolder₂
        (expTimeHolder hT hα₁.le C) (gradSqHolder hα₁.le (v j))))
      0 (xi j)).mp rfl
    have hev := HolderSpace.ext_iff.mp hiff.1 p
    rw [← heatOp_eq_euclideanParabolicOperatorL] at hev
    rw [hev]
    simp [mul_assoc]
  have hxi_init : ∀ j, (xi j).spatialTrace (initTime hT) = 0 := by
    intro j
    rw [initTime_eq]
    exact ((euclideanCauchyDataCLE_symm_eq_iff hT hα₀ hα₁ (idCoeff n α) 0 0
      zero_lt_one idCoeff_lower _ 0 (xi j)).mp rfl).2
  have hxi_nonneg : ∀ j p, 0 ≤ xi j p := fun j p ↦
    heatOp_le_zero_nonneg hα₁.le
      (fun q ↦ by rw [hxi_pde j q]; positivity)
      (fun x ↦ by rw [spatialTrace_eval, hxi_init j]; simp)
      p
  have hphi_ineq : ∀ j p,
      heatOp hα₁.le (phi (j + 1)) p - C * phi (j + 1) p ≤
        -(1 / 2) * ‖gradVec (v (j + 1)) p‖ ^ 2 + 1 / 8 * ‖gradVec (v j) p‖ ^ 2 := by
    intro j p
    dsimp only [phi, v, seq]
    exact newtonErr_phi_ineq hα₀ hα₁ hH hM₁ hDp hdiff hu u₀ (le_max_right _ _) j p
  have hpsi_ineq : ∀ j p,
      heatOp hα₁.le (psi (j + 1)) p ≤
        Real.exp (-C * slabTimeVal p) *
          (-(1 / 2) * ‖gradVec (v (j + 1)) p‖ ^ 2 + 1 / 8 * ‖gradVec (v j) p‖ ^ 2) := by
    intro j p
    rw [show psi (j + 1) = (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα₁.le
      (expTimeParabolic hT hα₁.le C) (phi (j + 1)) from rfl, heatOp_expMul]
    exact mul_le_mul_of_nonneg_left (hphi_ineq j p) (Real.exp_pos _).le
  have hstep : ∀ j p, psi (j + 1) p + xi (j + 1) p ≤ (1 / 4 : ℝ) * xi j p := by
    intro j p
    let w : XT n hT α := psi (j + 1) + xi (j + 1) - (1 / 4 : ℝ) • xi j
    have hw_pde : ∀ q, heatOp hα₁.le w q ≤ 0 := by
      intro q
      have hlin : heatOp hα₁.le w q =
          heatOp hα₁.le (psi (j + 1)) q + heatOp hα₁.le (xi (j + 1)) q -
            1 / 4 * heatOp hα₁.le (xi j) q := by
        simp [w, map_sub, map_add, map_smul, HolderSpace.sub_apply, HolderSpace.add_apply,
          HolderSpace.smul_apply]
      rw [hlin, hxi_pde (j + 1) q, hxi_pde j q]
      linarith only [hpsi_ineq j q]
    have hw_init : ∀ x, w (slabMk x (initTime hT)) ≤ 0 := by
      intro x
      have hp1 : (phi (j + 1)).spatialTrace (initTime hT) = 0 :=
        errEnergy_spatialTrace_eq_zero hα₁.le (hv_init (j + 1))
      have hps1 : (psi (j + 1)).spatialTrace (initTime hT) = 0 :=
        ContinuousLinearMap.spatialTrace_compParabolicC2Holder₂_eq_zero _ hα₁.le _ hp1
      have hw_tr : w.spatialTrace (initTime hT) = 0 := by
        simp [w, hps1, hxi_init]
      rw [spatialTrace_eval, hw_tr]
      simp
    have hw_le := heatOp_nonpos_le_zero hα₁.le hw_pde hw_init p
    simp only [w, ParabolicC2HolderSpace.sub_apply, ParabolicC2HolderSpace.add_apply,
      ParabolicC2HolderSpace.smul_apply, smul_eq_mul] at hw_le
    linarith only [hw_le]
  have hpsi_nonneg : ∀ j p, 0 ≤ psi j p := by
    intro j p
    simp only [psi, ContinuousLinearMap.compParabolicC2Holder₂_apply,
      ContinuousLinearMap.mul_apply', expTimeParabolic_apply]
    exact mul_nonneg (Real.exp_pos _).le (errEnergy_nonneg hα₁.le _ p)
  have hxi_decay : ∀ j p, xi j p ≤ (1 / 4 : ℝ) ^ j * xi 0 p := by
    intro j
    induction j with
    | zero => intro p; simp
    | succ j ih =>
      intro p
      have h1 : xi (j + 1) p ≤ (1 / 4 : ℝ) * xi j p := by
        linarith [hstep j p, hpsi_nonneg (j + 1) p]
      calc xi (j + 1) p ≤ 1 / 4 * xi j p := h1
        _ ≤ 1 / 4 * ((1 / 4 : ℝ) ^ j * xi 0 p) := by gcongr; exact ih p
        _ = (1 / 4 : ℝ) ^ (j + 1) * xi 0 p := by rw [pow_succ']; ring
  -- Barrier `eta` for `xi 0`:
  let G0 : ℝ := gradSupNorm (v 0)
  let eta : XT n hT α :=
    (G0 ^ 2 / (2 * C)) • (ParabolicC2HolderSpace.const 1 - expTimeParabolic hT hα₁.le C)
  have heta_pde : ∀ q, heatOp hα₁.le eta q = 1 / 2 * Real.exp (-C * slabTimeVal q) * G0 ^ 2 := by
    intro q
    have hconst : heatOp hα₁.le (ParabolicC2HolderSpace.const (α := α) (E := Euc n) (hab := hT) 1)
        q = 0 := by
      simp [heatOp_apply]
    have hexp : heatOp hα₁.le (expTimeParabolic hT hα₁.le C) q =
        -C * Real.exp (-C * slabTimeVal q) := by
      simp [heatOp_apply]
    simp only [eta, map_smul, map_sub, HolderSpace.smul_apply, HolderSpace.sub_apply, smul_eq_mul,
      hconst, hexp, zero_sub, mul_neg]
    have hCne : C ≠ 0 := hC.ne'
    field_simp
  have heta_init : ∀ x, eta (slabMk x (initTime hT)) = 0 := by
    intro x
    simp only [eta, ParabolicC2HolderSpace.smul_apply, ParabolicC2HolderSpace.sub_apply,
      smul_eq_mul, const_apply, expTimeParabolic_apply, slabTimeVal_slabMk, initTime_val,
      mul_zero, Real.exp_zero, sub_self]
  have hxi0_le : ∀ p, xi 0 p ≤ eta p := fun p ↦ by
    have hsub := heatOp_nonpos_le_zero hα₁.le (w := xi 0 - eta)
      (fun q ↦ by
        rw [map_sub, HolderSpace.sub_apply, hxi_pde 0 q, heta_pde q]
        have hgn : ‖gradVec (v 0) q‖ ≤ G0 := le_gradSupNorm (v 0) q
        have hsq : ‖gradVec (v 0) q‖ ^ 2 ≤ G0 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hgn 2
        have hexp_pos : 0 ≤ 1 / 2 * Real.exp (-C * slabTimeVal q) := by positivity
        nlinarith only [hsq, hexp_pos])
      (fun x ↦ by
        rw [ParabolicC2HolderSpace.sub_apply]
        have hxz : xi 0 (slabMk x (initTime hT)) = 0 := by
          rw [spatialTrace_eval, hxi_init 0]; simp
        rw [hxz, heta_init x, sub_zero])
      p
    rw [ParabolicC2HolderSpace.sub_apply] at hsub
    linarith only [hsub]
  have heta_bound : ∀ p, eta p ≤ G0 ^ 2 / (2 * C) := by
    intro p
    simp only [eta, ParabolicC2HolderSpace.smul_apply, ParabolicC2HolderSpace.sub_apply,
      smul_eq_mul, const_apply, expTimeParabolic_apply]
    have hcoeff : 0 ≤ G0 ^ 2 / (2 * C) := by positivity
    nlinarith [(Real.exp_pos (-C * slabTimeVal p)).le]
  -- Conclude for `k ≥ 1`, writing `k = m + 1`
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one]
  refine spatialSupNorm_le fun p ↦ ?_
  have hpsi_bd : psi (m + 1) p ≤ (1 / 4 : ℝ) ^ (m + 1) * (G0 ^ 2 / (2 * C)) := by
    have h1 : psi (m + 1) p ≤ (1 / 4 : ℝ) * xi m p := by
      linarith [hstep m p, hxi_nonneg (m + 1) p]
    have h2 : xi m p ≤ (1 / 4 : ℝ) ^ m * xi 0 p := hxi_decay m p
    have h3 : xi 0 p ≤ G0 ^ 2 / (2 * C) := (hxi0_le p).trans (heta_bound p)
    calc psi (m + 1) p ≤ 1 / 4 * xi m p := h1
      _ ≤ 1 / 4 * ((1 / 4 : ℝ) ^ m * xi 0 p) := by gcongr
      _ ≤ 1 / 4 * ((1 / 4 : ℝ) ^ m * (G0 ^ 2 / (2 * C))) := by gcongr
      _ = (1 / 4 : ℝ) ^ (m + 1) * (G0 ^ 2 / (2 * C)) := by rw [pow_succ']; ring
  have hexp_t : Real.exp (C * slabTimeVal p) ≤ Real.exp (C * T) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [← slabMk_slabSpace_slabTime p, slabTimeVal_slabMk]
    exact (slabTime p).2.2
  have hphi_bd : phi (m + 1) p = Real.exp (C * slabTimeVal p) * psi (m + 1) p := by
    simp only [psi, ContinuousLinearMap.compParabolicC2Holder₂_apply,
      ContinuousLinearMap.mul_apply', expTimeParabolic_apply]
    rw [← mul_assoc, ← Real.exp_add]
    simp
  have hvsq : ‖v (m + 1) p‖ ^ 2 ≤
      (Real.exp (C * T) / C) * G0 ^ 2 * ((1 / 2 : ℝ) ^ (m + 1)) ^ 2 := by
    have hv2 : ‖v (m + 1) p‖ ^ 2 = 2 * phi (m + 1) p := by
      rw [show phi (m + 1) p = 1 / 2 * (v (m + 1) p) ^ 2 from errEnergy_apply hα₁.le _ p]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hv2, hphi_bd]
    have h1 : Real.exp (C * slabTimeVal p) * psi (m + 1) p ≤
        Real.exp (C * T) * ((1 / 4 : ℝ) ^ (m + 1) * (G0 ^ 2 / (2 * C))) :=
      mul_le_mul hexp_t hpsi_bd (hpsi_nonneg (m + 1) p) (Real.exp_pos _).le
    have hpow4 : ((1 / 2 : ℝ) ^ (m + 1)) ^ 2 = (1 / 4 : ℝ) ^ (m + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hpow4]
    refine (mul_le_mul_of_nonneg_left h1 zero_le_two).trans_eq ?_
    have hCne : C ≠ 0 := hC.ne'
    field_simp
  have hsq : ‖v (m + 1) p‖ ^ 2 ≤ (C_T * G0 * (1 / 2 : ℝ) ^ (m + 1)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos (Real.exp_pos _) hC).le]
    exact hvsq
  have hG0 : 0 ≤ G0 := gradSupNorm_nonneg _
  have hroot := le_of_sq_le_sq hsq (by positivity)
  have hpow2 : (1 / 2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  dsimp only [v, seq, G0] at hroot
  rw [newtonSeq_zero, hpow2] at hroot
  exact hroot

/-- Convenient specialization of Theorem 3.1 to a `ModifiedHam` Hamiltonian. -/
theorem theorem_3_1_of_modifiedHam
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : ModifiedHam H)
    {g : InitSpace n α} {u : XT n hT α} (hu : IsClassicalHJBSol H g u)
    {u₀ : XT n hT α} (hu₀ : IsAdmissibleInit g u₀) :
    ∃ C_T : ℝ, 0 < C_T ∧ ∀ k : ℕ, 1 ≤ k →
      spatialSupNorm (newtonSeq hα₀ hα₁ hH.toAssumpA2 g u₀ k - u) ≤
        C_T * gradSupNorm (u₀ - u) * (2 : ℝ) ^ (-(k : ℤ)) := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := hH.gradP_C1_bound
  obtain ⟨C_T, hCT, hconv⟩ := theorem_3_1_global_Linfty_convergence hT hM₁0
  exact ⟨C_T, hCT, fun k hk ↦
    hconv hα₀ hα₁ hH.toAssumpA2 (fun x p ↦ (hM₁ x p).1) hu hu₀ k hk⟩

end Papers.arxiv_2611_15678
