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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Quadratic Convergence of Newton's Method (Theorem 3.2)

This file formalizes Section 3.2 (`\ref{thm:main2}` in `GGKTZ_revised.tex:868-1002`):
starting from an
admissible guess `u^0 ∈ X_T` sufficiently close to `u` in `X_T`, the Newton iterates converge
quadratically in `X_T`:
`‖u^{k+1} - u‖_{X_T} ≤ C_* ‖u^k - u‖_{X_T}^2` and
`‖u^k - u‖_{X_T} ≤ C_*⁻¹ (C_* δ)^{2^k}` for all `k ≥ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_15678

open Set Metric TauCeti ParabolicSpaceTime ParabolicC2HolderSpace ContinuousLinearMap
open scoped NNReal BoundedContinuousFunction InnerProductSpace

/-- Integral Taylor remainder in `ℝⁿ`: for `f ∈ C²(ℝⁿ)`,
`f (p₀ + w) - f p₀ - fderiv ℝ f p₀ w =`
`∫ s in 0..1, (1 - s) * fderiv ℝ (fderiv ℝ f) (p₀ + s•w) w w`. -/
theorem taylor_remainder_integral {n : ℕ} {f : Euc n → ℝ} (hf : ContDiff ℝ 2 f)
    (p₀ w : Euc n) :
    f (p₀ + w) - f p₀ - fderiv ℝ f p₀ w =
      ∫ s in (0 : ℝ)..1, (1 - s) * fderiv ℝ (fderiv ℝ f) (p₀ + s • w) w w := by
  have hfd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hf_da : Differentiable ℝ f := hf.differentiable (by positivity)
  have hfd_da : Differentiable ℝ (fderiv ℝ f) := hfd1.differentiable (by positivity)
  let line : ℝ → Euc n := fun s ↦ p₀ + s • w
  have hline_da : ∀ s : ℝ, HasDerivAt line w s := fun s ↦ by
    refine ((hasDerivAt_const s p₀).fun_add ((hasDerivAt_id s).smul_const w)).congr_deriv ?_
    simp
  have hg_da : ∀ s : ℝ, HasDerivAt (fun τ ↦ f (line τ)) (fderiv ℝ f (line s) w) s := fun s ↦
    (hf_da (line s)).hasFDerivAt.comp_hasDerivAt s (hline_da s)
  have hgp_da : ∀ s : ℝ,
      HasDerivAt (fun τ ↦ fderiv ℝ f (line τ) w) (fderiv ℝ (fderiv ℝ f) (line s) w w) s :=
    fun s ↦ by
      have h1 : HasFDerivAt (fun q ↦ fderiv ℝ f q w)
          ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ f) (line s))) (line s) :=
        (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (line s)
          (hfd_da (line s)).hasFDerivAt
      refine (h1.comp_hasDerivAt s (hline_da s)).congr_deriv ?_
      simp
  let F : ℝ → ℝ := fun s ↦ (1 - s) * fderiv ℝ f (line s) w + f (line s)
  have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - s) * fderiv ℝ (fderiv ℝ f) (line s) w w) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) s := by
      refine ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).congr_deriv ?_
      simp
    have hmul := h1.mul (hgp_da s)
    have hadd := hmul.add (hg_da s)
    refine hadd.congr_deriv ?_
    ring
  have hcont : Continuous fun s : ℝ ↦ (1 - s) * fderiv ℝ (fderiv ℝ f) (line s) w w := by
    refine (continuous_const.sub continuous_id).mul ?_
    have h2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hfd1.continuous_fderiv (by positivity)
    exact Continuous.clm_apply (Continuous.clm_apply (h2.comp (continuous_const.add
      (continuous_id.smul continuous_const))) continuous_const) continuous_const
  have hint :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable 0 1)
  rw [hint]
  simp only [F, line, sub_self, zero_mul, zero_add, one_smul, sub_zero, one_mul, zero_smul,
    add_zero]
  ring

/-- Local `Q^k` remainder from Eq. (3.5) (`GGKTZ_revised.tex:921`) as a parabolic Hölder
function, with
quadratic norm bound `‖Q^k‖ ≤ C_Q * ‖u^k - u‖^2` whenever `‖u^k - u‖ ≤ 1`. -/
private theorem exists_quadratic_remainder_bound
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H)
    {g : InitSpace n α} {u : XT n hT α} (_hu : IsClassicalHJBSol H g u) :
    ∃ (C_Q C_b : ℝ), 0 ≤ C_Q ∧ 0 ≤ C_b ∧
      ∀ (u_k : XT n hT α), ‖u_k - u‖ ≤ 1 →
        (∀ i : Fin n, ‖newtonDrift hα₁.le hH u_k i‖ ≤ C_b) ∧
        ∃ Q_k : HolderSpace α (Slab n T) ℝ,
          (∀ p : Slab n T, Q_k p = H (slabSpace p) (gradVec u p) -
            H (slabSpace p) (gradVec u_k p) -
            ⟪gradP H (slabSpace p) (gradVec u_k p), gradVec u p - gradVec u_k p⟫_ℝ) ∧
          ‖Q_k‖ ≤ C_Q * ‖u_k - u‖ ^ 2 := by
  let R : ℝ := ‖spatialFDerivL u‖ + 1
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨C_R, hCR0, hCR⟩ := hH.local_C1_bound (R + 1) (by linarith)
  have hCR_closed : ∀ x ξ : Euc n, ‖ξ‖ ≤ R →
      ‖gradP H x ξ‖ ≤ C_R ∧
      ‖fderiv ℝ (Function.uncurry (gradP H)) (x, ξ)‖ ≤ C_R ∧
      ‖hessPP H x ξ‖ ≤ C_R ∧
      ‖fderiv ℝ (Function.uncurry (hessPP H)) (x, ξ)‖ ≤ C_R := by
    intro x ξ hξ
    have h := hCR x ξ (by linarith)
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hgradP_diff : Differentiable ℝ (Function.uncurry (gradP H)) :=
    (contDiff_gradP (k := 3) (by norm_num) hH.smooth).differentiable (by positivity)
  have hhessPP_diff : Differentiable ℝ (Function.uncurry (hessPP H)) :=
    (contDiff_hessPP (k := 3) (by norm_num) hH.smooth).differentiable (by positivity)
  have hhess_lip := lipschitz_of_C1_bound (hessPP H) R C_R hhessPP_diff
    (fun x ξ hξ ↦ (hCR_closed x ξ hξ).2.2.2)
  have hgradP_lip := lipschitz_of_C1_bound (gradP H) R C_R hgradP_diff
    (fun x ξ hξ ↦ (hCR_closed x ξ hξ).2.1)
  let C_g : ℝ := ‖gradVecHolderL (n := n) (T := T) (hT := hT) hα₁.le‖
  have hCg0 : 0 ≤ C_g := norm_nonneg _
  let K_b : ℝ := max (2 * C_R) (C_R * (1 + C_g * (‖u‖ + 1)))
  have hKb0 : 0 ≤ K_b := le_max_of_le_left (by positivity)
  let C_b : ℝ := C_R + K_b
  let L_Q : ℝ := C_R * (1 + C_g * (2 * ‖u‖ + 1)) + 2 * C_R * C_g
  let C_Q : ℝ := C_R + max (2 * C_R) L_Q
  refine ⟨C_Q, C_b, by positivity, by positivity, fun u_k hw_le ↦ ?_⟩
  let w : XT n hT α := u - u_k
  have hw_norm : ‖w‖ = ‖u_k - u‖ := by rw [← norm_neg (u_k - u)]; simp [w]
  have hw1 : ‖w‖ ≤ 1 := by rw [hw_norm]; exact hw_le
  have hu_k_norm : ‖u_k‖ ≤ ‖u‖ + 1 := by
    have h1 := norm_sub_le u w
    have h2 : u - w = u_k := by dsimp only [w]; exact sub_sub_cancel u u_k
    rw [h2] at h1
    linarith only [h1, hw1]
  have hgu_bdd : ∀ p : Slab n T, ‖gradVec u p‖ ≤ ‖spatialFDerivL u‖ := fun p ↦ by
    rw [norm_gradVec_eq]
    exact (spatialFDerivL u).norm_coe_le_norm p
  have hgw_bdd : ∀ p : Slab n T, ‖gradVec w p‖ ≤ ‖w‖ := fun p ↦ by
    rw [norm_gradVec_eq]
    exact ((spatialFDerivL w).norm_coe_le_norm p).trans (by
      have := w.norm_eq
      linarith [norm_nonneg (valueL w), norm_nonneg (spatialSecondFDerivL w),
        norm_nonneg (timeDerivL w)])
  have hguk_bdd : ∀ p : Slab n T, ‖gradVec u_k p‖ ≤ R := fun p ↦ by
    calc ‖gradVec u_k p‖ = ‖gradVec u p - gradVec w p‖ := by simp [w]
      _ ≤ ‖gradVec u p‖ + ‖gradVec w p‖ := norm_sub_le _ _
      _ ≤ ‖spatialFDerivL u‖ + ‖w‖ := add_le_add (hgu_bdd p) (hgw_bdd p)
      _ ≤ ‖spatialFDerivL u‖ + 1 := by gcongr
  have hgam_bdd : ∀ (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ p : Slab n T,
      ‖gradVec u_k p + s • gradVec w p‖ ≤ R := fun s hs p ↦ by
    have heq : gradVec u_k p + s • gradVec w p = gradVec u p - (1 - s) • gradVec w p := by
      have : gradVec w p = gradVec u p - gradVec u_k p := by simp [w]
      rw [this]
      module
    rw [heq]
    have h1s : |1 - s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    calc ‖gradVec u p - (1 - s) • gradVec w p‖
        ≤ ‖gradVec u p‖ + ‖(1 - s) • gradVec w p‖ := norm_sub_le _ _
      _ = ‖gradVec u p‖ + |1 - s| * ‖gradVec w p‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖spatialFDerivL u‖ + 1 * ‖w‖ := add_le_add (hgu_bdd p)
          (mul_le_mul h1s (hgw_bdd p) (norm_nonneg _) zero_le_one)
      _ ≤ ‖spatialFDerivL u‖ + 1 := by linarith
  have hgrad_hol : ∀ (z : XT n hT α) (p q : Slab n T),
      ‖gradVec z p - gradVec z q‖ ≤ C_g * ‖z‖ * dist p q ^ (α : ℝ) := fun z p q ↦ by
    have hz := (gradVecHolderL hα₁.le z).holderWith.dist_le p q
    rw [dist_eq_norm, gradVecHolderL_apply, gradVecHolderL_apply] at hz
    have hnn : (nnHolderNorm α ((gradVecHolderL hα₁.le z : _ → _)) : ℝ) ≤ C_g * ‖z‖ := by
      calc (nnHolderNorm α ((gradVecHolderL hα₁.le z : _ → _)) : ℝ)
          ≤ ‖gradVecHolderL hα₁.le z‖ := by
            rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
            exact le_add_of_nonneg_left (norm_nonneg _)
        _ ≤ C_g * ‖z‖ := (gradVecHolderL hα₁.le).le_opNorm z
    exact hz.trans (mul_le_mul_of_nonneg_right hnn (Real.rpow_nonneg dist_nonneg _))
  have hdrift : ∀ i : Fin n, ‖newtonDrift hα₁.le hH u_k i‖ ≤ C_b := fun i ↦ by
    let K_b_nn : ℝ≥0 := ⟨K_b, hKb0⟩
    refine HolderSpace.norm_le_of_norm_le_of_holderWith hCR0 (fun p ↦ ?_)
      (holderWith_of_norm_le (C := K_b_nn) (r := α) fun p q ↦ ?_)
    · rw [newtonDrift_apply]
      calc |gradP H (slabSpace p) (gradVec u_k p) i|
          ≤ ‖gradP H (slabSpace p) (gradVec u_k p)‖ := by
            simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (gradP H (slabSpace p) (gradVec u_k p)) i
        _ ≤ C_R := (hCR_closed _ _ (hguk_bdd p)).1
    · rw [newtonDrift_apply, newtonDrift_apply]
      by_cases hpq : dist p q ≤ 1
      · have hx : ‖slabSpace p - slabSpace q‖ ≤ dist p q ^ (α : ℝ) := by
          have hdx : ‖slabSpace p - slabSpace q‖ ≤ dist p q := by
            simpa [dist_eq_norm] using dist_slabSpace_le p q
          by_cases h0 : dist p q = 0
          · have hzero : ‖slabSpace p - slabSpace q‖ = 0 :=
              le_antisymm (hdx.trans_eq h0) (norm_nonneg _)
            rw [hzero]
            exact Real.rpow_nonneg dist_nonneg _
          · have hpos : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
            calc ‖slabSpace p - slabSpace q‖ ≤ dist p q := hdx
              _ = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ dist p q ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hpq hα₁.le
        have hcomp :
            ‖gradP H (slabSpace p) (gradVec u_k p) i -
                gradP H (slabSpace q) (gradVec u_k q) i‖ ≤
              ‖gradP H (slabSpace p) (gradVec u_k p) -
                gradP H (slabSpace q) (gradVec u_k q)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
            (gradP H (slabSpace p) (gradVec u_k p) - gradP H (slabSpace q) (gradVec u_k q)) i
        have hlip := hgradP_lip (slabSpace p) (slabSpace q) _ _ (hguk_bdd p) (hguk_bdd q)
        have hgk := hgrad_hol u_k p q
        calc ‖gradP H (slabSpace p) (gradVec u_k p) i -
              gradP H (slabSpace q) (gradVec u_k q) i‖
            ≤ ‖gradP H (slabSpace p) (gradVec u_k p) -
                gradP H (slabSpace q) (gradVec u_k q)‖ := hcomp
          _ ≤ max C_R 0 * (‖slabSpace p - slabSpace q‖ + ‖gradVec u_k p - gradVec u_k q‖) := hlip
          _ = C_R * (‖slabSpace p - slabSpace q‖ + ‖gradVec u_k p - gradVec u_k q‖) := by
              rw [max_eq_left hCR0]
          _ ≤ C_R * (dist p q ^ (α : ℝ) + C_g * ‖u_k‖ * dist p q ^ (α : ℝ)) := by gcongr
          _ ≤ C_R * (dist p q ^ (α : ℝ) + C_g * (‖u‖ + 1) * dist p q ^ (α : ℝ)) := by gcongr
          _ = C_R * (1 + C_g * (‖u‖ + 1)) * dist p q ^ (α : ℝ) := by ring
          _ ≤ (K_b_nn : ℝ) * dist p q ^ (α : ℝ) := by
              gcongr; exact le_max_right _ _
      · have hgt : (1 : ℝ) ≤ dist p q := (not_le.mp hpq).le
        have hrpow : (1 : ℝ) ≤ dist p q ^ (α : ℝ) := Real.one_le_rpow hgt α.2
        have hp' : ‖gradP H (slabSpace p) (gradVec u_k p) i‖ ≤ C_R := by
          simpa [Real.norm_eq_abs] using
            (PiLp.norm_apply_le (gradP H (slabSpace p) (gradVec u_k p)) i).trans
              (hCR_closed _ _ (hguk_bdd p)).1
        have hq' : ‖gradP H (slabSpace q) (gradVec u_k q) i‖ ≤ C_R := by
          simpa [Real.norm_eq_abs] using
            (PiLp.norm_apply_le (gradP H (slabSpace q) (gradVec u_k q)) i).trans
              (hCR_closed _ _ (hguk_bdd q)).1
        calc ‖gradP H (slabSpace p) (gradVec u_k p) i -
              gradP H (slabSpace q) (gradVec u_k q) i‖
            ≤ ‖gradP H (slabSpace p) (gradVec u_k p) i‖ +
                ‖gradP H (slabSpace q) (gradVec u_k q) i‖ := norm_sub_le _ _
          _ ≤ C_R + C_R := add_le_add hp' hq'
          _ = (2 * C_R) * 1 := by ring
          _ ≤ (2 * C_R) * dist p q ^ (α : ℝ) := by gcongr
          _ ≤ (K_b_nn : ℝ) * dist p q ^ (α : ℝ) := by gcongr; exact le_max_left _ _
  refine ⟨hdrift, ?_⟩
  let qFun : Slab n T → ℝ := fun p ↦
    H (slabSpace p) (gradVec u p) - H (slabSpace p) (gradVec u_k p) -
      ⟪gradP H (slabSpace p) (gradVec u_k p), gradVec u p - gradVec u_k p⟫_ℝ
  have hq_taylor : ∀ p : Slab n T,
      qFun p = ∫ s in (0 : ℝ)..1,
        (1 - s) * hessPP H (slabSpace p) (gradVec u_k p + s • gradVec w p)
          (gradVec w p) (gradVec w p) := fun p ↦ by
    have hC2 : ContDiff ℝ 2 (H (slabSpace p)) :=
      (hH.smooth.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
    have ht := taylor_remainder_integral hC2 (gradVec u_k p) (gradVec w p)
    have hsum : gradVec u_k p + gradVec w p = gradVec u p := by simp [w]
    rw [hsum, ← inner_gradP] at ht
    simpa [qFun, hessPP_def, w] using ht
  have hq_sup : ∀ p : Slab n T, |qFun p| ≤ C_R * ‖w‖ ^ 2 := fun p ↦ by
    rw [hq_taylor p]
    have hint_bd : ∀ s ∈ uIcc (0 : ℝ) 1,
        ‖(1 - s) * hessPP H (slabSpace p) (gradVec u_k p + s • gradVec w p)
          (gradVec w p) (gradVec w p)‖ ≤ C_R * ‖w‖ ^ 2 := fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      have h1s : |1 - s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hA := (hCR_closed (slabSpace p) _ (hgam_bdd s hs p)).2.2.1
      have h2 := (hessPP H (slabSpace p) (gradVec u_k p + s • gradVec w p)).le_opNorm₂
        (gradVec w p) (gradVec w p)
      rw [Real.norm_eq_abs, abs_mul]
      calc |1 - s| * |hessPP H (slabSpace p) (gradVec u_k p + s • gradVec w p)
              (gradVec w p) (gradVec w p)|
          ≤ 1 * (C_R * ‖gradVec w p‖ * ‖gradVec w p‖) := by
            refine mul_le_mul h1s ?_ (abs_nonneg _) zero_le_one
            refine (h2.trans ?_)
            gcongr
        _ ≤ C_R * ‖w‖ * ‖w‖ := by
            rw [one_mul]
            have hgw := hgw_bdd p
            gcongr
        _ = C_R * ‖w‖ ^ 2 := by ring
    simpa [Real.norm_eq_abs, abs_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s hs ↦ hint_bd s (Set.uIoc_subset_uIcc hs))
  let K_Q_nn : ℝ≥0 := ⟨max (2 * C_R) L_Q * ‖w‖ ^ 2, mul_nonneg (le_max_of_le_left (by positivity))
    (sq_nonneg _)⟩
  have hq_hol : HolderWith K_Q_nn α qFun := by
    refine holderWith_of_norm_le fun p q ↦ ?_
    by_cases hpq : dist p q ≤ 1
    · have hx : ‖slabSpace p - slabSpace q‖ ≤ dist p q ^ (α : ℝ) := by
        have hdx : ‖slabSpace p - slabSpace q‖ ≤ dist p q := by
          simpa [dist_eq_norm] using dist_slabSpace_le p q
        by_cases h0 : dist p q = 0
        · have hzero : ‖slabSpace p - slabSpace q‖ = 0 :=
            le_antisymm (hdx.trans_eq h0) (norm_nonneg _)
          rw [hzero]
          exact Real.rpow_nonneg dist_nonneg _
        · have hpos : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
          calc ‖slabSpace p - slabSpace q‖ ≤ dist p q := hdx
            _ = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ dist p q ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hpq hα₁.le
      rw [hq_taylor p, hq_taylor q]
      let Ip : ℝ → ℝ := fun s ↦ (1 - s) * hessPP H (slabSpace p)
        (gradVec u_k p + s • gradVec w p) (gradVec w p) (gradVec w p)
      let Iq : ℝ → ℝ := fun s ↦ (1 - s) * hessPP H (slabSpace q)
        (gradVec u_k q + s • gradVec w q) (gradVec w q) (gradVec w q)
      have hcont_I : ∀ r : Slab n T, Continuous fun s : ℝ ↦
          (1 - s) * hessPP H (slabSpace r) (gradVec u_k r + s • gradVec w r)
            (gradVec w r) (gradVec w r) := fun r ↦ by
        refine (continuous_const.sub continuous_id).mul ?_
        have hhc : Continuous (Function.uncurry (hessPP H)) :=
          (contDiff_hessPP (k := 3) (by norm_num) hH.smooth).continuous
        have harg : Continuous fun s : ℝ ↦
            ((slabSpace r), gradVec u_k r + s • gradVec w r) :=
          continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
        exact Continuous.clm_apply (Continuous.clm_apply (hhc.comp harg) continuous_const)
          continuous_const
      rw [← intervalIntegral.integral_sub ((hcont_I p).intervalIntegrable 0 1)
        ((hcont_I q).intervalIntegrable 0 1)]
      have hint_diff : ∀ s ∈ uIcc (0 : ℝ) 1,
          ‖Ip s - Iq s‖ ≤ L_Q * ‖w‖ ^ 2 * dist p q ^ (α : ℝ) := fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs
        have h1s : |1 - s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
        let Ap := hessPP H (slabSpace p) (gradVec u_k p + s • gradVec w p)
        let Aq := hessPP H (slabSpace q) (gradVec u_k q + s • gradVec w q)
        have hsplit : Ip s - Iq s = (1 - s) * ((Ap - Aq) (gradVec w p) (gradVec w p) +
            Aq (gradVec w p - gradVec w q) (gradVec w p) +
            Aq (gradVec w q) (gradVec w p - gradVec w q)) := by
          have h0 : (Ap - Aq) (gradVec w p) (gradVec w p) =
              Ap (gradVec w p) (gradVec w p) - Aq (gradVec w p) (gradVec w p) := rfl
          have h1 : Aq (gradVec w p) (gradVec w p) - Aq (gradVec w q) (gradVec w q) =
              Aq (gradVec w p - gradVec w q) (gradVec w p) +
                Aq (gradVec w q) (gradVec w p - gradVec w q) := by
            simp only [map_sub, _root_.sub_apply]
            ring
          have Ip_eq : Ip s = (1 - s) * Ap (gradVec w p) (gradVec w p) := rfl
          have Iq_eq : Iq s = (1 - s) * Aq (gradVec w q) (gradVec w q) := rfl
          calc Ip s - Iq s =
              (1 - s) * (Ap (gradVec w p) (gradVec w p) - Aq (gradVec w q) (gradVec w q)) := by
                rw [Ip_eq, Iq_eq]; ring
            _ = (1 - s) * ((Ap (gradVec w p) (gradVec w p) - Aq (gradVec w p) (gradVec w p)) +
                  (Aq (gradVec w p) (gradVec w p) - Aq (gradVec w q) (gradVec w q))) := by ring
            _ = (1 - s) * ((Ap - Aq) (gradVec w p) (gradVec w p) +
                  Aq (gradVec w p - gradVec w q) (gradVec w p) +
                  Aq (gradVec w q) (gradVec w p - gradVec w q)) := by
                rw [← h0, h1]; ring
        have hAq : ‖Aq‖ ≤ C_R := (hCR_closed (slabSpace q) _ (hgam_bdd s hs q)).2.2.1
        have hgam_diff : ‖(gradVec u_k p + s • gradVec w p) -
            (gradVec u_k q + s • gradVec w q)‖ ≤
            C_g * (2 * ‖u‖ + 1) * dist p q ^ (α : ℝ) := by
          have heq : (gradVec u_k p + s • gradVec w p) - (gradVec u_k q + s • gradVec w q) =
              (1 - s) • (gradVec u_k p - gradVec u_k q) + s • (gradVec u p - gradVec u q) := by
            have hwp : gradVec w p = gradVec u p - gradVec u_k p := by simp [w]
            have hwq : gradVec w q = gradVec u q - gradVec u_k q := by simp [w]
            rw [hwp, hwq]
            module
          rw [heq]
          have hs0 : 0 ≤ s := hs.1
          have hs1 : s ≤ 1 := hs.2
          have hgk := hgrad_hol u_k p q
          have hgu := hgrad_hol u p q
          calc ‖(1 - s) • (gradVec u_k p - gradVec u_k q) + s • (gradVec u p - gradVec u q)‖
              ≤ ‖(1 - s) • (gradVec u_k p - gradVec u_k q)‖ +
                  ‖s • (gradVec u p - gradVec u q)‖ := norm_add_le _ _
            _ = |1 - s| * ‖gradVec u_k p - gradVec u_k q‖ +
                  |s| * ‖gradVec u p - gradVec u q‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ 1 * (C_g * ‖u_k‖ * dist p q ^ (α : ℝ)) +
                  1 * (C_g * ‖u‖ * dist p q ^ (α : ℝ)) := by
                have hsa : |s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
                gcongr
            _ ≤ 1 * (C_g * (‖u‖ + 1) * dist p q ^ (α : ℝ)) +
                  1 * (C_g * ‖u‖ * dist p q ^ (α : ℝ)) := by gcongr
            _ = C_g * (2 * ‖u‖ + 1) * dist p q ^ (α : ℝ) := by ring
        have hApq : ‖Ap - Aq‖ ≤ C_R * (1 + C_g * (2 * ‖u‖ + 1)) * dist p q ^ (α : ℝ) := by
          have hlip := hhess_lip (slabSpace p) (slabSpace q) _ _ (hgam_bdd s hs p) (hgam_bdd s hs q)
          rw [max_eq_left hCR0] at hlip
          calc ‖Ap - Aq‖
              ≤ C_R * (‖slabSpace p - slabSpace q‖ +
                  ‖(gradVec u_k p + s • gradVec w p) - (gradVec u_k q + s • gradVec w q)‖) := hlip
            _ ≤ C_R * (dist p q ^ (α : ℝ) + C_g * (2 * ‖u‖ + 1) * dist p q ^ (α : ℝ)) := by
                gcongr
            _ = C_R * (1 + C_g * (2 * ‖u‖ + 1)) * dist p q ^ (α : ℝ) := by ring
        have hgw_hol := hgrad_hol w p q
        have hT1 : |(Ap - Aq) (gradVec w p) (gradVec w p)| ≤
            C_R * (1 + C_g * (2 * ‖u‖ + 1)) * ‖w‖ ^ 2 * dist p q ^ (α : ℝ) := by
          have h1 : |(Ap - Aq) (gradVec w p) (gradVec w p)| ≤
              ‖Ap - Aq‖ * ‖gradVec w p‖ * ‖gradVec w p‖ := by
            simpa [Real.norm_eq_abs] using (Ap - Aq).le_opNorm₂ (gradVec w p) (gradVec w p)
          have hgp := hgw_bdd p
          calc |(Ap - Aq) (gradVec w p) (gradVec w p)|
              ≤ ‖Ap - Aq‖ * ‖gradVec w p‖ * ‖gradVec w p‖ := h1
            _ ≤ (C_R * (1 + C_g * (2 * ‖u‖ + 1)) * dist p q ^ (α : ℝ)) * ‖w‖ * ‖w‖ := by gcongr
            _ = C_R * (1 + C_g * (2 * ‖u‖ + 1)) * ‖w‖ ^ 2 * dist p q ^ (α : ℝ) := by ring
        have hT2 : |Aq (gradVec w p - gradVec w q) (gradVec w p)| ≤
            C_R * C_g * ‖w‖ ^ 2 * dist p q ^ (α : ℝ) := by
          have h1 : |Aq (gradVec w p - gradVec w q) (gradVec w p)| ≤
              ‖Aq‖ * ‖gradVec w p - gradVec w q‖ * ‖gradVec w p‖ := by
            simpa [Real.norm_eq_abs] using Aq.le_opNorm₂ (gradVec w p - gradVec w q) (gradVec w p)
          have hgp := hgw_bdd p
          calc |Aq (gradVec w p - gradVec w q) (gradVec w p)|
              ≤ ‖Aq‖ * ‖gradVec w p - gradVec w q‖ * ‖gradVec w p‖ := h1
            _ ≤ C_R * (C_g * ‖w‖ * dist p q ^ (α : ℝ)) * ‖w‖ := by gcongr
            _ = C_R * C_g * ‖w‖ ^ 2 * dist p q ^ (α : ℝ) := by ring
        have hT3 : |Aq (gradVec w q) (gradVec w p - gradVec w q)| ≤
            C_R * C_g * ‖w‖ ^ 2 * dist p q ^ (α : ℝ) := by
          have h1 : |Aq (gradVec w q) (gradVec w p - gradVec w q)| ≤
              ‖Aq‖ * ‖gradVec w q‖ * ‖gradVec w p - gradVec w q‖ := by
            simpa [Real.norm_eq_abs] using Aq.le_opNorm₂ (gradVec w q) (gradVec w p - gradVec w q)
          have hgq := hgw_bdd q
          calc |Aq (gradVec w q) (gradVec w p - gradVec w q)|
              ≤ ‖Aq‖ * ‖gradVec w q‖ * ‖gradVec w p - gradVec w q‖ := h1
            _ ≤ C_R * ‖w‖ * (C_g * ‖w‖ * dist p q ^ (α : ℝ)) := by gcongr
            _ = C_R * C_g * ‖w‖ ^ 2 * dist p q ^ (α : ℝ) := by ring
        rw [hsplit, Real.norm_eq_abs, abs_mul]
        calc |1 - s| * |(Ap - Aq) (gradVec w p) (gradVec w p) +
              Aq (gradVec w p - gradVec w q) (gradVec w p) +
              Aq (gradVec w q) (gradVec w p - gradVec w q)|
            ≤ 1 * (|(Ap - Aq) (gradVec w p) (gradVec w p)| +
                |Aq (gradVec w p - gradVec w q) (gradVec w p)| +
                |Aq (gradVec w q) (gradVec w p - gradVec w q)|) := by
              refine mul_le_mul h1s ?_ (abs_nonneg _) zero_le_one
              linarith [abs_add_le ((Ap - Aq) (gradVec w p) (gradVec w p) +
                  Aq (gradVec w p - gradVec w q) (gradVec w p))
                  (Aq (gradVec w q) (gradVec w p - gradVec w q)),
                abs_add_le ((Ap - Aq) (gradVec w p) (gradVec w p))
                  (Aq (gradVec w p - gradVec w q) (gradVec w p))]
          _ ≤ (C_R * (1 + C_g * (2 * ‖u‖ + 1)) * ‖w‖ ^ 2 * dist p q ^ (α : ℝ)) +
                (C_R * C_g * ‖w‖ ^ 2 * dist p q ^ (α : ℝ)) +
                (C_R * C_g * ‖w‖ ^ 2 * dist p q ^ (α : ℝ)) := by linarith
          _ = L_Q * ‖w‖ ^ 2 * dist p q ^ (α : ℝ) := by dsimp [L_Q]; ring
      have hbm := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s hs ↦ hint_diff s (Set.uIoc_subset_uIcc hs))
      simp only [sub_zero, abs_one, mul_one] at hbm
      calc ‖∫ s in (0 : ℝ)..1, (Ip s - Iq s)‖
          ≤ L_Q * ‖w‖ ^ 2 * dist p q ^ (α : ℝ) := hbm
        _ ≤ (K_Q_nn : ℝ) * dist p q ^ (α : ℝ) := by
            rw [show (K_Q_nn : ℝ) = max (2 * C_R) L_Q * ‖w‖ ^ 2 from rfl]
            gcongr
            exact le_max_right _ _
    · have hgt : (1 : ℝ) ≤ dist p q := (not_le.mp hpq).le
      have hrpow : (1 : ℝ) ≤ dist p q ^ (α : ℝ) := Real.one_le_rpow hgt α.2
      calc ‖qFun p - qFun q‖ ≤ ‖qFun p‖ + ‖qFun q‖ := norm_sub_le _ _
        _ ≤ C_R * ‖w‖ ^ 2 + C_R * ‖w‖ ^ 2 := by
            simpa [Real.norm_eq_abs] using add_le_add (hq_sup p) (hq_sup q)
        _ = (2 * C_R * ‖w‖ ^ 2) * 1 := by ring
        _ ≤ (2 * C_R * ‖w‖ ^ 2) * dist p q ^ (α : ℝ) := by gcongr
        _ ≤ (K_Q_nn : ℝ) * dist p q ^ (α : ℝ) := by
            rw [show (K_Q_nn : ℝ) = max (2 * C_R) L_Q * ‖w‖ ^ 2 from rfl]
            have hle : 2 * C_R * ‖w‖ ^ 2 ≤ max (2 * C_R) L_Q * ‖w‖ ^ 2 := by
              gcongr; exact le_max_left _ _
            exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg dist_nonneg _)
  let qBCF : Slab n T →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup qFun
      (hq_hol.continuous (NNReal.coe_pos.mpr hα₀)) (C_R * ‖w‖ ^ 2) hq_sup
  have hq_mem : MemHolder α (qBCF : Slab n T → ℝ) := by
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    exact hq_hol.memHolder
  let Q_k : HolderSpace α (Slab n T) ℝ :=
    HolderSpace.ofBoundedContinuousFunction qBCF hq_mem
  refine ⟨Q_k, fun p ↦ ?_, ?_⟩
  · dsimp only [Q_k]
    rw [HolderSpace.ofBoundedContinuousFunction_apply]
    dsimp only [qBCF]
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  have hQ_bd : ‖Q_k‖ ≤ C_R * ‖w‖ ^ 2 + (K_Q_nn : ℝ) := by
    refine HolderSpace.norm_le_of_norm_le_of_holderWith (K := K_Q_nn) (by positivity) ?_ ?_
    · intro p
      dsimp only [Q_k]
      rw [HolderSpace.ofBoundedContinuousFunction_apply]
      dsimp only [qBCF]
      rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      exact hq_sup p
    · intro p q
      simp only [edist_dist]
      have h1 : Q_k p = qFun p := by
        dsimp only [Q_k]
        rw [HolderSpace.ofBoundedContinuousFunction_apply]
        dsimp only [qBCF]
        rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      have h2 : Q_k q = qFun q := by
        dsimp only [Q_k]
        rw [HolderSpace.ofBoundedContinuousFunction_apply]
        dsimp only [qBCF]
        rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [h1, h2]
      simpa only [edist_dist] using hq_hol p q
  refine hQ_bd.trans ?_
  rw [← hw_norm]
  have heq : C_R * ‖w‖ ^ 2 + (K_Q_nn : ℝ) = C_Q * ‖w‖ ^ 2 := by
    rw [show (K_Q_nn : ℝ) = max (2 * C_R) L_Q * ‖w‖ ^ 2 from rfl]
    dsimp only [C_Q]
    ring
  exact heq.le

/-- **Theorem 3.2 (Local quadratic convergence)** (`\ref{thm:main2}`,
`GGKTZ_revised.tex:880-907`):
in the Banach norm on `X_T`, there exist `δ₀ > 0` and `C_* > 0` (with `δ₀ ≤ 1` and `C_* δ₀ ≤ 1/2`)
such that any admissible initial guess `u^0 ∈ X_T` with `‖u^0 - u‖ ≤ δ₀` yields quadratic error
decay `‖u^{k+1} - u‖ ≤ C_* ‖u^k - u‖^2` and `‖u^k - u‖ ≤ C_*⁻¹ (C_* ‖u^0 - u‖)^{2^k}` for all
`k ≥ 0`. -/
theorem theorem_3_2_local_quadratic_convergence
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H)
    {g : InitSpace n α} {u : XT n hT α} (hu : IsClassicalHJBSol H g u) :
    ∃ δ₀ C_star : ℝ, 0 < δ₀ ∧ 0 < C_star ∧ δ₀ ≤ 1 ∧ C_star * δ₀ ≤ 1 / 2 ∧
      ∀ {u₀ : XT n hT α} (_hu₀ : IsAdmissibleInit g u₀),
        ‖u₀ - u‖ ≤ δ₀ →
        (∀ k : ℕ,
          ‖newtonSeq hα₀ hα₁ hH g u₀ (k + 1) - u‖ ≤
            C_star * ‖newtonSeq hα₀ hα₁ hH g u₀ k - u‖ ^ 2) ∧
        (∀ k : ℕ,
          ‖newtonSeq hα₀ hα₁ hH g u₀ k - u‖ ≤
            C_star⁻¹ * (C_star * ‖u₀ - u‖) ^ (2 ^ k)) := by
  obtain ⟨C_Q, C_b, hCQ0, hCb0, hrem⟩ :=
    exists_quadratic_remainder_bound hT hα₀ hα₁ hH hu
  let K : ℝ := max 1 C_b
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨C_par, hCpar, hschauder⟩ :=
    exists_norm_le_euclideanParabolicOperatorL_of_isUniformlyParabolic (ι := Fin n) (α := α)
      hα₀ hα₁ (lam := 1) (Lam := 1) (K := K) (T_max := T) zero_lt_one hK0 hT.le
  let C_star : ℝ := max 1 (C_par * C_Q)
  have hCstar : 0 < C_star := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ₀ : ℝ := min 1 (1 / (2 * C_star))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (by positivity)
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_left _ _
  have hCstarδ : C_star * δ₀ ≤ 1 / 2 := by
    calc C_star * δ₀ ≤ C_star * (1 / (2 * C_star)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hCstar.le
      _ = 1 / 2 := by have : C_star ≠ 0 := hCstar.ne'; field_simp
  refine ⟨δ₀, C_star, hδ₀_pos, hCstar, hδ₀_le1, hCstarδ, ?_⟩
  intro u₀ hu₀ hinit
  have hstep : ∀ u_k : XT n hT α, ‖u_k - u‖ ≤ 1 →
      ‖newtonStep hα₀ hα₁ hH g u_k - u‖ ≤ C_star * ‖u_k - u‖ ^ 2 := by
    intro u_k huk1
    obtain ⟨hb_bd, Q_k, hQ_eval, hQ_norm⟩ := hrem u_k huk1
    let err : XT n hT α := newtonStep hα₀ hα₁ hH g u_k - u
    have herr_lin : linOp hα₁.le (newtonDrift hα₁.le hH u_k) err = Q_k := by
      ext p
      rw [map_sub, HolderSpace.sub_apply]
      have h1 := HolderSpace.ext_iff.mp (newtonStep_linOp hα₀ hα₁ hH g u_k) p
      rw [HolderSpace.neg_apply, newtonZeroCoeff_apply] at h1
      rw [h1, linOp_apply, hQ_eval p]
      have hsum : ∑ i : Fin n, newtonDrift hα₁.le hH u_k i p * gradVec u p i =
          ⟪gradP H (slabSpace p) (gradVec u_k p), gradVec u p⟫_ℝ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [RCLike.inner_apply, conj_trivial, mul_comm]
      have hup := hu.pde p
      rw [hsum, inner_sub_right]
      linarith
    have herr_tr : err.spatialTrace (initTime hT) = 0 := by
      simp [err, spatialTrace_sub, newtonStep_init, hu.init]
    have hnorm := hschauder hT (by linarith) (idCoeff n α)
      (fun i ↦ -(newtonDrift hα₁.le hH u_k i)) 0
      (idCoeff_isUniformlyParabolic)
      (fun i j ↦ (norm_idCoeff_le_one i j).trans (le_max_left _ _))
      (fun i ↦ by rw [norm_neg]; exact (hb_bd i).trans (le_max_right _ _))
      (by simpa using hK0) err
    rw [← linOp_eq, ← initTime_eq hT] at hnorm
    rw [herr_lin, herr_tr, norm_zero, add_zero] at hnorm
    dsimp only [err] at hnorm
    calc ‖newtonStep hα₀ hα₁ hH g u_k - u‖ ≤ C_par * ‖Q_k‖ := hnorm
      _ ≤ C_par * (C_Q * ‖u_k - u‖ ^ 2) := by gcongr
      _ = (C_par * C_Q) * ‖u_k - u‖ ^ 2 := by ring
      _ ≤ C_star * ‖u_k - u‖ ^ 2 := by
          gcongr; exact le_max_right _ _
  have hsuper : ∀ k : ℕ,
      ‖newtonSeq hα₀ hα₁ hH g u₀ k - u‖ ≤ C_star⁻¹ * (C_star * ‖u₀ - u‖) ^ (2 ^ k) := by
    intro k
    induction k with
    | zero =>
      simp only [newtonSeq_zero, pow_zero, pow_one]
      have : C_star ≠ 0 := hCstar.ne'
      field_simp
      exact le_rfl
    | succ k ih =>
      have hc0 : C_star * ‖u₀ - u‖ ≤ 1 / 2 := by
        calc C_star * ‖u₀ - u‖ ≤ C_star * δ₀ := by gcongr
          _ ≤ 1 / 2 := hCstarδ
      have hc_nonneg : 0 ≤ C_star * ‖u₀ - u‖ := by positivity
      have hpow_le : (C_star * ‖u₀ - u‖) ^ (2 ^ k) ≤ C_star * ‖u₀ - u‖ :=
        pow_le_of_le_one hc_nonneg (by linarith) (by positivity)
      have huk1 : ‖newtonSeq hα₀ hα₁ hH g u₀ k - u‖ ≤ 1 := by
        calc ‖newtonSeq hα₀ hα₁ hH g u₀ k - u‖
            ≤ C_star⁻¹ * (C_star * ‖u₀ - u‖) ^ (2 ^ k) := ih
          _ ≤ C_star⁻¹ * (C_star * ‖u₀ - u‖) := by gcongr
          _ = ‖u₀ - u‖ := by have : C_star ≠ 0 := hCstar.ne'; field_simp
          _ ≤ δ₀ := hinit
          _ ≤ 1 := hδ₀_le1
      have hs := hstep (newtonSeq hα₀ hα₁ hH g u₀ k) huk1
      calc ‖newtonSeq hα₀ hα₁ hH g u₀ (k + 1) - u‖
          = ‖newtonStep hα₀ hα₁ hH g (newtonSeq hα₀ hα₁ hH g u₀ k) - u‖ := by
            rw [newtonSeq_succ]
        _ ≤ C_star * ‖newtonSeq hα₀ hα₁ hH g u₀ k - u‖ ^ 2 := hs
        _ ≤ C_star * (C_star⁻¹ * (C_star * ‖u₀ - u‖) ^ (2 ^ k)) ^ 2 := by gcongr
        _ = C_star⁻¹ * (C_star * ‖u₀ - u‖) ^ (2 ^ (k + 1)) := by
            have hCne : C_star ≠ 0 := hCstar.ne'
            have h2 : (C_star * ‖u₀ - u‖) ^ (2 ^ (k + 1)) =
                ((C_star * ‖u₀ - u‖) ^ (2 ^ k)) ^ 2 := by
              rw [pow_succ, pow_mul]
            rw [h2]
            field_simp
  refine ⟨fun k ↦ ?_, hsuper⟩
  rw [newtonSeq_succ]
  refine hstep _ ?_
  have h1 : ‖newtonSeq hα₀ hα₁ hH g u₀ k - u‖ ≤ C_star⁻¹ * (C_star * ‖u₀ - u‖) ^ (2 ^ k) :=
    hsuper k
  have h2 : (C_star * ‖u₀ - u‖) ^ (2 ^ k) ≤ C_star * ‖u₀ - u‖ :=
    pow_le_of_le_one (by positivity) (by
      calc C_star * ‖u₀ - u‖ ≤ C_star * δ₀ := by gcongr
        _ ≤ 1 / 2 := hCstarδ
        _ ≤ 1 := by norm_num) (by positivity)
  calc ‖newtonSeq hα₀ hα₁ hH g u₀ k - u‖
      ≤ C_star⁻¹ * (C_star * ‖u₀ - u‖) ^ (2 ^ k) := h1
    _ ≤ C_star⁻¹ * (C_star * ‖u₀ - u‖) := by gcongr
    _ = ‖u₀ - u‖ := by have : C_star ≠ 0 := hCstar.ne'; field_simp
    _ ≤ δ₀ := hinit
    _ ≤ 1 := hδ₀_le1

/-- Theorem 3.2 written directly with the Section 2.1 norm `paperXTNorm`. -/
theorem theorem_3_2_local_quadratic_convergence_paperNorm
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H)
    {g : InitSpace n α} {u : XT n hT α} (hu : IsClassicalHJBSol H g u) :
    ∃ δ₀ C_star : ℝ, 0 < δ₀ ∧ 0 < C_star ∧ δ₀ ≤ 1 ∧ C_star * δ₀ ≤ 1 / 2 ∧
      ∀ {u₀ : XT n hT α} (_hu₀ : IsAdmissibleInit g u₀),
        paperXTNorm (u₀ - u) ≤ δ₀ →
        (∀ k : ℕ,
          paperXTNorm (newtonSeq hα₀ hα₁ hH g u₀ (k + 1) - u) ≤
            C_star * (paperXTNorm (newtonSeq hα₀ hα₁ hH g u₀ k - u)) ^ 2) ∧
        (∀ k : ℕ,
          paperXTNorm (newtonSeq hα₀ hα₁ hH g u₀ k - u) ≤
            C_star⁻¹ * (C_star * paperXTNorm (u₀ - u)) ^ (2 ^ k)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hequiv⟩ := paperXTNorm_equiv_norm (n := n) hT α
  obtain ⟨δ, C, hδ, hC, _, _, hthm⟩ := theorem_3_2_local_quadratic_convergence hT hα₀ hα₁ hH hu
  let C_star : ℝ := max 1 (c₂ * C / c₁ ^ 2)
  have hCstar : 0 < C_star := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ₀ : ℝ := min 1 (min (c₁ * δ) (1 / (2 * C_star)))
  have hδ₀ : 0 < δ₀ := lt_min zero_lt_one (lt_min (mul_pos hc₁ hδ) (by positivity))
  have hδ₀1 : δ₀ ≤ 1 := min_le_left _ _
  have hCδ : C_star * δ₀ ≤ 1 / 2 := by
    calc C_star * δ₀ ≤ C_star * (1 / (2 * C_star)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hCstar.le
      _ = 1 / 2 := by have : C_star ≠ 0 := hCstar.ne'; field_simp
  refine ⟨δ₀, C_star, hδ₀, hCstar, hδ₀1, hCδ, ?_⟩
  intro u₀ hu₀ hinit
  have hnorm_init : ‖u₀ - u‖ ≤ δ := by
    have h1 := (hequiv (u₀ - u)).1
    have h2 : paperXTNorm (u₀ - u) ≤ c₁ * δ :=
      hinit.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hc1ne : c₁ ≠ 0 := hc₁.ne'
    calc ‖u₀ - u‖ = (c₁ * ‖u₀ - u‖) / c₁ := by field_simp
      _ ≤ paperXTNorm (u₀ - u) / c₁ := by gcongr
      _ ≤ (c₁ * δ) / c₁ := by gcongr
      _ = δ := by field_simp
  have hquad := (hthm hu₀ hnorm_init).1
  have hquad_p : ∀ k : ℕ,
      paperXTNorm (newtonSeq hα₀ hα₁ hH g u₀ (k + 1) - u) ≤
        C_star * (paperXTNorm (newtonSeq hα₀ hα₁ hH g u₀ k - u)) ^ 2 := by
    intro k
    have hk1 := (hequiv (newtonSeq hα₀ hα₁ hH g u₀ (k + 1) - u)).2
    have hk0 := (hequiv (newtonSeq hα₀ hα₁ hH g u₀ k - u)).1
    have hc1sq : c₁ ^ 2 > 0 := sq_pos_of_pos hc₁
    have hpow : ‖newtonSeq hα₀ hα₁ hH g u₀ k - u‖ ^ 2 ≤
        (paperXTNorm (newtonSeq hα₀ hα₁ hH g u₀ k - u)) ^ 2 / c₁ ^ 2 := by
      have : ‖newtonSeq hα₀ hα₁ hH g u₀ k - u‖ ≤
          paperXTNorm (newtonSeq hα₀ hα₁ hH g u₀ k - u) / c₁ := by
        exact (le_div_iff₀ hc₁).mpr (by linarith)
      calc ‖newtonSeq hα₀ hα₁ hH g u₀ k - u‖ ^ 2
          ≤ (paperXTNorm (newtonSeq hα₀ hα₁ hH g u₀ k - u) / c₁) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = (paperXTNorm (newtonSeq hα₀ hα₁ hH g u₀ k - u)) ^ 2 / c₁ ^ 2 := by rw [div_pow]
    calc paperXTNorm (newtonSeq hα₀ hα₁ hH g u₀ (k + 1) - u)
        ≤ c₂ * ‖newtonSeq hα₀ hα₁ hH g u₀ (k + 1) - u‖ := hk1
      _ ≤ c₂ * (C * ‖newtonSeq hα₀ hα₁ hH g u₀ k - u‖ ^ 2) := by gcongr; exact hquad k
      _ ≤ c₂ * (C * ((paperXTNorm (newtonSeq hα₀ hα₁ hH g u₀ k - u)) ^ 2 / c₁ ^ 2)) := by
          gcongr
      _ = (c₂ * C / c₁ ^ 2) * (paperXTNorm (newtonSeq hα₀ hα₁ hH g u₀ k - u)) ^ 2 := by ring
      _ ≤ C_star * (paperXTNorm (newtonSeq hα₀ hα₁ hH g u₀ k - u)) ^ 2 := by
          gcongr; exact le_max_right _ _
  refine ⟨hquad_p, fun k ↦ ?_⟩
  induction k with
  | zero =>
    simp only [newtonSeq_zero, pow_zero, pow_one]
    have : C_star ≠ 0 := hCstar.ne'
    field_simp
    exact le_rfl
  | succ k ih =>
    have hnonneg : 0 ≤ paperXTNorm (newtonSeq hα₀ hα₁ hH g u₀ k - u) :=
      (mul_nonneg hc₁.le (norm_nonneg _)).trans (hequiv _).1
    calc paperXTNorm (newtonSeq hα₀ hα₁ hH g u₀ (k + 1) - u)
        ≤ C_star * (paperXTNorm (newtonSeq hα₀ hα₁ hH g u₀ k - u)) ^ 2 := hquad_p k
      _ ≤ C_star * (C_star⁻¹ * (C_star * paperXTNorm (u₀ - u)) ^ (2 ^ k)) ^ 2 := by gcongr
      _ = C_star⁻¹ * (C_star * paperXTNorm (u₀ - u)) ^ (2 ^ (k + 1)) := by
          have hCne : C_star ≠ 0 := hCstar.ne'
          have h2 : (C_star * paperXTNorm (u₀ - u)) ^ (2 ^ (k + 1)) =
              ((C_star * paperXTNorm (u₀ - u)) ^ (2 ^ k)) ^ 2 := by
            rw [pow_succ, pow_mul]
          rw [h2]
          field_simp

end Papers.arxiv_2611_15678
