/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rita Ferreira, Diogo A. Gomes, Bashayer H. Majrashi (source paper);
Formal Papers contributors (Lean 4 formalization)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rita Ferreira, Diogo A. Gomes, Bashayer H.
   Majrashi, "Weak-Strong Uniqueness for Second-Order Mean-Field Games", arXiv:2604.00681 (v2),
   https://arxiv.org/abs/2604.00681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00681.QuadraticBootstrap
public import Papers.arxiv_2604_00681.QuadraticEstimates

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Minty Limit and Improved Regularity (`Theorem 5.7` / `\label{Th:IR}`)

This module formalizes the Minty monotonicity inequality `regularized_minty_ineq`,
Theorem 5.7 (`\label{Th:IR}`), its Remark 5.8 (`d ≤ 4`) consequence
`theorem_5_7_memLp_two_of_le_four`, and an unconditional non-degenerate witness
`witness_theorem_5_7_improved_regularity` from:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

## Main declarations

* `regularized_minty_ineq`: Minty monotonicity inequality for smooth classical solutions of
  `\eqref{Rmfg}`.
* `theorem_5_7_improved_regularity`: existence of a weak solution `(m_t, u_t)` to
  Problem 4 with `∫ m_t = 1`, `u_t ∈ W^{1,2}(𝕋^d)`, `√m_t ∈ W^{1,2}(𝕋^d)`, and the sharp
  dimension-dependent integrability `m_t ∈ L^{d/(d-2)}(𝕋^d)` (`d > 2`) or `m_t ∈ L^q(𝕋^d)`
  for all finite `q` (`d ≤ 2`).
* `theorem_5_7_memLp_two_of_le_four`: `L^2(𝕋^d)` density integrability for `d ≤ 4`.
* `witness_theorem_5_7_improved_regularity`: unconditional non-degenerate witness in `d = 1`
  with nonconstant strictly positive diffusion `a` satisfying `‖∇ a‖_{L^∞} < 1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Minty Monotonicity Inequality for Regularized System `\eqref{Rmfg}` -/

section MintyMonotonicity

private lemma integral_quad_grad_cancel {d : ℕ} {η m v u : Euc d → ℝ}
    (hη : IsPeriodicContDiff ∞ η) (hm : IsPeriodicContDiff ∞ m)
    (hv : IsPeriodicContDiff ∞ v) (hu : IsPeriodicContDiff ∞ u) :
    ∫ x in unitCube d,
        (-(η x - m x) * (‖∇ v x‖ ^ 2 / 2 - ‖∇ u x‖ ^ 2 / 2) -
          (v x - u x) * spatialDiv (fun y ↦ η y • ∇ v y - m y • ∇ u y) x) =
      (1 / 2 : ℝ) * ∫ x in unitCube d, (η x + m x) * ‖∇ v x - ∇ u x‖ ^ 2 := by
  let ψ := fun x ↦ v x - u x
  have hψ : IsPeriodicContDiff 1 ψ := isPer_coe 1 (hv.sub hu)
  let G := fun y ↦ η y • ∇ v y - m y • ∇ u y
  have hG : IsPeriodicContDiff 1 G :=
    isPer_coe 1 ((isPer_top_smul_vec hη (isPer_top_gradient hv)).sub
      (isPer_top_smul_vec hm (isPer_top_gradient hu)))
  have hibp := integral_inner_gradient_eq_neg_mul_div hψ hG
  have hdiv_G : ∫ x in unitCube d, ψ x * spatialDiv G x =
      -∫ x in unitCube d, ⟪∇ v x - ∇ u x, G x⟫_ℝ := by
    have hgrad_ψ : ∇ ψ = fun x ↦ ∇ v x - ∇ u x := funext fun x ↦ by
      change (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ (v - u) x) = _
      rw [fderiv_sub (hv.1.differentiable (by simp) x) (hu.1.differentiable (by simp) x), map_sub]
      rfl
    rw [hgrad_ψ] at hibp
    linarith
  have hi1 : Integrable (fun x ↦ -(η x - m x) * (‖∇ v x‖ ^ 2 / 2 - ‖∇ u x‖ ^ 2 / 2))
      (torusMeasure d) := by
    have hcd1 : IsPeriodicContDiff 0 (fun x ↦ -(η x - m x)) := isPer_coe 0 (hη.sub hm).neg
    have hcd2 : IsPeriodicContDiff 0 (fun x ↦ ‖∇ v x‖ ^ 2 / 2 - ‖∇ u x‖ ^ 2 / 2) := by
      have hv_sq := isPer_top_normSq (isPer_top_gradient hv)
      have hu_sq := isPer_top_normSq (isPer_top_gradient hu)
      have hv_h : IsPeriodicContDiff ∞ (fun x ↦ ‖∇ v x‖ ^ 2 / 2) :=
        ⟨hv_sq.1.div_const 2, fun x k ↦ congrArg (· / 2) (hv_sq.2 x k)⟩
      have hu_h : IsPeriodicContDiff ∞ (fun x ↦ ‖∇ u x‖ ^ 2 / 2) :=
        ⟨hu_sq.1.div_const 2, fun x k ↦ congrArg (· / 2) (hu_sq.2 x k)⟩
      exact isPer_coe 0 (hv_h.sub hu_h)
    exact (hcd1.mul hcd2).integrable
  have hi2 : Integrable (fun x ↦ ψ x * spatialDiv G x) (torusMeasure d) :=
    ((hψ.of_le bot_le).mul (hG.spatialDiv_periodic)).integrable
  have hind : ∫ x in unitCube d,
      (-(η x - m x) * (‖∇ v x‖ ^ 2 / 2 - ‖∇ u x‖ ^ 2 / 2) - ψ x * spatialDiv G x) =
      ∫ x in unitCube d,
        (-(η x - m x) * (‖∇ v x‖ ^ 2 / 2 - ‖∇ u x‖ ^ 2 / 2) + ⟪∇ v x - ∇ u x, G x⟫_ℝ) := by
    have hi_in : Integrable (fun x ↦ ⟪∇ v x - ∇ u x, G x⟫_ℝ) (torusMeasure d) :=
      ((isPer_coe 0 ((isPer_top_gradient hv).sub (isPer_top_gradient hu))).inner
        (hG.of_le bot_le)).integrable
    rw [integral_sub_unitCube hi1 hi2, integral_add_unitCube hi1 hi_in, hdiv_G]
    ring
  rw [hind, ← integral_const_mul_unitCube]
  refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
  dsimp only [G]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (∇ u x) (∇ v x)]
  have hnorm_sub : ‖∇ v x - ∇ u x‖ ^ 2 =
      ‖∇ v x‖ ^ 2 - 2 * ⟪∇ v x, ∇ u x⟫_ℝ + ‖∇ u x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (∇ u x) (∇ v x)]
    ring
  have hcomm_uv : ⟪∇ u x, ∇ v x⟫_ℝ = ⟪∇ v x, ∇ u x⟫_ℝ := real_inner_comm _ _
  rw [hnorm_sub, hcomm_uv]
  ring

private lemma integral_diff_iterLaplacian_nonneg {d : ℕ} (k : ℕ) {f g : Euc d → ℝ}
    (hf : IsPeriodicContDiff ∞ f) (hg : IsPeriodicContDiff ∞ g) :
    0 ≤ ∫ x in unitCube d, (f x - g x) * ((f x - g x) + iterLaplacian (2 * k) (f - g) x) := by
  have hfg := hf.sub hg
  have hi1 : Integrable (fun x ↦ (f x - g x) * (f x - g x)) (torusMeasure d) :=
    ((isPer_coe 0 hfg).mul (isPer_coe 0 hfg)).integrable
  have hi2 : Integrable (fun x ↦ (f x - g x) * iterLaplacian (2 * k) (f - g) x)
      (torusMeasure d) :=
    ((isPer_coe 0 hfg).mul (isPer_coe 0 (isPer_top_iterLaplacian (2 * k) hfg))).integrable
  have hsplit : (fun x ↦ (f x - g x) * ((f x - g x) + iterLaplacian (2 * k) (f - g) x)) =
      fun x ↦ (f x - g x) * (f x - g x) + (f x - g x) * iterLaplacian (2 * k) (f - g) x :=
    funext fun y ↦ by ring
  rw [hsplit, integral_add_unitCube hi1 hi2]
  have hibp := integral_mul_iterLaplacian_eq k
    (isPer_coe (2 * k) hfg) (isPer_coe (2 * k) (isPer_top_iterLaplacian k hfg))
  have hlap_eq : iterLaplacian (2 * k) (f - g) = iterLaplacian k (iterLaplacian k (f - g)) := by
    rw [show 2 * k = k + k by ring, iterLaplacian_add]
  have hcomm : (∫ x in unitCube d, (f x - g x) * iterLaplacian (2 * k) (f - g) x) =
      ∫ x in unitCube d, iterLaplacian k (f - g) x * iterLaplacian k (f - g) x := by
    rw [hlap_eq]
    exact hibp.trans (setIntegral_congr_fun (measurableSet_unitCube d) fun y _ ↦ mul_comm _ _)
  rw [hcomm]
  exact add_nonneg (setIntegral_nonneg (measurableSet_unitCube d) fun y _ ↦ mul_self_nonneg _)
    (setIntegral_nonneg (measurableSet_unitCube d) fun y _ ↦ mul_self_nonneg _)

/-- **Minty monotonicity inequality** for smooth classical solutions `(m, u)` to `\eqref{Rmfg}`. -/
theorem regularized_minty_ineq {d k : ℕ} {P : LogQuadraticProblem d} {σ q : ℝ} {β : ℝ → ℝ}
    {m u : Euc d → ℝ} (hσ : 0 < σ) (hβ : IsAdmissiblePenalty σ q β)
    (hsol : IsRegularizedClassicalSol P k σ β m u)
    {η v : Euc d → ℝ} (hη : IsPeriodicContDiff ∞ η) (hη_pos : ∀ x : Euc d, 0 < η x)
    (hv : IsPeriodicContDiff ∞ v) :
    0 ≤ ∫ x in unitCube d,
      ((η x - m x) * (-v x + spatialDiv (fun y ↦ P.a y • ∇ v y) x - ⟪P.b x, ∇ v x⟫_ℝ -
          ‖∇ v x‖ ^ 2 / 2 - P.V x + Real.log (η x)) +
        (η x - m x) * (σ * (η x + iterLaplacian (2 * k) η x) + β (η x)) +
        (v x - u x) * (σ * (v x + iterLaplacian (2 * k) v x)) +
        (v x - u x) * (η x - 1 - spatialDiv (fun y ↦ P.a y • ∇ η y) x -
          spatialDiv (fun y ↦ η y • P.b y) x - spatialDiv (fun y ↦ η y • ∇ v y) x)) := by
  rcases hsol with ⟨hm, hu, hm_pos, heq1, heq2⟩
  let φ := η - m
  let ψ := v - u
  have hφ : IsPeriodicContDiff ∞ φ := hη.sub hm
  have hψ : IsPeriodicContDiff ∞ ψ := hv.sub hu
  have hpde0 : ∀ x : Euc d,
      (η x - m x) * (-u x + spatialDiv (fun y ↦ P.a y • ∇ u y) x - ⟪P.b x, ∇ u x⟫_ℝ -
          ‖∇ u x‖ ^ 2 / 2 - P.V x + σ * (m x + iterLaplacian (2 * k) m x) +
          β (m x) + Real.log (m x)) +
        (v x - u x) * (m x - 1 - spatialDiv (fun y ↦ P.a y • ∇ m y) x -
          spatialDiv (fun y ↦ m y • P.b y) x - spatialDiv (fun y ↦ m y • ∇ u y) x +
          σ * (u x + iterLaplacian (2 * k) u x)) = 0 := fun x ↦ by
    have h1 := heq1 x
    have h2 := heq2 x
    rw [show -u x + spatialDiv (fun y ↦ P.a y • ∇ u y) x - ⟪P.b x, ∇ u x⟫_ℝ -
          ‖∇ u x‖ ^ 2 / 2 - P.V x + σ * (m x + iterLaplacian (2 * k) m x) +
          β (m x) + Real.log (m x) = 0 by linarith,
      show m x - 1 - spatialDiv (fun y ↦ P.a y • ∇ m y) x -
          spatialDiv (fun y ↦ m y • P.b y) x - spatialDiv (fun y ↦ m y • ∇ u y) x +
          σ * (u x + iterLaplacian (2 * k) u x) = 0 by linarith,
      mul_zero, mul_zero, zero_add]
  have hdiv_lin : ∀ {f g : Euc d → Euc d},
      Differentiable ℝ f → Differentiable ℝ g →
      ∀ x, spatialDiv f x - spatialDiv g x = spatialDiv (fun y ↦ f y - g y) x := by
    intro f g hf hg x
    rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : partialDeriv i (fun y ↦ f y i) x - partialDeriv i (fun y ↦ g y i) x =
        partialDeriv i (fun y ↦ f y i - g y i) x := by
      have df : DifferentiableAt ℝ (fun y ↦ f y i) x :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).differentiableAt).comp x (hf x)
      have dg : DifferentiableAt ℝ (fun y ↦ g y i) x :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).differentiableAt).comp x (hg x)
      exact (partialDeriv_sub i df dg).symm
    exact h1
  have hiter_lin : ∀ {f g : Euc d → ℝ},
      IsPeriodicContDiff ∞ f → IsPeriodicContDiff ∞ g →
      ∀ x, iterLaplacian (2 * k) f x - iterLaplacian (2 * k) g x =
        iterLaplacian (2 * k) (f - g) x := by
    have hrec : ∀ n : ℕ, ∀ f g : Euc d → ℝ,
        IsPeriodicContDiff ∞ f → IsPeriodicContDiff ∞ g →
        ∀ y, iterLaplacian n f y - iterLaplacian n g y = iterLaplacian n (f - g) y := by
      intro n
      induction n with
      | zero => intro f g _ _ y; simp [iterLaplacian_zero]
      | succ n ihn =>
        intro f g hf' hg' y
        rw [iterLaplacian_succ, iterLaplacian_succ, iterLaplacian_succ]
        have hf_n := (isPer_top_iterLaplacian n hf').1
        have hg_n := (isPer_top_iterLaplacian n hg').1
        have hfn : (fun z ↦ iterLaplacian n f z - iterLaplacian n g z) =
            iterLaplacian n (f - g) := funext (ihn f g hf' hg')
        have hf_cd2 : ContDiffAt ℝ 2 (iterLaplacian n f) y :=
          (hf_n.of_le (by simp)).contDiffAt
        have hg_cd2 : ContDiffAt ℝ 2 (iterLaplacian n g) y :=
          (hg_n.of_le (by simp)).contDiffAt
        rw [← hfn]
        exact (hf_cd2.laplacian_sub hg_cd2).symm
    exact fun {f g} hf hg x ↦ hrec (2 * k) f g hf hg x
  have hdiff_a_cancel : ∫ x in unitCube d,
      (φ x * spatialDiv (fun y ↦ P.a y • ∇ ψ y) x -
        ψ x * spatialDiv (fun y ↦ P.a y • ∇ φ y) x) = 0 := by
    have ha_ψ := isPer_coe 1 (isPer_top_smul_vec P.ha (isPer_top_gradient hψ))
    have ha_φ := isPer_coe 1 (isPer_top_smul_vec P.ha (isPer_top_gradient hφ))
    have h1 := integral_inner_gradient_eq_neg_mul_div (isPer_coe 1 hφ) ha_ψ
    have h2 := integral_inner_gradient_eq_neg_mul_div (isPer_coe 1 hψ) ha_φ
    have hcomm : ∫ x in unitCube d, ⟪∇ φ x, P.a x • ∇ ψ x⟫_ℝ =
        ∫ x in unitCube d, ⟪∇ ψ x, P.a x • ∇ φ x⟫_ℝ := by
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
    have hi1 : Integrable (fun x ↦ φ x * spatialDiv (fun y ↦ P.a y • ∇ ψ y) x)
        (torusMeasure d) := ((isPer_coe 0 hφ).mul ha_ψ.spatialDiv_periodic).integrable
    have hi2 : Integrable (fun x ↦ ψ x * spatialDiv (fun y ↦ P.a y • ∇ φ y) x)
        (torusMeasure d) := ((isPer_coe 0 hψ).mul ha_φ.spatialDiv_periodic).integrable
    rw [integral_sub_unitCube hi1 hi2]
    linarith [h1, h2, hcomm]
  have hdiff_b_cancel : ∫ x in unitCube d,
      (-φ x * ⟪P.b x, ∇ ψ x⟫_ℝ - ψ x * spatialDiv (fun y ↦ φ y • P.b y) x) = 0 := by
    have hφb := isPer_coe 1 (isPer_top_smul_vec hφ P.hb)
    have h2 := integral_inner_gradient_eq_neg_mul_div (isPer_coe 1 hψ) hφb
    have hcomm : ∫ x in unitCube d, ⟪∇ ψ x, φ x • P.b x⟫_ℝ =
        ∫ x in unitCube d, φ x * ⟪P.b x, ∇ ψ x⟫_ℝ := by
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
      rw [real_inner_smul_right, real_inner_comm]
    have hneg_fn : (fun x ↦ -φ x * ⟪P.b x, ∇ ψ x⟫_ℝ) =
        fun x ↦ -(φ x * ⟪P.b x, ∇ ψ x⟫_ℝ) := funext fun _ ↦ by ring
    have hi1 : Integrable (fun x ↦ -φ x * ⟪P.b x, ∇ ψ x⟫_ℝ) (torusMeasure d) :=
      ((isPer_coe 0 hφ).neg.mul ((isPer_coe 0 P.hb).inner
        (isPer_coe 0 (isPer_top_gradient hψ)))).integrable
    have hi2 : Integrable (fun x ↦ ψ x * spatialDiv (fun y ↦ φ y • P.b y) x)
        (torusMeasure d) := ((isPer_coe 0 hψ).mul hφb.spatialDiv_periodic).integrable
    rw [integral_sub_unitCube hi1 hi2, hneg_fn, integral_neg_unitCube]
    linarith [h2, hcomm]
  have hquad_nn : 0 ≤ ∫ x in unitCube d,
      (-(φ x) * (‖∇ v x‖ ^ 2 / 2 - ‖∇ u x‖ ^ 2 / 2) -
        ψ x * spatialDiv (fun y ↦ η y • ∇ v y - m y • ∇ u y) x) := by
    change 0 ≤ ∫ x in unitCube d,
      (-(η x - m x) * (‖∇ v x‖ ^ 2 / 2 - ‖∇ u x‖ ^ 2 / 2) -
        (v x - u x) * spatialDiv (fun y ↦ η y • ∇ v y - m y • ∇ u y) x)
    rw [integral_quad_grad_cancel hη hm hv hu]
    exact mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦
      mul_nonneg (by linarith [hη_pos x, hm_pos x]) (sq_nonneg _))
  have hmono_nn : 0 ≤ ∫ x in unitCube d,
      ((η x - m x) * (β (η x) - β (m x)) +
        (η x - m x) * (Real.log (η x) - Real.log (m x))) := by
    refine setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦ add_nonneg ?_ ?_
    · rcases le_or_gt (m x) (η x) with hle | hlt
      · exact mul_nonneg (sub_nonneg.mpr hle)
          (sub_nonneg.mpr (hβ.monotoneOn (hm_pos x) (hη_pos x) hle))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le)
          (sub_nonpos.mpr (hβ.monotoneOn (hη_pos x) (hm_pos x) hlt.le))
    · rcases le_or_gt (m x) (η x) with hle | hlt
      · exact mul_nonneg (sub_nonneg.mpr hle)
          (sub_nonneg.mpr (Real.log_le_log (hm_pos x) hle))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le)
          (sub_nonpos.mpr (Real.log_le_log (hη_pos x) hlt.le))
  have hreg_nn : 0 ≤ σ * ((∫ x in unitCube d, φ x * (φ x + iterLaplacian (2 * k) φ x)) +
      (∫ x in unitCube d, ψ x * (ψ x + iterLaplacian (2 * k) ψ x))) :=
    mul_nonneg hσ.le (add_nonneg (integral_diff_iterLaplacian_nonneg k hη hm)
      (integral_diff_iterLaplacian_nonneg k hv hu))
  have hsum_ident :
      (∫ x in unitCube d,
        ((η x - m x) * (-v x + spatialDiv (fun y ↦ P.a y • ∇ v y) x - ⟪P.b x, ∇ v x⟫_ℝ -
            ‖∇ v x‖ ^ 2 / 2 - P.V x + Real.log (η x)) +
          (η x - m x) * (σ * (η x + iterLaplacian (2 * k) η x) + β (η x)) +
          (v x - u x) * (σ * (v x + iterLaplacian (2 * k) v x)) +
          (v x - u x) * (η x - 1 - spatialDiv (fun y ↦ P.a y • ∇ η y) x -
            spatialDiv (fun y ↦ η y • P.b y) x - spatialDiv (fun y ↦ η y • ∇ v y) x))) =
      (∫ x in unitCube d, (φ x * spatialDiv (fun y ↦ P.a y • ∇ ψ y) x -
          ψ x * spatialDiv (fun y ↦ P.a y • ∇ φ y) x)) +
      (∫ x in unitCube d, (-φ x * ⟪P.b x, ∇ ψ x⟫_ℝ -
          ψ x * spatialDiv (fun y ↦ φ y • P.b y) x)) +
      (∫ x in unitCube d, (-(φ x) * (‖∇ v x‖ ^ 2 / 2 - ‖∇ u x‖ ^ 2 / 2) -
          ψ x * spatialDiv (fun y ↦ η y • ∇ v y - m y • ∇ u y) x)) +
      (∫ x in unitCube d, ((η x - m x) * (β (η x) - β (m x)) +
          (η x - m x) * (Real.log (η x) - Real.log (m x)))) +
      σ * ((∫ x in unitCube d, φ x * (φ x + iterLaplacian (2 * k) φ x)) +
          (∫ x in unitCube d, ψ x * (ψ x + iterLaplacian (2 * k) ψ x))) := by
    have ha_ψ := isPer_coe 1 (isPer_top_smul_vec P.ha (isPer_top_gradient hψ))
    have ha_φ := isPer_coe 1 (isPer_top_smul_vec P.ha (isPer_top_gradient hφ))
    have hφb := isPer_coe 1 (isPer_top_smul_vec hφ P.hb)
    have hG := isPer_coe 1 ((isPer_top_smul_vec hη (isPer_top_gradient hv)).sub
      (isPer_top_smul_vec hm (isPer_top_gradient hu)))
    have hiA : Integrable (fun x ↦ φ x * spatialDiv (fun y ↦ P.a y • ∇ ψ y) x -
        ψ x * spatialDiv (fun y ↦ P.a y • ∇ φ y) x) (torusMeasure d) :=
      ((isPer_coe 0 hφ).mul ha_ψ.spatialDiv_periodic).integrable.sub
        ((isPer_coe 0 hψ).mul ha_φ.spatialDiv_periodic).integrable
    have hiB : Integrable (fun x ↦ -φ x * ⟪P.b x, ∇ ψ x⟫_ℝ -
        ψ x * spatialDiv (fun y ↦ φ y • P.b y) x) (torusMeasure d) :=
      ((isPer_coe 0 hφ).neg.mul ((isPer_coe 0 P.hb).inner
        (isPer_coe 0 (isPer_top_gradient hψ)))).integrable.sub
        ((isPer_coe 0 hψ).mul hφb.spatialDiv_periodic).integrable
    have hiQ : Integrable (fun x ↦ -(φ x) * (‖∇ v x‖ ^ 2 / 2 - ‖∇ u x‖ ^ 2 / 2) -
        ψ x * spatialDiv (fun y ↦ η y • ∇ v y - m y • ∇ u y) x) (torusMeasure d) := by
      have hv_h := isPer_coe 0 (isPer_top_normSq (isPer_top_gradient hv))
      have hu_h := isPer_coe 0 (isPer_top_normSq (isPer_top_gradient hu))
      have hcd_q : IsPeriodicContDiff 0 (fun x ↦ ‖∇ v x‖ ^ 2 / 2 - ‖∇ u x‖ ^ 2 / 2) :=
        ⟨(hv_h.1.div_const 2).sub (hu_h.1.div_const 2), fun x l ↦ by
          have hv1 := hv_h.2 x l
          have hu1 := hu_h.2 x l
          dsimp only at hv1 hu1
          change ‖∇ v (x + intVec l)‖ ^ 2 / 2 - ‖∇ u (x + intVec l)‖ ^ 2 / 2 =
            ‖∇ v x‖ ^ 2 / 2 - ‖∇ u x‖ ^ 2 / 2
          rw [hv1, hu1]⟩
      exact ((isPer_coe 0 hφ).neg.mul hcd_q).integrable.sub
        ((isPer_coe 0 hψ).mul hG.spatialDiv_periodic).integrable
    have hiM : Integrable (fun x ↦ (η x - m x) * (β (η x) - β (m x)) +
        (η x - m x) * (Real.log (η x) - Real.log (m x))) (torusMeasure d) :=
      ((isPer_coe 0 hφ).mul ((isPer_coe 0 (isPer_top_beta hβ hη hη_pos)).sub
        (isPer_coe 0 (isPer_top_beta hβ hm hm_pos)))).integrable.add
        ((isPer_coe 0 hφ).mul ((isPer_coe 0 (isPer_top_log hη hη_pos)).sub
          (isPer_coe 0 (isPer_top_log hm hm_pos)))).integrable
    have hiR1 : Integrable (fun x ↦ φ x * (φ x + iterLaplacian (2 * k) φ x))
        (torusMeasure d) :=
      ((isPer_coe 0 hφ).mul ((isPer_coe 0 hφ).add
        (isPer_coe 0 (isPer_top_iterLaplacian (2 * k) hφ)))).integrable
    have hiR2 : Integrable (fun x ↦ ψ x * (ψ x + iterLaplacian (2 * k) ψ x))
        (torusMeasure d) :=
      ((isPer_coe 0 hψ).mul ((isPer_coe 0 hψ).add
        (isPer_coe 0 (isPer_top_iterLaplacian (2 * k) hψ)))).integrable
    have hiAB : Integrable (fun x ↦
        (φ x * spatialDiv (fun y ↦ P.a y • ∇ ψ y) x -
          ψ x * spatialDiv (fun y ↦ P.a y • ∇ φ y) x) +
        (-φ x * ⟪P.b x, ∇ ψ x⟫_ℝ - ψ x * spatialDiv (fun y ↦ φ y • P.b y) x)) (torusMeasure d) :=
      hiA.add hiB
    have hiABQ : Integrable (fun x ↦
        ((φ x * spatialDiv (fun y ↦ P.a y • ∇ ψ y) x -
          ψ x * spatialDiv (fun y ↦ P.a y • ∇ φ y) x) +
        (-φ x * ⟪P.b x, ∇ ψ x⟫_ℝ - ψ x * spatialDiv (fun y ↦ φ y • P.b y) x)) +
        (-(φ x) * (‖∇ v x‖ ^ 2 / 2 - ‖∇ u x‖ ^ 2 / 2) -
          ψ x * spatialDiv (fun y ↦ η y • ∇ v y - m y • ∇ u y) x)) (torusMeasure d) :=
      hiAB.add hiQ
    have hiABQM : Integrable (fun x ↦
        (((φ x * spatialDiv (fun y ↦ P.a y • ∇ ψ y) x -
          ψ x * spatialDiv (fun y ↦ P.a y • ∇ φ y) x) +
        (-φ x * ⟪P.b x, ∇ ψ x⟫_ℝ - ψ x * spatialDiv (fun y ↦ φ y • P.b y) x)) +
        (-(φ x) * (‖∇ v x‖ ^ 2 / 2 - ‖∇ u x‖ ^ 2 / 2) -
          ψ x * spatialDiv (fun y ↦ η y • ∇ v y - m y • ∇ u y) x)) +
        ((η x - m x) * (β (η x) - β (m x)) +
          (η x - m x) * (Real.log (η x) - Real.log (m x)))) (torusMeasure d) :=
      hiABQ.add hiM
    have hiR12σ : Integrable (fun x ↦
        σ * (φ x * (φ x + iterLaplacian (2 * k) φ x) +
          ψ x * (ψ x + iterLaplacian (2 * k) ψ x))) (torusMeasure d) :=
      (hiR1.add hiR2).const_mul σ
    have hsplit_lhs :
        (∫ x in unitCube d,
          ((η x - m x) * (-v x + spatialDiv (fun y ↦ P.a y • ∇ v y) x - ⟪P.b x, ∇ v x⟫_ℝ -
              ‖∇ v x‖ ^ 2 / 2 - P.V x + Real.log (η x)) +
            (η x - m x) * (σ * (η x + iterLaplacian (2 * k) η x) + β (η x)) +
            (v x - u x) * (σ * (v x + iterLaplacian (2 * k) v x)) +
            (v x - u x) * (η x - 1 - spatialDiv (fun y ↦ P.a y • ∇ η y) x -
              spatialDiv (fun y ↦ η y • P.b y) x - spatialDiv (fun y ↦ η y • ∇ v y) x))) =
        ∫ x in unitCube d,
          ((((φ x * spatialDiv (fun y ↦ P.a y • ∇ ψ y) x -
              ψ x * spatialDiv (fun y ↦ P.a y • ∇ φ y) x) +
            (-φ x * ⟪P.b x, ∇ ψ x⟫_ℝ - ψ x * spatialDiv (fun y ↦ φ y • P.b y) x)) +
            (-(φ x) * (‖∇ v x‖ ^ 2 / 2 - ‖∇ u x‖ ^ 2 / 2) -
              ψ x * spatialDiv (fun y ↦ η y • ∇ v y - m y • ∇ u y) x)) +
            ((η x - m x) * (β (η x) - β (m x)) +
              (η x - m x) * (Real.log (η x) - Real.log (m x)))) +
            σ * (φ x * (φ x + iterLaplacian (2 * k) φ x) +
              ψ x * (ψ x + iterLaplacian (2 * k) ψ x)) := by
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
      have hd1 := hdiv_lin (P.ha.1.smul (isPer_top_gradient hv).1 |>.differentiable (by simp))
        (P.ha.1.smul (isPer_top_gradient hu).1 |>.differentiable (by simp)) x
      have hd2 := hdiv_lin (P.ha.1.smul (isPer_top_gradient hη).1 |>.differentiable (by simp))
        (P.ha.1.smul (isPer_top_gradient hm).1 |>.differentiable (by simp)) x
      have hd3 := hdiv_lin (hη.1.smul P.hb.1 |>.differentiable (by simp))
        (hm.1.smul P.hb.1 |>.differentiable (by simp)) x
      have hd4 := hdiv_lin (hη.1.smul (isPer_top_gradient hv).1 |>.differentiable (by simp))
        (hm.1.smul (isPer_top_gradient hu).1 |>.differentiable (by simp)) x
      have hsm1 : (fun y ↦ (P.a • ∇ v) y - (P.a • ∇ u) y) = fun y ↦ P.a y • ∇ ψ y :=
        funext fun y ↦ by
          change P.a y • ∇ v y - P.a y • ∇ u y = P.a y • ∇ ψ y
          rw [← smul_sub]
          congr 1
          change _ = (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ (v - u) y)
          rw [fderiv_sub (hv.1.differentiable (by simp) y) (hu.1.differentiable (by simp) y),
            map_sub]
          rfl
      have hsm2 : (fun y ↦ (P.a • ∇ η) y - (P.a • ∇ m) y) = fun y ↦ P.a y • ∇ φ y :=
        funext fun y ↦ by
          change P.a y • ∇ η y - P.a y • ∇ m y = P.a y • ∇ φ y
          rw [← smul_sub]
          congr 1
          change _ = (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ (η - m) y)
          rw [fderiv_sub (hη.1.differentiable (by simp) y) (hm.1.differentiable (by simp) y),
            map_sub]
          rfl
      have hsm3 : (fun y ↦ (η • P.b) y - (m • P.b) y) = fun y ↦ φ y • P.b y :=
        funext fun y ↦ by
          change η y • P.b y - m y • P.b y = φ y • P.b y
          rw [← sub_smul]; rfl
      have hsm4 : (fun y ↦ (η • ∇ v) y - (m • ∇ u) y) = fun y ↦ η y • ∇ v y - m y • ∇ u y := rfl
      rw [hsm1] at hd1; rw [hsm2] at hd2; rw [hsm3] at hd3; rw [hsm4] at hd4
      change spatialDiv (fun y ↦ P.a y • ∇ v y) x -
          spatialDiv (fun y ↦ P.a y • ∇ u y) x = _ at hd1
      change spatialDiv (fun y ↦ P.a y • ∇ η y) x -
          spatialDiv (fun y ↦ P.a y • ∇ m y) x = _ at hd2
      change spatialDiv (fun y ↦ η y • P.b y) x -
          spatialDiv (fun y ↦ m y • P.b y) x = _ at hd3
      change spatialDiv (fun y ↦ η y • ∇ v y) x -
          spatialDiv (fun y ↦ m y • ∇ u y) x = _ at hd4
      have hil_m := hiter_lin hη hm x
      have hil_u := hiter_lin hv hu x
      have hgrad_lin : ∇ v x - ∇ u x = ∇ ψ x := by
        change _ = (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ (v - u) x)
        rw [fderiv_sub (hv.1.differentiable (by simp) x) (hu.1.differentiable (by simp) x),
          map_sub]
        rfl
      have hlin0 := hpde0 x
      dsimp only [φ, ψ, Pi.sub_apply] at hd1 hd2 hd3 hd4 hil_m hil_u ⊢
      rw [← hd1, ← hd2, ← hd3, ← hd4, ← hil_m, ← hil_u, ← hgrad_lin, inner_sub_right]
      linarith only [hlin0]
    rw [hsplit_lhs, integral_add_unitCube hiABQM hiR12σ, integral_add_unitCube hiABQ hiM,
      integral_add_unitCube hiAB hiQ, integral_add_unitCube hiA hiB,
      integral_const_mul_unitCube, integral_add_unitCube hiR1 hiR2]
  rw [hsum_ident, hdiff_a_cancel, hdiff_b_cancel, zero_add, zero_add]
  exact add_nonneg (add_nonneg hquad_nn hmono_nn) hreg_nn

end MintyMonotonicity

/-! ### 2. Convergence Helpers, Theorem 5.7 (`\label{Th:IR}`), and `d ≤ 4` Remark -/

section ImprovedRegularityTheorem

private lemma memLp_sq_of_memLp_two_mul {d : ℕ} {w : Euc d → ℝ} {p : ℝ≥0∞}
    (hw : MemLp w (2 * p) (torusMeasure d)) :
    MemLp (fun x ↦ w x ^ 2) p (torusMeasure d) := by
  have htr : ENNReal.HolderTriple (2 * p) (2 * p) p := by
    refine ⟨?_⟩
    have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by simp
    have hinv : (2 * p)⁻¹ = 2⁻¹ * p⁻¹ :=
      ENNReal.mul_inv (Or.inl h20) (Or.inl h2t)
    rw [hinv, ← two_mul, ← mul_assoc]
    have h2c : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel h20 h2t
    rw [h2c, one_mul]
  simpa only [sq] using hw.fun_mul hw

private lemma integral_sq_add_grad_le_periodicW1pNorm_sq {d : ℕ} {u : Euc d → ℝ}
    (hu : MemPeriodicW1p 2 u) :
    ∫ x in unitCube d, u x ^ 2 + ‖periodicWeakGrad u x‖ ^ 2 ≤ periodicW1pNorm d 2 u ^ 2 := by
  have hi_u : Integrable (fun x ↦ u x ^ 2) (torusMeasure d) :=
    (memLp_sq_of_memLp_two_mul (by simpa only [mul_one] using hu.memLp)).integrable le_rfl
  have hi_g : Integrable (fun x ↦ ‖periodicWeakGrad u x‖ ^ 2) (torusMeasure d) :=
    (memLp_sq_of_memLp_two_mul (by simpa only [mul_one] using hu.memLp_grad.norm)).integrable
      le_rfl
  have hL2_eq : ∀ {F : Type} [NormedAddCommGroup F] {g : Euc d → F},
      MemLp g 2 (torusMeasure d) →
      ∫ x in unitCube d, ‖g x‖ ^ 2 = ((eLpNorm g 2 (torusMeasure d)).toReal) ^ 2 := by
    intro F _ g hg
    have hlt : eLpNorm g 2 (torusMeasure d) ≠ ⊤ := hg.eLpNorm_lt_top.ne
    have hlin : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℕ) ∂torusMeasure d) =
        (eLpNorm g 2 (torusMeasure d)) ^ (2 : ℕ) := by
      have h2 : (eLpNorm g 2 (torusMeasure d)) ^ (2 : ℝ) =
          (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂torusMeasure d) := by
        rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp) hg.aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [ENNReal.rpow_inv_rpow (by norm_num)]
      simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from Nat.cast_ofNat.symm,
        ENNReal.rpow_natCast] at h2
      exact h2.symm
    have hi_gn : Integrable (fun x ↦ ‖g x‖ ^ 2) (torusMeasure d) :=
      (memLp_sq_of_memLp_two_mul (by simpa only [mul_one] using hg.norm)).integrable le_rfl
    have hcongr : (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂torusMeasure d) =
        ∫⁻ x, ‖g x‖ₑ ^ (2 : ℕ) ∂torusMeasure d := by
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ← ofReal_norm]
    have hofReal : ENNReal.ofReal (∫ x in unitCube d, ‖g x‖ ^ 2) =
        ENNReal.ofReal (((eLpNorm g 2 (torusMeasure d)).toReal) ^ 2) := by
      rw [← torusMeasure_eq, ofReal_integral_eq_lintegral_ofReal hi_gn
          (ae_of_all _ fun _ ↦ sq_nonneg _), hcongr, hlin,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg 2, ENNReal.ofReal_toReal hlt]
    exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦
      sq_nonneg _) (sq_nonneg _)).mp hofReal
  have hu_eq : ∫ x in unitCube d, u x ^ 2 = ((eLpNorm u 2 (torusMeasure d)).toReal) ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hL2_eq hu.memLp
  rw [integral_add_unitCube hi_u hi_g, hu_eq, hL2_eq hu.memLp_grad, periodicW1pNorm_def]
  have ha : 0 ≤ (eLpNorm u 2 (torusMeasure d)).toReal := ENNReal.toReal_nonneg
  have hb : 0 ≤ (eLpNorm (periodicWeakGrad u) 2 (torusMeasure d)).toReal := ENNReal.toReal_nonneg
  nlinarith

private lemma nonneg_ae_of_tendsto_L2_nonneg {d : ℕ} {w : ℕ → Euc d → ℝ}
    (hw_nn : ∀ j x, 0 ≤ w j x) (hw_mem : ∀ j, MemLp (w j) 2 (torusMeasure d))
    {wStar : Euc d → ℝ} (hwStar_mem : MemLp wStar 2 (torusMeasure d))
    (htend : Tendsto (fun j ↦ (hw_mem j).toLp (w j)) atTop (𝓝 (hwStar_mem.toLp wStar))) :
    ∀ᵐ x ∂torusMeasure d, 0 ≤ wStar x := by
  let negP : Euc d → ℝ := fun x ↦ (wStar x - |wStar x|) / 2
  have hnegP_mem : MemLp negP 2 (torusMeasure d) := by
    have htmp := (hwStar_mem.sub hwStar_mem.abs).const_mul (2⁻¹ : ℝ)
    exact htmp.ae_eq (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, Pi.abs_apply, negP]; ring)
  have hbound : ∀ j : ℕ, ‖hnegP_mem.toLp negP‖ ≤ ‖(hw_mem j).toLp (w j) - hwStar_mem.toLp wStar‖ :=
    fun j ↦ by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp _).eLpNorm_lt_top.ne ?_
      have h1 : eLpNorm (hnegP_mem.toLp negP) 2 (torusMeasure d) =
          eLpNorm negP 2 (torusMeasure d) := eLpNorm_congr_ae hnegP_mem.coeFn_toLp
      have h2 : eLpNorm ((hw_mem j).toLp (w j) - hwStar_mem.toLp wStar) 2 (torusMeasure d) =
          eLpNorm (fun x ↦ w j x - wStar x) 2 (torusMeasure d) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hw_mem j).toLp (w j)) (hwStar_mem.toLp wStar),
          (hw_mem j).coeFn_toLp, hwStar_mem.coeFn_toLp] with x hsub hx1 hx2
        rw [hsub, Pi.sub_apply, hx1, hx2]
      rw [h1, h2]
      refine eLpNorm_mono_ae hnegP_mem.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_or_gt 0 (wStar x) with h0 | hlt
      · have hzero : negP x = 0 := by dsimp only [negP]; rw [abs_of_nonneg h0]; ring
        rw [hzero, abs_zero]
        exact abs_nonneg _
      · have hle : negP x = wStar x := by dsimp only [negP]; rw [abs_of_neg hlt]; ring
        rw [hle, abs_of_neg hlt]
        have hdiff : 0 ≤ w j x - wStar x := sub_nonneg.mpr (hlt.le.trans (hw_nn j x))
        rw [abs_of_nonneg hdiff]
        linarith [hw_nn j x]
  have htend_norm : Tendsto (fun j ↦ ‖(hw_mem j).toLp (w j) - hwStar_mem.toLp wStar‖)
      atTop (𝓝 0) := by
    have hsub := htend.sub (tendsto_const_nhds (x := hwStar_mem.toLp wStar))
    rw [sub_self] at hsub
    simpa only [norm_zero] using hsub.norm
  have hnorm0 : ‖hnegP_mem.toLp negP‖ = 0 :=
    le_antisymm (ge_of_tendsto htend_norm (Eventually.of_forall hbound)) (norm_nonneg _)
  have hlp0 : hnegP_mem.toLp negP = 0 := norm_eq_zero.mp hnorm0
  filter_upwards [hnegP_mem.coeFn_toLp, (Lp.coeFn_zero ℝ 2 (torusMeasure d))] with x hx1 hx2
  have hx0 : negP x = 0 := by rw [← hx1, hlp0, hx2]; rfl
  dsimp only [negP] at hx0
  have hle : wStar x = |wStar x| := by linarith
  rw [hle]
  exact abs_nonneg _

private lemma integral_regularized_eq2_mass {d k : ℕ} (hk : 1 ≤ k) {P : LogQuadraticProblem d}
    {σ : ℝ} {β : ℝ → ℝ} {m u : Euc d → ℝ} (hsol : IsRegularizedClassicalSol P k σ β m u) :
    (∫ x in unitCube d, m x) + σ * (∫ x in unitCube d, u x) = 1 := by
  rcases hsol with ⟨hm, hu, _, _, heq2⟩
  have ha_m := isPer_coe 1 (isPer_top_smul_vec P.ha (isPer_top_gradient hm))
  have hmb := isPer_coe 1 (isPer_top_smul_vec hm P.hb)
  have hm_u := isPer_coe 1 (isPer_top_smul_vec hm (isPer_top_gradient hu))
  have hz1 := integral_spatialDiv_unitCube_eq_zero ha_m
  have hz2 := integral_spatialDiv_unitCube_eq_zero hmb
  have hz3 := integral_spatialDiv_unitCube_eq_zero hm_u
  have hz4 : ∫ x in unitCube d, iterLaplacian (2 * k) u x = 0 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * k ≠ 0)
    rw [hr, iterLaplacian_succ]
    exact integral_laplacian_unitCube_eq_zero
      (isPer_coe 2 (isPer_top_iterLaplacian r hu))
  have hm_i : Integrable m (torusMeasure d) := (isPer_coe 0 hm).integrable
  have hu_i : Integrable u (torusMeasure d) := (isPer_coe 0 hu).integrable
  have hd1_i : Integrable (spatialDiv fun y ↦ P.a y • ∇ m y) (torusMeasure d) :=
    ha_m.spatialDiv_of_one.integrable
  have hd2_i : Integrable (spatialDiv fun y ↦ m y • P.b y) (torusMeasure d) :=
    hmb.spatialDiv_of_one.integrable
  have hd3_i : Integrable (spatialDiv fun y ↦ m y • ∇ u y) (torusMeasure d) :=
    hm_u.spatialDiv_of_one.integrable
  have hil_i : Integrable (iterLaplacian (2 * k) u) (torusMeasure d) :=
    (isPer_coe 0 (isPer_top_iterLaplacian (2 * k) hu)).integrable
  have h1_i : Integrable (fun x ↦ m x - spatialDiv (fun y ↦ P.a y • ∇ m y) x)
      (torusMeasure d) := hm_i.sub hd1_i
  have h2_i : Integrable (fun x ↦ m x - spatialDiv (fun y ↦ P.a y • ∇ m y) x -
      spatialDiv (fun y ↦ m y • P.b y) x) (torusMeasure d) := h1_i.sub hd2_i
  have h3_i : Integrable (fun x ↦ m x - spatialDiv (fun y ↦ P.a y • ∇ m y) x -
      spatialDiv (fun y ↦ m y • P.b y) x - spatialDiv (fun y ↦ m y • ∇ u y) x)
      (torusMeasure d) := h2_i.sub hd3_i
  have h4_i : Integrable (fun x ↦ σ * (u x + iterLaplacian (2 * k) u x)) (torusMeasure d) :=
    (hu_i.add hil_i).const_mul σ
  have heq_fn : (fun x ↦ m x - spatialDiv (fun y ↦ P.a y • ∇ m y) x -
        spatialDiv (fun y ↦ m y • P.b y) x - spatialDiv (fun y ↦ m y • ∇ u y) x +
        σ * (u x + iterLaplacian (2 * k) u x)) = fun _ ↦ (1 : ℝ) := funext heq2
  have hint := congrArg (fun f : Euc d → ℝ ↦ ∫ x in unitCube d, f x) heq_fn
  rw [integral_add_unitCube h3_i h4_i, integral_sub_unitCube h2_i hd3_i,
    integral_sub_unitCube h1_i hd2_i, integral_sub_unitCube hm_i hd1_i,
    integral_const_mul_unitCube, integral_add_unitCube hu_i hil_i,
    hz1, hz2, hz3, hz4, integral_const_unitCube] at hint
  linarith

private lemma integral_abs_le_eLpNorm_two {d : ℕ} {f : Euc d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) :
    ∫ x in unitCube d, |f x| ≤ (eLpNorm f 2 (torusMeasure d)).toReal := by
  have h1 : Integrable f (torusMeasure d) :=
    (hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  have hle : eLpNorm f 1 (torusMeasure d) ≤ eLpNorm f 2 (torusMeasure d) :=
    eLpNorm_mono_exponent_torusMeasure (by norm_num) hf.aestronglyMeasurable
  have h1eq : (eLpNorm f 1 (torusMeasure d)).toReal = ∫ x in unitCube d, |f x| := by
    have hel : eLpNorm f 1 (torusMeasure d) = ENNReal.ofReal (∫ x in unitCube d, |f x|) := by
      rw [eLpNorm_one_eq_lintegral_eNorm, ← torusMeasure_eq,
        ofReal_integral_eq_lintegral_ofReal h1.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
      · refine lintegral_congr fun x ↦ ?_
        rw [← ofReal_norm, Real.norm_eq_abs]
      · exact hf.aestronglyMeasurable
    rw [hel, ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦
      abs_nonneg _)]
  rw [← h1eq]
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hle

private lemma tendsto_abs_integral_sub_of_L1 {d : ℕ} {f : ℕ → Euc d → ℝ} {fStar g : Euc d → ℝ}
    {M : ℝ} (_hM : 0 ≤ M) (hf_int : ∀ j, Integrable (f j) (torusMeasure d))
    (hfStar_int : Integrable fStar (torusMeasure d))
    (hg : IsPeriodicContDiff 0 g) (hg_bd : ∀ x : Euc d, |g x| ≤ M)
    (htend : Tendsto (fun j ↦ ∫ x in unitCube d, |fStar x - f j x|) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x in unitCube d, (fStar x - f j x) * g x) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun j ↦ ?_) (by simpa only [mul_zero] using htend.const_mul M))
  rw [Real.norm_eq_abs, ← torusMeasure_eq]
  have hi_mul : Integrable (fun x ↦ (fStar x - f j x) * g x) (torusMeasure d) := by
    have heq : (fun x ↦ (fStar x - f j x) * g x) = fun x ↦ g x * (fStar x - f j x) :=
      funext fun _ ↦ mul_comm _ _
    rw [heq]
    exact integrable_periodicContDiff_smul hg (hfStar_int.sub (hf_int j))
  calc |∫ x, (fStar x - f j x) * g x ∂torusMeasure d|
      ≤ ∫ x, |(fStar x - f j x) * g x| ∂torusMeasure d := abs_integral_le_integral_abs
    _ ≤ ∫ x, M * |fStar x - f j x| ∂torusMeasure d := by
        refine integral_mono hi_mul.abs ((hfStar_int.sub (hf_int j)).abs.const_mul M) fun x ↦ ?_
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hg_bd x) (abs_nonneg _)
    _ = M * ∫ x in unitCube d, |fStar x - f j x| := by
        rw [integral_const_mul, torusMeasure_eq]

private lemma tendsto_abs_integral_sub_of_L2 {d : ℕ} {f : ℕ → Euc d → ℝ} {fStar g : Euc d → ℝ}
    {M : ℝ} (hM : 0 ≤ M)
    (hf_mem : ∀ j, MemLp (f j) 2 (torusMeasure d)) (hfStar_mem : MemLp fStar 2 (torusMeasure d))
    (hg : IsPeriodicContDiff 0 g) (hg_bd : ∀ x : Euc d, |g x| ≤ M)
    (htend : Tendsto (fun j ↦ (hf_mem j).toLp (f j)) atTop (𝓝 (hfStar_mem.toLp fStar))) :
    Tendsto (fun j ↦ ∫ x in unitCube d, (fStar x - f j x) * g x) atTop (𝓝 0) := by
  have htend_norm : Tendsto (fun j ↦ ‖hfStar_mem.toLp fStar - (hf_mem j).toLp (f j)‖)
      atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := hfStar_mem.toLp fStar)).sub htend
    rw [sub_self] at hsub
    simpa only [norm_zero] using hsub.norm
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun j ↦ ?_) (by simpa only [mul_zero] using htend_norm.const_mul M))
  rw [Real.norm_eq_abs, ← torusMeasure_eq]
  have hf_sub : MemLp (fun x ↦ fStar x - f j x) 2 (torusMeasure d) := hfStar_mem.sub (hf_mem j)
  have hf_sub_int : Integrable (fun x ↦ fStar x - f j x) (torusMeasure d) :=
    (hf_sub.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  have hi_mul : Integrable (fun x ↦ (fStar x - f j x) * g x) (torusMeasure d) := by
    have heq : (fun x ↦ (fStar x - f j x) * g x) = fun x ↦ g x * (fStar x - f j x) :=
      funext fun _ ↦ mul_comm _ _
    rw [heq]
    exact integrable_periodicContDiff_smul hg hf_sub_int
  have hnorm_eq : (eLpNorm (fun x ↦ fStar x - f j x) 2 (torusMeasure d)).toReal =
      ‖hfStar_mem.toLp fStar - (hf_mem j).toLp (f j)‖ := by
    rw [Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (hfStar_mem.toLp fStar) ((hf_mem j).toLp (f j)),
      hfStar_mem.coeFn_toLp, (hf_mem j).coeFn_toLp] with x hs hx1 hx2
    rw [hs, Pi.sub_apply, hx1, hx2]
  calc |∫ x, (fStar x - f j x) * g x ∂torusMeasure d|
      ≤ ∫ x, |(fStar x - f j x) * g x| ∂torusMeasure d := abs_integral_le_integral_abs
    _ ≤ ∫ x, M * |fStar x - f j x| ∂torusMeasure d := by
        refine integral_mono hi_mul.abs (hf_sub_int.abs.const_mul M) fun x ↦ ?_
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hg_bd x) (abs_nonneg _)
    _ = M * ∫ x in unitCube d, |fStar x - f j x| := by rw [integral_const_mul, torusMeasure_eq]
    _ ≤ M * (eLpNorm (fun x ↦ fStar x - f j x) 2 (torusMeasure d)).toReal :=
        mul_le_mul_of_nonneg_left (integral_abs_le_eLpNorm_two hf_sub) hM
    _ = M * ‖hfStar_mem.toLp fStar - (hf_mem j).toLp (f j)‖ := by rw [hnorm_eq]

/-- **Theorem 5.7 (`\label{Th:IR}` — Improved Regularity)**: under the hypotheses of Problem 4
and `‖∇ a‖_{L^∞(𝕋^d)} < 1`, there exists a weak solution `(m_t, u_t)` to Problem 4 with
`∫ m_t = 1`, `u_t ∈ W^{1,2}(𝕋^d)`, `√m_t ∈ W^{1,2}(𝕋^d)`, and the sharp Sobolev integrability
`m_t ∈ L^{d/(d-2)}(𝕋^d)` if `2 < d`, and `m_t ∈ L^q(𝕋^d)` for all finite `q` if `d ≤ 2`. -/
theorem theorem_5_7_improved_regularity {d : ℕ} (P : LogQuadraticProblem d)
    (ha_grad : ∀ x : Euc d, ‖∇ P.a x‖ < 1) :
    ∃ m_t u_t : Euc d → ℝ,
      IsQuadraticWeakSol P.toQuadratic 1 2 m_t u_t ∧
      (∫ x in unitCube d, m_t x = 1) ∧
      MemPeriodicW1p 2 (fun x ↦ Real.sqrt (m_t x)) ∧
      (2 < d → MemLp m_t (ENNReal.ofReal ((d : ℝ) / ((d : ℝ) - 2))) (torusMeasure d)) ∧
      (d ≤ 2 → ∀ q : ℝ≥0, MemLp m_t (q : ℝ≥0∞) (torusMeasure d)) := by
  let k : ℕ := d + 2
  have hk : d + 4 < 4 * k := by dsimp only [k]; omega
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  let q0 : ℝ := (d : ℝ) + 1
  have hq0 : (d : ℝ) < q0 := by dsimp only [q0]; linarith
  have hq0_pos : 0 < q0 := by dsimp only [q0]; positivity
  let σ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hσ_mem : ∀ n : ℕ, σ n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    dsimp only [σ]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let β : ℕ → ℝ → ℝ := fun n ↦ betaSigma (σ n) q0
  have hβ : ∀ n : ℕ, IsAdmissiblePenalty (σ n) q0 (β n) :=
    fun n ↦ isAdmissiblePenalty_betaSigma (hσ_mem n).1 hq0_pos
  have hex : ∀ n : ℕ, ∃ m u : Euc d → ℝ, IsRegularizedClassicalSol P k (σ n) (β n) m u :=
    fun n ↦ exists_regularized_classical_sol hk P (hσ_mem n) hq0 (hβ n)
  choose mSeq uSeq hsol using hex
  obtain ⟨C, hC_pos, hC_bd⟩ := corollary_5_6_uniform_W12_bounds P ha_grad
  let wSeq : ℕ → Euc d → ℝ := fun n x ↦ Real.sqrt (mSeq n x)
  have hbounds : ∀ n : ℕ,
      MemPeriodicW1p 2 (wSeq n) ∧ MemPeriodicW1p 2 (uSeq n) ∧
      periodicW1pNorm d 2 (wSeq n) + periodicW1pNorm d 2 (uSeq n) ≤ C :=
    fun n ↦ hC_bd k hk1 (hσ_mem n) (hβ n) (hsol n)
  have hw_W12 : ∀ n : ℕ, MemPeriodicW1p 2 (wSeq n) := fun n ↦ (hbounds n).1
  have hu_W12 : ∀ n : ℕ, MemPeriodicW1p 2 (uSeq n) := fun n ↦ (hbounds n).2.1
  have hw_energy : ∀ n : ℕ,
      ∫ x in unitCube d, wSeq n x ^ 2 + ‖periodicWeakGrad (wSeq n) x‖ ^ 2 ≤ C ^ 2 := fun n ↦ by
    have h1 := integral_sq_add_grad_le_periodicW1pNorm_sq (hw_W12 n)
    have h2 : periodicW1pNorm d 2 (wSeq n) ≤ C := by
      have hnn := periodicW1pNorm_nonneg d 2 (uSeq n)
      linarith [(hbounds n).2.2]
    have hnn_w := periodicW1pNorm_nonneg d 2 (wSeq n)
    exact h1.trans (pow_le_pow_left₀ hnn_w h2 2)
  have hu_energy : ∀ n : ℕ,
      ∫ x in unitCube d, uSeq n x ^ 2 + ‖periodicWeakGrad (uSeq n) x‖ ^ 2 ≤ C ^ 2 := fun n ↦ by
    have h1 := integral_sq_add_grad_le_periodicW1pNorm_sq (hu_W12 n)
    have h2 : periodicW1pNorm d 2 (uSeq n) ≤ C := by
      have hnn := periodicW1pNorm_nonneg d 2 (wSeq n)
      linarith [(hbounds n).2.2]
    have hnn_u := periodicW1pNorm_nonneg d 2 (uSeq n)
    exact h1.trans (pow_le_pow_left₀ hnn_u h2 2)
  obtain ⟨wStar, hwStar_W12, φ₁, hφ₁_mono, hw₁_tend, _, _⟩ :=
    rellich_kondrachov_W12 hw_W12 hw_energy
  obtain ⟨u_t, hu_t_W12, φ₂, hφ₂_mono, hu_tend, _, _⟩ :=
    rellich_kondrachov_W12 (fun j ↦ hu_W12 (φ₁ j)) fun j ↦ hu_energy (φ₁ j)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hw_tend : Tendsto (fun j ↦ (hw_W12 (φ j)).memLp.toLp (wSeq (φ j)))
      atTop (𝓝 (hwStar_W12.memLp.toLp wStar)) :=
    hw₁_tend.comp hφ₂_mono.tendsto_atTop
  have hwStar_nn : ∀ᵐ x ∂torusMeasure d, 0 ≤ wStar x :=
    nonneg_ae_of_tendsto_L2_nonneg (fun j x ↦ Real.sqrt_nonneg _)
      (fun j ↦ (hw_W12 (φ j)).memLp) hwStar_W12.memLp hw_tend
  let wPos : Euc d → ℝ := fun x ↦ max (wStar x) 0
  let m_t : Euc d → ℝ := fun x ↦ (wPos x) ^ 2
  have hwPos_ae : wPos =ᵐ[torusMeasure d] wStar := by
    filter_upwards [hwStar_nn] with x hx
    exact max_eq_left hx
  have hsqrt_m_t_eq : (fun x ↦ Real.sqrt (m_t x)) = wPos :=
    funext fun x ↦ Real.sqrt_sq (le_max_right _ _)
  have hsqrt_m_t_W12 : MemPeriodicW1p 2 (fun x ↦ Real.sqrt (m_t x)) := by
    rw [hsqrt_m_t_eq]
    exact hwStar_W12.ae_eq hwPos_ae.symm
  have hwPos_mem2 : MemLp wPos 2 (torusMeasure d) := by
    rw [← hsqrt_m_t_eq]
    exact hsqrt_m_t_W12.memLp
  have hm_t_mem1 : MemLp m_t 1 (torusMeasure d) :=
    memLp_sq_of_memLp_two_mul (by simpa only [mul_one] using hwPos_mem2)
  have hm_t_nn : ∀ᵐ x ∂torusMeasure d, 0 ≤ m_t x :=
    ae_of_all _ fun x ↦ sq_nonneg _
  have hm_conv_L1 : Tendsto (fun j ↦ ∫ x in unitCube d, |m_t x - mSeq (φ j) x|) atTop (𝓝 0) := by
    have hw_diff_tend : Tendsto
        (fun j ↦ ‖hwPos_mem2.toLp wPos - (hw_W12 (φ j)).memLp.toLp (wSeq (φ j))‖)
        atTop (𝓝 0) := by
      have hlp_eq : hwPos_mem2.toLp wPos = hwStar_W12.memLp.toLp wStar :=
        toLp_congr_ae hwPos_mem2 hwStar_W12.memLp hwPos_ae
      rw [hlp_eq]
      have hsub := (tendsto_const_nhds (x := hwStar_W12.memLp.toLp wStar)).sub hw_tend
      rw [sub_self] at hsub
      simpa only [norm_zero] using hsub.norm
    have hbd_w : ∀ j : ℕ, (eLpNorm (wSeq (φ j)) 2 (torusMeasure d)).toReal ≤ C := fun j ↦ by
      have hnn := periodicW1pNorm_nonneg d 2 (uSeq (φ j))
      have hnn2 : 0 ≤ (eLpNorm (periodicWeakGrad (wSeq (φ j))) 2 (torusMeasure d)).toReal :=
        ENNReal.toReal_nonneg
      have h3 := (hbounds (φ j)).2.2
      conv_lhs at h3 => rw [periodicW1pNorm_def]
      linarith
    have hCw : (eLpNorm wPos 2 (torusMeasure d)).toReal ≤ C := by
      have hsq_le : ‖hwPos_mem2.toLp wPos‖ = ‖hwStar_W12.memLp.toLp wStar‖ := by
        rw [toLp_congr_ae hwPos_mem2 hwStar_W12.memLp hwPos_ae]
      have hlim_norm : Tendsto (fun j ↦ ‖(hw_W12 (φ j)).memLp.toLp (wSeq (φ j))‖)
          atTop (𝓝 ‖hwStar_W12.memLp.toLp wStar‖) := hw_tend.norm
      have hbd_seq : ∀ j : ℕ, ‖(hw_W12 (φ j)).memLp.toLp (wSeq (φ j))‖ ≤ C := fun j ↦ by
        rw [Lp.norm_def, show eLpNorm ((hw_W12 (φ j)).memLp.toLp (wSeq (φ j))) 2
            (torusMeasure d) = eLpNorm (wSeq (φ j)) 2 (torusMeasure d) from
          eLpNorm_congr_ae (hw_W12 (φ j)).memLp.coeFn_toLp]
        exact hbd_w j
      have hnorm_pos : (eLpNorm wPos 2 (torusMeasure d)).toReal = ‖hwPos_mem2.toLp wPos‖ := by
        rw [Lp.norm_def]
        exact congrArg ENNReal.toReal (eLpNorm_congr_ae hwPos_mem2.coeFn_toLp.symm)
      rw [hnorm_pos, hsq_le]
      exact le_of_tendsto hlim_norm (Eventually.of_forall hbd_seq)
    refine squeeze_zero (fun _ ↦ setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦
        abs_nonneg _) (fun j ↦ ?_)
      (by simpa only [zero_mul] using hw_diff_tend.mul_const (2 * C))
    have hm_sq : ∀ x : Euc d, m_t x - mSeq (φ j) x =
        (wPos x - wSeq (φ j) x) * (wPos x + wSeq (φ j) x) := fun x ↦ by
      dsimp only [m_t, wSeq]
      conv_lhs => rw [← Real.sq_sqrt ((hsol (φ j)).2.2.1 x).le]
      ring
    have hdiff_mem : MemLp (fun x ↦ wPos x - wSeq (φ j) x) 2 (torusMeasure d) :=
      hwPos_mem2.sub (hw_W12 (φ j)).memLp
    have hsum_mem : MemLp (fun x ↦ wPos x + wSeq (φ j) x) 2 (torusMeasure d) :=
      hwPos_mem2.add (hw_W12 (φ j)).memLp
    have hcs := integral_norm_mul_le_of_holder (by rw [Real.holderConjugate_iff]; norm_num :
        (2 : ℝ).HolderConjugate 2) (by simpa only [ENNReal.ofReal_ofNat] using hdiff_mem)
      (by simpa only [ENNReal.ofReal_ofNat] using hsum_mem)
    have hL2_diff : (eLpNorm (fun x ↦ wPos x - wSeq (φ j) x) (ENNReal.ofReal 2)
        (torusMeasure d)).toReal =
        ‖hwPos_mem2.toLp wPos - (hw_W12 (φ j)).memLp.toLp (wSeq (φ j))‖ := by
      rw [ENNReal.ofReal_ofNat, Lp.norm_def]
      refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
      filter_upwards [Lp.coeFn_sub (hwPos_mem2.toLp wPos) ((hw_W12 (φ j)).memLp.toLp (wSeq (φ j))),
        hwPos_mem2.coeFn_toLp, (hw_W12 (φ j)).memLp.coeFn_toLp] with x hs hx1 hx2
      rw [hs, Pi.sub_apply, hx1, hx2]
    have hL2_sum : (eLpNorm (fun x ↦ wPos x + wSeq (φ j) x) (ENNReal.ofReal 2)
        (torusMeasure d)).toReal ≤ 2 * C := by
      rw [ENNReal.ofReal_ofNat]
      have htri : eLpNorm (fun x ↦ wPos x + wSeq (φ j) x) 2 (torusMeasure d) ≤
          eLpNorm wPos 2 (torusMeasure d) + eLpNorm (wSeq (φ j)) 2 (torusMeasure d) :=
        eLpNorm_add_le (by norm_num)
      have hlt1 := hwPos_mem2.eLpNorm_lt_top.ne
      have hlt2 := (hw_W12 (φ j)).memLp.eLpNorm_lt_top.ne
      have hto : (eLpNorm (fun x ↦ wPos x + wSeq (φ j) x) 2 (torusMeasure d)).toReal ≤
          (eLpNorm wPos 2 (torusMeasure d)).toReal +
          (eLpNorm (wSeq (φ j)) 2 (torusMeasure d)).toReal := by
        rw [← ENNReal.toReal_add hlt1 hlt2]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hlt1, hlt2⟩) htri
      have hbdj := hbd_w j
      linarith
    have hnorm_eq : ∫ x in unitCube d, |m_t x - mSeq (φ j) x| =
        ∫ x, ‖(wPos x - wSeq (φ j) x) * (wPos x + wSeq (φ j) x)‖ ∂torusMeasure d := by
      rw [torusMeasure_eq]
      exact setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ by
        rw [hm_sq x, Real.norm_eq_abs]
    rw [hnorm_eq]
    refine hcs.trans ?_
    rw [hL2_diff]
    exact mul_le_mul_of_nonneg_left hL2_sum (norm_nonneg _)
  have hσ_tend : Tendsto (fun j ↦ σ (φ j)) atTop (𝓝 0) := by
    have hφ_tend : Tendsto φ atTop atTop := (hφ₁_mono.comp hφ₂_mono).tendsto_atTop
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact hdiv.comp hφ_tend
  have hu_L1_bd : ∀ j : ℕ, ∫ x in unitCube d, |uSeq (φ j) x| ≤ C := fun j ↦ by
    have h2 := integral_abs_le_eLpNorm_two (hu_W12 (φ j)).memLp
    have h3 : (eLpNorm (uSeq (φ j)) 2 (torusMeasure d)).toReal ≤ C := by
      have hbd := (hbounds (φ j)).2.2
      have hnn := periodicW1pNorm_nonneg d 2 (wSeq (φ j))
      have hnn2 : 0 ≤ (eLpNorm (periodicWeakGrad (uSeq (φ j))) 2 (torusMeasure d)).toReal :=
        ENNReal.toReal_nonneg
      conv_lhs at hbd => rw [add_comm, periodicW1pNorm_def]
      linarith
    exact h2.trans h3
  have hmass : ∫ x in unitCube d, m_t x = 1 := by
    have hmass_j : ∀ j : ℕ,
        (∫ x in unitCube d, mSeq (φ j) x) + σ (φ j) * (∫ x in unitCube d, uSeq (φ j) x) = 1 :=
      fun j ↦ integral_regularized_eq2_mass hk1 (hsol (φ j))
    have hm_int_tend : Tendsto (fun j ↦ ∫ x in unitCube d, mSeq (φ j) x) atTop
        (𝓝 (∫ x in unitCube d, m_t x)) := by
      refine tendsto_sub_nhds_zero_iff.mp ?_
      have heq_s : ∀ j, (∫ x in unitCube d, mSeq (φ j) x) - (∫ x in unitCube d, m_t x) =
          -(∫ x in unitCube d, (m_t x - mSeq (φ j) x)) := fun j ↦ by
        have hi_m : Integrable m_t (torusMeasure d) := hm_t_mem1.integrable le_rfl
        have hi_j : Integrable (mSeq (φ j)) (torusMeasure d) :=
          (isPer_coe 0 (hsol (φ j)).1).integrable
        rw [integral_sub_unitCube hi_m hi_j]
        ring
      simp_rw [heq_s]
      rw [← neg_zero]
      refine Tendsto.neg (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
        (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hm_conv_L1))
      rw [Real.norm_eq_abs, ← torusMeasure_eq]
      exact abs_integral_le_integral_abs
    have hσu_tend : Tendsto (fun j ↦ σ (φ j) * ∫ x in unitCube d, uSeq (φ j) x) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ ?_) (by simpa only [zero_mul] using hσ_tend.mul_const C))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hσ_mem (φ j)).1]
      refine mul_le_mul_of_nonneg_left ?_ (hσ_mem (φ j)).1.le
      have h1 : |∫ x in unitCube d, uSeq (φ j) x| ≤ ∫ x in unitCube d, |uSeq (φ j) x| := by
        rw [← torusMeasure_eq]
        exact abs_integral_le_integral_abs
      exact h1.trans (hu_L1_bd j)
    have h1 := hm_int_tend.add hσu_tend
    rw [add_zero] at h1
    have hconst : (fun j ↦ (∫ x in unitCube d, mSeq (φ j) x) +
        σ (φ j) * (∫ x in unitCube d, uSeq (φ j) x)) = fun _ ↦ (1 : ℝ) := funext hmass_j
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hweak_ineq : ∀ (η v : Euc d → ℝ),
      IsPeriodicContDiff ∞ η → (∀ x : Euc d, η x ∈ P.toQuadratic.E.set) →
      IsPeriodicContDiff ∞ v →
      0 ≤ ∫ x in unitCube d,
        ((η x - m_t x) * (-v x + spatialDiv (fun y ↦ P.toQuadratic.a y • ∇ v y) x -
            ⟪P.toQuadratic.b x, ∇ v x⟫_ℝ - ‖∇ v x‖ ^ 2 / 2 + P.toQuadratic.F x (η x)) +
          (v x - u_t x) * (η x - 1 - spatialDiv (fun y ↦ P.toQuadratic.a y • ∇ η y) x -
            spatialDiv (fun y ↦ η y • P.toQuadratic.b y) x -
            spatialDiv (fun y ↦ η y • ∇ v y) x)) := by
    intro η v hη hη_E hv
    have hη_pos : ∀ x : Euc d, 0 < η x := fun x ↦ by simpa using hη_E x
    obtain ⟨cη, hcη_pos, hcη_le⟩ := uniform_pos_min_of_isPeriodicContDiff (isPer_coe 0 hη) hη_pos
    let F₁ : Euc d → ℝ := fun x ↦
      -v x + spatialDiv (fun y ↦ P.a y • ∇ v y) x - ⟪P.b x, ∇ v x⟫_ℝ -
        ‖∇ v x‖ ^ 2 / 2 - P.V x + Real.log (η x)
    let F₂ : Euc d → ℝ := fun x ↦
      η x - 1 - spatialDiv (fun y ↦ P.a y • ∇ η y) x -
        spatialDiv (fun y ↦ η y • P.b y) x - spatialDiv (fun y ↦ η y • ∇ v y) x
    let R₁ : Euc d → ℝ := fun x ↦ η x + iterLaplacian (2 * k) η x
    let R₂ : Euc d → ℝ := fun x ↦ v x + iterLaplacian (2 * k) v x
    have hF₁_cd : IsPeriodicContDiff 0 F₁ := by
      have hv0 := isPer_coe 0 hv
      have hd1 :=
        (isPer_coe 1 (isPer_top_smul_vec P.ha (isPer_top_gradient hv))).spatialDiv_of_one
      have hbv := (isPer_coe 0 P.hb).inner (isPer_coe 0 (isPer_top_gradient hv))
      have hsq := isPer_top_normSq (isPer_top_gradient hv)
      have hsq0 : IsPeriodicContDiff 0 (fun x ↦ ‖∇ v x‖ ^ 2 / 2) :=
        ⟨(isPer_coe 0 hsq).1.div_const 2, fun x l ↦ congrArg (· / 2) (hsq.2 x l)⟩
      exact (((((hv0.neg.add hd1).sub hbv).sub hsq0).sub (isPer_coe 0 P.hV)).add
        (isPer_coe 0 (isPer_top_log hη hη_pos)))
    have hF₂_cd : IsPeriodicContDiff 0 F₂ := by
      have hc1 : IsPeriodicContDiff 0 (fun _ : Euc d ↦ (1 : ℝ)) :=
        ⟨contDiff_const, IsUnitPeriodic.const 1⟩
      have hd1 :=
        (isPer_coe 1 (isPer_top_smul_vec P.ha (isPer_top_gradient hη))).spatialDiv_of_one
      have hd2 := (isPer_coe 1 (isPer_top_smul_vec hη P.hb)).spatialDiv_of_one
      have hd3 :=
        (isPer_coe 1 (isPer_top_smul_vec hη (isPer_top_gradient hv))).spatialDiv_of_one
      exact ((((isPer_coe 0 hη).sub hc1).sub hd1).sub hd2).sub hd3
    have hR₁_cd : IsPeriodicContDiff 0 R₁ :=
      (isPer_coe 0 hη).add (isPer_coe 0 (isPer_top_iterLaplacian (2 * k) hη))
    have hR₂_cd : IsPeriodicContDiff 0 R₂ :=
      (isPer_coe 0 hv).add (isPer_coe 0 (isPer_top_iterLaplacian (2 * k) hv))
    obtain ⟨M₁, hM₁0, hM₁⟩ := hF₁_cd.bounded
    obtain ⟨M₂, hM₂0, hM₂⟩ := hF₂_cd.bounded
    obtain ⟨NR₁, hNR₁0, hNR₁⟩ := hR₁_cd.bounded
    obtain ⟨NR₂, hNR₂0, hNR₂⟩ := hR₂_cd.bounded
    let target : ℝ := ∫ x in unitCube d, ((η x - m_t x) * F₁ x + (v x - u_t x) * F₂ x)
    let e₁ : ℕ → ℝ := fun j ↦ ∫ x in unitCube d, (m_t x - mSeq (φ j) x) * F₁ x
    let e₂ : ℕ → ℝ := fun j ↦ ∫ x in unitCube d, (u_t x - uSeq (φ j) x) * F₂ x
    let e₃ : ℕ → ℝ := fun j ↦ σ (φ j) * ∫ x in unitCube d, (η x - mSeq (φ j) x) * R₁ x
    let e₄ : ℕ → ℝ := fun j ↦ σ (φ j) * ∫ x in unitCube d, (v x - uSeq (φ j) x) * R₂ x
    have hm_t_int : Integrable m_t (torusMeasure d) := hm_t_mem1.integrable le_rfl
    have he₁_tend : Tendsto e₁ atTop (𝓝 0) :=
      tendsto_abs_integral_sub_of_L1 hM₁0 (fun j ↦ (isPer_coe 0 (hsol (φ j)).1).integrable)
        hm_t_int hF₁_cd (fun x ↦ by simpa [Real.norm_eq_abs] using hM₁ x) hm_conv_L1
    have he₂_tend : Tendsto e₂ atTop (𝓝 0) :=
      tendsto_abs_integral_sub_of_L2 hM₂0 (fun j ↦ (hu_W12 (φ j)).memLp) hu_t_W12.memLp
        hF₂_cd (fun x ↦ by simpa [Real.norm_eq_abs] using hM₂ x) hu_tend
    obtain ⟨Nη, hNη0, hNη⟩ := (isPer_coe 0 hη).bounded
    obtain ⟨Nv, hNv0, hNv⟩ := (isPer_coe 0 hv).bounded
    have he₃_tend : Tendsto e₃ atTop (𝓝 0) := by
      have hm_int_bd : ∀ j : ℕ, |∫ x in unitCube d, (η x - mSeq (φ j) x) * R₁ x| ≤
          NR₁ * (Nη + (1 + C)) := fun j ↦ by
        have hnn_j : ∀ x, 0 ≤ mSeq (φ j) x := fun x ↦ ((hsol (φ j)).2.2.1 x).le
        have hj_m : ∫ x in unitCube d, mSeq (φ j) x ≤ 1 + C := by
          have hm2 := integral_regularized_eq2_mass hk1 (hsol (φ j))
          have hσu_le : |σ (φ j) * ∫ x in unitCube d, uSeq (φ j) x| ≤ C := by
            rw [abs_mul, abs_of_pos (hσ_mem (φ j)).1]
            have h1 : |∫ x in unitCube d, uSeq (φ j) x| ≤ ∫ x in unitCube d, |uSeq (φ j) x| := by
              rw [← torusMeasure_eq]
              exact abs_integral_le_integral_abs
            calc σ (φ j) * |∫ x in unitCube d, uSeq (φ j) x|
                ≤ 1 * C := mul_le_mul (hσ_mem (φ j)).2.le (h1.trans (hu_L1_bd j))
                  (abs_nonneg _) zero_le_one
              _ = C := one_mul C
          linarith [abs_le.mp hσu_le]
        have hi_j : Integrable (fun x ↦ (η x - mSeq (φ j) x) * R₁ x) (torusMeasure d) :=
          (((isPer_coe 0 hη).sub (isPer_coe 0 (hsol (φ j)).1)).mul hR₁_cd).integrable
        have hi_bd : Integrable (fun x ↦ NR₁ * (Nη + mSeq (φ j) x)) (torusMeasure d) :=
          ((integrable_const Nη).add (isPer_coe 0 (hsol (φ j)).1).integrable).const_mul NR₁
        rw [← torusMeasure_eq]
        calc |∫ x, (η x - mSeq (φ j) x) * R₁ x ∂torusMeasure d|
            ≤ ∫ x, |(η x - mSeq (φ j) x) * R₁ x| ∂torusMeasure d := abs_integral_le_integral_abs
          _ ≤ ∫ x, NR₁ * (Nη + mSeq (φ j) x) ∂torusMeasure d := by
              refine integral_mono hi_j.abs hi_bd fun x ↦ ?_
              rw [abs_mul, mul_comm]
              have hηx : |η x| ≤ Nη := by simpa [Real.norm_eq_abs] using hNη x
              have hRx : |R₁ x| ≤ NR₁ := by simpa [Real.norm_eq_abs] using hNR₁ x
              have hsub_le : |η x - mSeq (φ j) x| ≤ Nη + mSeq (φ j) x :=
                (abs_sub _ _).trans (by rw [abs_of_nonneg (hnn_j x)]; linarith)
              exact mul_le_mul hRx hsub_le (abs_nonneg _) hNR₁0
          _ = NR₁ * (Nη + ∫ x in unitCube d, mSeq (φ j) x) := by
              rw [torusMeasure_eq, integral_const_mul_unitCube,
                integral_add_unitCube (integrable_const_unitCube _)
                  (isPer_coe 0 (hsol (φ j)).1).integrable,
                integral_const_unitCube]
          _ ≤ NR₁ * (Nη + (1 + C)) := mul_le_mul_of_nonneg_left (by linarith) hNR₁0
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ ?_) (by simpa only [zero_mul] using
          hσ_tend.mul_const (NR₁ * (Nη + (1 + C)))))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hσ_mem (φ j)).1]
      exact mul_le_mul_of_nonneg_left (hm_int_bd j) (hσ_mem (φ j)).1.le
    have he₄_tend : Tendsto e₄ atTop (𝓝 0) := by
      have hu_int_bd : ∀ j : ℕ, |∫ x in unitCube d, (v x - uSeq (φ j) x) * R₂ x| ≤
          NR₂ * (Nv + C) := fun j ↦ by
        have hi_j : Integrable (fun x ↦ (v x - uSeq (φ j) x) * R₂ x) (torusMeasure d) :=
          (((isPer_coe 0 hv).sub (isPer_coe 0 (hsol (φ j)).2.1)).mul hR₂_cd).integrable
        have hi_bd : Integrable (fun x ↦ NR₂ * (Nv + |uSeq (φ j) x|)) (torusMeasure d) :=
          ((integrable_const Nv).add
            (isPer_coe 0 (hsol (φ j)).2.1).integrable.abs).const_mul NR₂
        rw [← torusMeasure_eq]
        calc |∫ x, (v x - uSeq (φ j) x) * R₂ x ∂torusMeasure d|
            ≤ ∫ x, |(v x - uSeq (φ j) x) * R₂ x| ∂torusMeasure d := abs_integral_le_integral_abs
          _ ≤ ∫ x, NR₂ * (Nv + |uSeq (φ j) x|) ∂torusMeasure d := by
              refine integral_mono hi_j.abs hi_bd fun x ↦ ?_
              rw [abs_mul, mul_comm]
              have hvx : |v x| ≤ Nv := by simpa [Real.norm_eq_abs] using hNv x
              have hRx : |R₂ x| ≤ NR₂ := by simpa [Real.norm_eq_abs] using hNR₂ x
              have hsub_le : |v x - uSeq (φ j) x| ≤ Nv + |uSeq (φ j) x| :=
                (abs_sub _ _).trans (by linarith)
              exact mul_le_mul hRx hsub_le (abs_nonneg _) hNR₂0
          _ = NR₂ * (Nv + ∫ x in unitCube d, |uSeq (φ j) x|) := by
              rw [torusMeasure_eq, integral_const_mul_unitCube,
                integral_add_unitCube (integrable_const_unitCube _)
                  (isPer_coe 0 (hsol (φ j)).2.1).integrable.abs,
                integral_const_unitCube]
          _ ≤ NR₂ * (Nv + C) := mul_le_mul_of_nonneg_left (by linarith [hu_L1_bd j]) hNR₂0
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ ?_) (by simpa only [zero_mul] using hσ_tend.mul_const (NR₂ * (Nv + C))))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hσ_mem (φ j)).1]
      exact mul_le_mul_of_nonneg_left (hu_int_bd j) (hσ_mem (φ j)).1.le
    have hsum_tend : Tendsto (fun j ↦ target + e₁ j + e₂ j + e₃ j + e₄ j) atTop
        (𝓝 target) := by
      have h := ((((tendsto_const_nhds (x := target)).add he₁_tend).add he₂_tend).add
        he₃_tend).add he₄_tend
      simpa only [add_zero] using h
    have hev_nn : ∀ᶠ j in atTop, 0 ≤ target + e₁ j + e₂ j + e₃ j + e₄ j := by
      have hσ_ev : ∀ᶠ j in atTop, σ (φ j) < cη :=
        hσ_tend.eventually (gt_mem_nhds hcη_pos)
      refine hσ_ev.mono fun j hj_lt ↦ ?_
      have hbeta_η : ∀ x : Euc d, β (φ j) (η x) = 0 := fun x ↦
        (hβ (φ j)).2.2.2.2 (η x) (hj_lt.le.trans (hcη_le x))
      have hminty := regularized_minty_ineq (hσ_mem (φ j)).1 (hβ (φ j)) (hsol (φ j)) hη hη_pos hv
      have hrewrite :
          (∫ x in unitCube d,
            ((η x - mSeq (φ j) x) * (-v x + spatialDiv (fun y ↦ P.a y • ∇ v y) x -
                ⟪P.b x, ∇ v x⟫_ℝ - ‖∇ v x‖ ^ 2 / 2 - P.V x + Real.log (η x)) +
              (η x - mSeq (φ j) x) * (σ (φ j) * (η x + iterLaplacian (2 * k) η x) +
                β (φ j) (η x)) +
              (v x - uSeq (φ j) x) * (σ (φ j) * (v x + iterLaplacian (2 * k) v x)) +
              (v x - uSeq (φ j) x) * (η x - 1 - spatialDiv (fun y ↦ P.a y • ∇ η y) x -
                spatialDiv (fun y ↦ η y • P.b y) x - spatialDiv (fun y ↦ η y • ∇ v y) x))) =
          target + e₁ j + e₂ j + e₃ j + e₄ j := by
        have hm1 := hm_t_int.sub (isPer_coe 0 (hsol (φ j)).1).integrable
        have hu1 := ((hu_t_W12.memLp.mono_exponent
            (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl).sub
          (isPer_coe 0 (hsol (φ j)).2.1).integrable
        have hiT1 : Integrable (fun x ↦ (η x - m_t x) * F₁ x) (torusMeasure d) := by
          have heq : (fun x ↦ (η x - m_t x) * F₁ x) = fun x ↦ F₁ x * (η x - m_t x) :=
            funext fun _ ↦ mul_comm _ _
          rw [heq]
          exact integrable_periodicContDiff_smul hF₁_cd
            ((isPer_coe 0 hη).integrable.sub hm_t_int)
        have hiT2 : Integrable (fun x ↦ (v x - u_t x) * F₂ x) (torusMeasure d) := by
          have heq : (fun x ↦ (v x - u_t x) * F₂ x) = fun x ↦ F₂ x * (v x - u_t x) :=
            funext fun _ ↦ mul_comm _ _
          rw [heq]
          exact integrable_periodicContDiff_smul hF₂_cd
            ((isPer_coe 0 hv).integrable.sub
              ((hu_t_W12.memLp.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl))
        have hiE1 : Integrable (fun x ↦ (m_t x - mSeq (φ j) x) * F₁ x) (torusMeasure d) := by
          have heq : (fun x ↦ (m_t x - mSeq (φ j) x) * F₁ x) =
              fun x ↦ F₁ x * (m_t x - mSeq (φ j) x) := funext fun _ ↦ mul_comm _ _
          rw [heq]
          exact integrable_periodicContDiff_smul hF₁_cd hm1
        have hiE2 : Integrable (fun x ↦ (u_t x - uSeq (φ j) x) * F₂ x) (torusMeasure d) := by
          have heq : (fun x ↦ (u_t x - uSeq (φ j) x) * F₂ x) =
              fun x ↦ F₂ x * (u_t x - uSeq (φ j) x) := funext fun _ ↦ mul_comm _ _
          rw [heq]
          exact integrable_periodicContDiff_smul hF₂_cd hu1
        have hiE3 : Integrable (fun x ↦ σ (φ j) * ((η x - mSeq (φ j) x) * R₁ x))
            (torusMeasure d) :=
          ((((isPer_coe 0 hη).sub (isPer_coe 0 (hsol (φ j)).1)).mul hR₁_cd).integrable).const_mul _
        have hiE4 : Integrable (fun x ↦ σ (φ j) * ((v x - uSeq (φ j) x) * R₂ x))
            (torusMeasure d) :=
          ((((isPer_coe 0 hv).sub (isPer_coe 0 (hsol (φ j)).2.1)).mul hR₂_cd).integrable).const_mul
            _
        have hiT12 : Integrable (fun x ↦ (η x - m_t x) * F₁ x + (v x - u_t x) * F₂ x)
            (torusMeasure d) := hiT1.add hiT2
        have hiT12E1 : Integrable (fun x ↦
            ((η x - m_t x) * F₁ x + (v x - u_t x) * F₂ x) +
            (m_t x - mSeq (φ j) x) * F₁ x) (torusMeasure d) := hiT12.add hiE1
        have hiT12E12 : Integrable (fun x ↦
            (((η x - m_t x) * F₁ x + (v x - u_t x) * F₂ x) +
            (m_t x - mSeq (φ j) x) * F₁ x) +
            (u_t x - uSeq (φ j) x) * F₂ x) (torusMeasure d) := hiT12E1.add hiE2
        have hiT12E123 : Integrable (fun x ↦
            ((((η x - m_t x) * F₁ x + (v x - u_t x) * F₂ x) +
            (m_t x - mSeq (φ j) x) * F₁ x) +
            (u_t x - uSeq (φ j) x) * F₂ x) +
            σ (φ j) * ((η x - mSeq (φ j) x) * R₁ x)) (torusMeasure d) := hiT12E12.add hiE3
        have hsplit :
            (∫ x in unitCube d,
              ((η x - mSeq (φ j) x) * (-v x + spatialDiv (fun y ↦ P.a y • ∇ v y) x -
                  ⟪P.b x, ∇ v x⟫_ℝ - ‖∇ v x‖ ^ 2 / 2 - P.V x + Real.log (η x)) +
                (η x - mSeq (φ j) x) * (σ (φ j) * (η x + iterLaplacian (2 * k) η x) +
                  β (φ j) (η x)) +
                (v x - uSeq (φ j) x) * (σ (φ j) * (v x + iterLaplacian (2 * k) v x)) +
                (v x - uSeq (φ j) x) * (η x - 1 - spatialDiv (fun y ↦ P.a y • ∇ η y) x -
                  spatialDiv (fun y ↦ η y • P.b y) x - spatialDiv (fun y ↦ η y • ∇ v y) x))) =
            ∫ x in unitCube d,
              ((((((η x - m_t x) * F₁ x + (v x - u_t x) * F₂ x) +
                (m_t x - mSeq (φ j) x) * F₁ x) +
                (u_t x - uSeq (φ j) x) * F₂ x) +
                σ (φ j) * ((η x - mSeq (φ j) x) * R₁ x)) +
                σ (φ j) * ((v x - uSeq (φ j) x) * R₂ x)) := by
          refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
          dsimp only [F₁, F₂, R₁, R₂]
          rw [hbeta_η x, add_zero]
          ring
        dsimp only [target, e₁, e₂, e₃, e₄]
        rw [hsplit, integral_add_unitCube hiT12E123 hiE4, integral_add_unitCube hiT12E12 hiE3,
          integral_add_unitCube hiT12E1 hiE2, integral_add_unitCube hiT12 hiE1,
          integral_add_unitCube hiT1 hiT2, integral_const_mul_unitCube,
          integral_const_mul_unitCube]
      rw [← hrewrite]
      exact hminty
    have htarget_nn : 0 ≤ target := ge_of_tendsto hsum_tend hev_nn
    refine htarget_nn.trans_eq (setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_)
    dsimp only [F₁, F₂, LogQuadraticProblem.toQuadratic_a,
      LogQuadraticProblem.toQuadratic_b, LogQuadraticProblem.toQuadratic_F]
    ring
  refine ⟨m_t, u_t, ⟨?_, ?_, hm_t_nn, hweak_ineq⟩, hmass, hsqrt_m_t_W12, ?_, ?_⟩
  · simpa only [ENNReal.ofReal_one] using hm_t_mem1
  · simpa only [ENNReal.ofReal_ofNat] using hu_t_W12
  · intro hd2
    let qw : ℝ≥0 := ⟨(2 * d : ℝ) / ((d : ℝ) - 2), by
      have hd' : (2 : ℝ) < d := by exact_mod_cast hd2
      positivity⟩
    have hqw_mem : MemLp (fun x ↦ Real.sqrt (m_t x)) (qw : ℝ≥0∞) (torusMeasure d) :=
      hsqrt_m_t_W12.memLp_of_W12 qw (Or.inr le_rfl)
    let p : ℝ≥0 := ⟨(d : ℝ) / ((d : ℝ) - 2), by
      have hd' : (2 : ℝ) < d := by exact_mod_cast hd2
      positivity⟩
    have hp_eq : (2 : ℝ≥0∞) * (p : ℝ≥0∞) = (qw : ℝ≥0∞) := by
      have hcoe : (2 : ℝ≥0) * p = qw := Subtype.ext (by
        change (2 : ℝ) * ((d : ℝ) / ((d : ℝ) - 2)) = 2 * (d : ℝ) / ((d : ℝ) - 2)
        ring)
      rw [← ENNReal.coe_ofNat 2, ← ENNReal.coe_mul, hcoe]
    have hm_p := memLp_sq_of_memLp_two_mul (hp_eq ▸ hqw_mem)
    have hm_sq : (fun x ↦ Real.sqrt (m_t x) ^ 2) = m_t :=
      funext fun x ↦ Real.sq_sqrt (sq_nonneg (max (wStar x) 0))
    rw [hm_sq] at hm_p
    have hofReal : ENNReal.ofReal ((d : ℝ) / ((d : ℝ) - 2)) = (p : ℝ≥0∞) :=
      ENNReal.ofReal_eq_coe_nnreal p.2
    rwa [hofReal]
  · intro hd2 q
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [ENNReal.coe_zero, memLp_zero_iff_aestronglyMeasurable]
      exact hm_t_mem1.aestronglyMeasurable
    · have hqw_mem : MemLp (fun x ↦ Real.sqrt (m_t x)) (((2 * q : ℝ≥0) : ℝ≥0∞))
          (torusMeasure d) :=
        hsqrt_m_t_W12.memLp_of_W12 (2 * q) (Or.inl hd2)
      have h2q : (2 : ℝ≥0∞) * (q : ℝ≥0∞) = ((2 * q : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_ofNat 2, ← ENNReal.coe_mul]
      have hm_q := memLp_sq_of_memLp_two_mul (h2q ▸ hqw_mem)
      have hm_sq : (fun x ↦ Real.sqrt (m_t x) ^ 2) = m_t :=
        funext fun x ↦ Real.sq_sqrt (sq_nonneg _)
      rwa [hm_sq] at hm_q

/-- **Remark 5.8** following Theorem 5.7 (`\label{Th:IR}`): whenever `d ≤ 4`, the weak density
`m_t` constructed in `theorem_5_7_improved_regularity` belongs to `L^2(𝕋^d)`, making `(m_t, u_t)`
a weak solution in `L^2(𝕋^d) × W^{1,2}(𝕋^d)`. -/
theorem theorem_5_7_memLp_two_of_le_four {d : ℕ} (hd : d ≤ 4) (P : LogQuadraticProblem d)
    (ha_grad : ∀ x : Euc d, ‖∇ P.a x‖ < 1) :
    ∃ m_t u_t : Euc d → ℝ,
      IsQuadraticWeakSol P.toQuadratic 2 2 m_t u_t ∧
      (∫ x in unitCube d, m_t x = 1) ∧
      MemPeriodicW1p 2 (fun x ↦ Real.sqrt (m_t x)) := by
  obtain ⟨m_t, u_t, hw1, hmass, hsqrt, hgt2, hle2⟩ := theorem_5_7_improved_regularity P ha_grad
  have hm_L2 : MemLp m_t (ENNReal.ofReal 2) (torusMeasure d) := by
    by_cases h2 : d ≤ 2
    · simpa only [ENNReal.ofReal_ofNat, ENNReal.coe_ofNat] using hle2 h2 2
    · have hd_gt2 : 2 < d := Nat.lt_of_not_ge h2
      have hd_r : (2 : ℝ) < d := by exact_mod_cast hd_gt2
      have hd4_r : (d : ℝ) ≤ 4 := by exact_mod_cast hd
      have h2_le : (2 : ℝ) ≤ (d : ℝ) / ((d : ℝ) - 2) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      exact (hgt2 hd_gt2).mono_exponent (ENNReal.ofReal_le_ofReal h2_le)
  exact ⟨m_t, u_t, ⟨hm_L2, hw1.2⟩, hmass, hsqrt⟩

end ImprovedRegularityTheorem

/-! ### 3. Unconditional Non-Degenerate Witness (`Theorem 5.7`) -/

section Witness

private noncomputable def witIRProb : LogQuadraticProblem 1 where
  a x := 2 + (1 / (4 * Real.pi)) * Real.sin (2 * Real.pi * x 0)
  b _ := 0
  V x := Real.cos (2 * Real.pi * x 0)
  ha := by
    have hcoord : ContDiff ℝ ∞ (fun x : Euc 1 ↦ 2 * Real.pi * x 0) :=
      contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff)
    have hsin : ContDiff ℝ ∞ (fun x : Euc 1 ↦ Real.sin (2 * Real.pi * x 0)) :=
      Real.contDiff_sin.comp hcoord
    refine ⟨contDiff_const.add (contDiff_const.mul hsin), fun x k ↦ ?_⟩
    dsimp only
    have hk0 : (2 * Real.pi * (x + intVec k) 0) =
        2 * Real.pi * x 0 + (k 0 : ℝ) * (2 * Real.pi) := by
      simp only [PiLp.add_apply, intVec_apply]; ring
    rw [hk0, Real.sin_add_int_mul_two_pi]
  ha_pos x := by
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hinv : (1 / (4 * Real.pi)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hs : -1 ≤ Real.sin (2 * Real.pi * x 0) := Real.neg_one_le_sin _
    have hm : -(1 : ℝ) ≤ (1 / (4 * Real.pi)) * Real.sin (2 * Real.pi * x 0) := by
      nlinarith [show (0 : ℝ) ≤ 1 / (4 * Real.pi) by positivity]
    linarith
  hb := ⟨contDiff_const, IsUnitPeriodic.const 0⟩
  hV := by
    have hcoord : ContDiff ℝ ∞ (fun x : Euc 1 ↦ 2 * Real.pi * x 0) :=
      contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff)
    refine ⟨Real.contDiff_cos.comp hcoord, fun x k ↦ ?_⟩
    dsimp only
    have hk0 : (2 * Real.pi * (x + intVec k) 0) =
        2 * Real.pi * x 0 + (k 0 : ℝ) * (2 * Real.pi) := by
      simp only [PiLp.add_apply, intVec_apply]; ring
    rw [hk0, Real.cos_add_int_mul_two_pi]

private lemma witIR_grad_lt_one : ∀ x : Euc 1, ‖∇ witIRProb.a x‖ < 1 := by
  intro x
  let L₀ : Euc 1 →L[ℝ] ℝ :=
    (2 * Real.pi) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0)
  have hL₀_norm : ‖L₀‖ ≤ 2 * Real.pi := by
    dsimp only [L₀]
    calc ‖(2 * Real.pi) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0)‖
        = |2 * Real.pi| * ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) (0 : Fin 1)‖ :=
          norm_smul _ _
      _ ≤ (2 * Real.pi) * 1 := by
          rw [abs_of_pos (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
          rw [one_mul]
          exact PiLp.norm_apply_le v 0
      _ = 2 * Real.pi := mul_one _
  have hc : HasFDerivAt (fun y : Euc 1 ↦ 2 * Real.pi * y 0) L₀ x := by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) (0 : Fin 1)).hasFDerivAt (x := x)
    exact hproj.const_mul (2 * Real.pi)
  have hsin := (Real.hasDerivAt_sin (2 * Real.pi * x 0)).comp_hasFDerivAt x hc
  have ha_fd : HasFDerivAt witIRProb.a
      ((1 / (4 * Real.pi)) • (Real.cos (2 * Real.pi * x 0) • L₀)) x :=
    (hsin.const_mul (1 / (4 * Real.pi))).const_add 2
  have hnorm_fd : ‖fderiv ℝ witIRProb.a x‖ < 1 := by
    rw [ha_fd.fderiv]
    calc ‖(1 / (4 * Real.pi)) • (Real.cos (2 * Real.pi * x 0) • L₀)‖
        = |1 / (4 * Real.pi)| * (|Real.cos (2 * Real.pi * x 0)| * ‖L₀‖) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (1 / (4 * Real.pi)) * (1 * (2 * Real.pi)) := by
          rw [abs_of_pos (by positivity)]
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.abs_cos_le_one _) hL₀_norm (norm_nonneg _) zero_le_one)
            (by positivity)
      _ = 1 / 2 := by field_simp [Real.pi_ne_zero]; norm_num
      _ < 1 := by norm_num
  have hgrad_eq : ‖∇ witIRProb.a x‖ = ‖fderiv ℝ witIRProb.a x‖ := by
    change ‖(InnerProductSpace.toDual ℝ (Euc 1)).symm (fderiv ℝ witIRProb.a x)‖ = _
    exact (InnerProductSpace.toDual ℝ (Euc 1)).symm.norm_map _
  rwa [hgrad_eq]

/-- Unconditional non-degenerate joint-hypothesis witness for `theorem_5_7_improved_regularity`
with nonconstant diffusion `a(x) = 2 + (1/(4π)) sin(2π x₀)` satisfying `‖∇ a‖ < 1`. -/
theorem witness_theorem_5_7_improved_regularity :
    ∃ (P : LogQuadraticProblem 1) (m_t u_t : Euc 1 → ℝ),
      (∀ x : Euc 1, ‖∇ P.a x‖ < 1) ∧
      IsQuadraticWeakSol P.toQuadratic 2 2 m_t u_t ∧
      (∫ x in unitCube 1, m_t x = 1) ∧
      MemPeriodicW1p 2 (fun x ↦ Real.sqrt (m_t x)) := by
  obtain ⟨m_t, u_t, hw, hmass, hsqrt⟩ :=
    theorem_5_7_memLp_two_of_le_four (by norm_num : (1 : ℕ) ≤ 4) witIRProb witIR_grad_lt_one
  exact ⟨witIRProb, m_t, u_t, witIR_grad_lt_one, hw, hmass, hsqrt⟩

end Witness

end Papers.arxiv_2604_00681

