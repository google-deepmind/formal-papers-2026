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

public import Papers.arxiv_2604_00681.QuadraticStrongConvEstimate

/-!
# Strong Convergence of the Logarithmic Regularization (`Section 5`, Theorem 5.12)

This module completes the proof of Theorem 5.12 (`\label{Th:strong-conv}`) and constructs an
unconditional non-degenerate joint-hypothesis witness for the regularized logarithmic system
`\eqref{Rmfg}` from:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

## Main declarations

* `theorem_5_12_strong_convergence` (`\label{Th:strong-conv}`): quantitative convergence
  `(m_σ, u_σ) → (m, u)` in `L¹(𝕋^d) × W^{1,2}(𝕋^d)` for `d + 10 < 4 * k` (`2k - 4 > d/2 + 1`).
* `theorem_5_12_strong_convergence_tendsto`: `𝓝[>] 0` filter-limit formulation of Theorem 5.12.
* `witness_theorem_5_12_strong_convergence`: unconditional non-degenerate witness on `𝕋¹`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Integral Norms, Cauchy–Schwarz, and Sub-Estimates -/

section Theorem5_12

private lemma integral_abs_mul_le_L2 {d : ℕ} {f g : Euc d → ℝ}
    (hf : IsPeriodicContDiff 0 f) (hg : IsPeriodicContDiff 0 g) :
    (∫ x in unitCube d, |f x| * |g x|) ≤
      Real.sqrt (∫ x in unitCube d, f x ^ 2) * Real.sqrt (∫ x in unitCube d, g x ^ 2) := by
  have hfa : IsPeriodicContDiff 0 (fun x ↦ |f x|) :=
    ⟨contDiff_zero.mpr (continuous_abs.comp hf.1.continuous),
      fun x l ↦ congrArg abs (hf.2 x l)⟩
  have hga : IsPeriodicContDiff 0 (fun x ↦ |g x|) :=
    ⟨contDiff_zero.mpr (continuous_abs.comp hg.1.continuous),
      fun x l ↦ congrArg abs (hg.2 x l)⟩
  let fLp := (hfa.memLp 2).toLp (fun x ↦ |f x|)
  let gLp := (hga.memLp 2).toLp (fun x ↦ |g x|)
  have hin : (∫ x in unitCube d, |f x| * |g x|) = ⟪fLp, gLp⟫_ℝ := by
    rw [L2.inner_def, ← torusMeasure_eq]
    refine integral_congr_ae ?_
    have hf1 := (hfa.memLp 2).coeFn_toLp
    have hg1 := (hga.memLp 2).coeFn_toLp
    filter_upwards [hf1, hg1] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnf : ‖fLp‖ = Real.sqrt (∫ x in unitCube d, f x ^ 2) := by
    have hsq : ‖fLp‖ ^ 2 = ∫ x in unitCube d, f x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← torusMeasure_eq]
      refine integral_congr_ae ?_
      have hf1 := (hfa.memLp 2).coeFn_toLp
      filter_upwards [hf1] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hng : ‖gLp‖ = Real.sqrt (∫ x in unitCube d, g x ^ 2) := by
    have hsq : ‖gLp‖ ^ 2 = ∫ x in unitCube d, g x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← torusMeasure_eq]
      refine integral_congr_ae ?_
      have hg1 := (hga.memLp 2).coeFn_toLp
      filter_upwards [hg1] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hin, ← hnf, ← hng]
  exact real_inner_le_norm fLp gLp

private lemma eLpNorm_one_toReal_eq_integral_abs {d : ℕ} {f : Euc d → ℝ}
    (hf : MemLp f 1 (torusMeasure d)) :
    (eLpNorm f 1 (torusMeasure d)).toReal = ∫ x in unitCube d, |f x| := by
  have hint := hf.integrable le_rfl
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), torusMeasure_eq]
  refine setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ Real.norm_eq_abs _

private lemma abs_integral_unitCube_le_integral_abs {d : ℕ} (f : Euc d → ℝ) :
    |∫ x in unitCube d, f x| ≤ ∫ x in unitCube d, |f x| := by
  rw [← Real.norm_eq_abs, ← torusMeasure_eq]
  calc ‖∫ x, f x ∂torusMeasure d‖
      ≤ ∫ x, ‖f x‖ ∂torusMeasure d := norm_integral_le_integral_norm _
    _ = ∫ x in unitCube d, |f x| := by
        rw [torusMeasure_eq]
        exact setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ Real.norm_eq_abs _

private lemma conv_density_L1_bound {d : ℕ} {m_c mσ_fun : Euc d → ℝ} {Mm C_base σ : ℝ}
    (hm_c0 : IsPeriodicContDiff 0 m_c) (hmσ0 : IsPeriodicContDiff 0 mσ_fun)
    (hm_c_pos : ∀ x, 0 < m_c x) (hmσ_pos : ∀ x, 0 < mσ_fun x)
    (hMm : ∀ x, ‖m_c x‖ ≤ Mm) (hMm0 : 0 ≤ Mm) (hC_base0 : 0 ≤ C_base)
    (_hσ : 0 < σ) (hσ_sub1 : σ ≤ Real.sqrt σ)
    (hbd_log : ∫ x in unitCube d, (m_c x - mσ_fun x) *
      (Real.log (m_c x) - Real.log (mσ_fun x)) ≤ C_base * σ) :
    ∫ x in unitCube d, |mσ_fun x - m_c x| ≤
      (Real.sqrt (Mm * C_base) + C_base / 4) * Real.sqrt σ := by
  let Km1 : ℝ := Real.sqrt (Mm * C_base)
  let Km2 : ℝ := C_base / 4
  have hKm2_nn : 0 ≤ Km2 := by positivity
  have hrt_diff_cd :
      IsPeriodicContDiff 0 (fun x ↦ Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)) :=
    ⟨contDiff_zero.mpr ((hm_c0.1.continuous.sqrt).sub (hmσ0.1.continuous.sqrt)),
      fun x l ↦ by dsimp only; rw [hm_c0.2 x l, hmσ0.2 x l]⟩
  have hrt_c_cd : IsPeriodicContDiff 0 (fun x ↦ Real.sqrt (m_c x)) :=
    ⟨contDiff_zero.mpr (hm_c0.1.continuous.sqrt), fun x l ↦ by dsimp only; rw [hm_c0.2 x l]⟩
  have hrt_sq_le : 4 * (∫ x in unitCube d, (Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)) ^ 2) ≤
      C_base * σ := by
    have hi1 : Integrable (fun x ↦ 4 * (Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)) ^ 2)
        (torusMeasure d) :=
      ((hrt_diff_cd.mul hrt_diff_cd).smul 4).integrable.congr
        (ae_of_all _ fun _ ↦ by dsimp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring)
    have hi2 : Integrable
        (fun x ↦ (m_c x - mσ_fun x) * (Real.log (m_c x) - Real.log (mσ_fun x)))
        (torusMeasure d) :=
      ((hm_c0.sub hmσ0).mul
        ((isPer_log_zero hm_c0 hm_c_pos).sub (isPer_log_zero hmσ0 hmσ_pos))).integrable
    rw [← integral_const_mul_unitCube]
    exact (setIntegral_mono_unitCube hi1 hi2 fun x _ ↦
      four_mul_sq_sqrt_sub_le (hm_c_pos x) (hmσ_pos x)).trans hbd_log
  have hrt_sq_div : ∫ x in unitCube d, (Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)) ^ 2 ≤
      Km2 * σ := by
    dsimp only [Km2]; linarith
  have hpt : ∀ x, |mσ_fun x - m_c x| ≤
      2 * |Real.sqrt (m_c x)| * |Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)| +
        (Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)) ^ 2 := fun x ↦ by
    have h1 : Real.sqrt (m_c x) ^ 2 = m_c x := Real.sq_sqrt (hm_c_pos x).le
    have h2 : Real.sqrt (mσ_fun x) ^ 2 = mσ_fun x := Real.sq_sqrt (hmσ_pos x).le
    have hsum : mσ_fun x - m_c x = (Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)) *
        (-(2 * Real.sqrt (m_c x)) + (Real.sqrt (m_c x) - Real.sqrt (mσ_fun x))) := by
      linarith [h1, h2]
    rw [hsum, abs_mul]
    calc |Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)| *
          |-(2 * Real.sqrt (m_c x)) + (Real.sqrt (m_c x) - Real.sqrt (mσ_fun x))|
        ≤ |Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)| *
            (|-(2 * Real.sqrt (m_c x))| + |Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      _ = 2 * |Real.sqrt (m_c x)| * |Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)| +
            (Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)) ^ 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            mul_add, ← sq, sq_abs]
          ring
  have ha1 : Integrable (fun x ↦ |mσ_fun x - m_c x|) (torusMeasure d) :=
    ((hmσ0.sub hm_c0).integrable).abs
  have ha2 : Integrable (fun x ↦
      2 * |Real.sqrt (m_c x)| * |Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)|)
      (torusMeasure d) :=
    (((hrt_c_cd.mul hrt_diff_cd).integrable).norm.const_mul 2).congr
      (ae_of_all _ fun _ ↦ by simp only [Real.norm_eq_abs, abs_mul]; ring)
  have ha3 : Integrable (fun x ↦ (Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)) ^ 2)
      (torusMeasure d) :=
    (hrt_diff_cd.mul hrt_diff_cd).integrable.congr
      (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  have ha23 : Integrable (fun x ↦
      2 * |Real.sqrt (m_c x)| * |Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)| +
        (Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)) ^ 2) (torusMeasure d) := ha2.add ha3
  have hi1 := setIntegral_mono_unitCube ha1 ha23 fun x _ ↦ hpt x
  rw [integral_add_unitCube ha2 ha3] at hi1
  have hcs := integral_abs_mul_le_L2 hrt_c_cd hrt_diff_cd
  have hsc_bd : ∫ x in unitCube d, Real.sqrt (m_c x) ^ 2 ≤ Mm := by
    have h1 : Integrable (fun x ↦ Real.sqrt (m_c x) ^ 2) (torusMeasure d) :=
      hm_c0.integrable.congr (ae_of_all _ fun x ↦ (Real.sq_sqrt (hm_c_pos x).le).symm)
    calc ∫ x in unitCube d, Real.sqrt (m_c x) ^ 2
        ≤ ∫ _ : Euc d in unitCube d, Mm :=
          setIntegral_mono_unitCube h1 (integrable_const_unitCube Mm) fun x _ ↦ by
            rw [Real.sq_sqrt (hm_c_pos x).le]
            exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hMm x)
      _ = Mm := integral_const_unitCube _
  have hcs_num : ∫ x in unitCube d,
      2 * |Real.sqrt (m_c x)| * |Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)| ≤
      Km1 * Real.sqrt σ := by
    have h2 : ∫ x in unitCube d,
        2 * |Real.sqrt (m_c x)| * |Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)| =
        2 * ∫ x in unitCube d,
          |Real.sqrt (m_c x)| * |Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)| := by
      rw [← integral_const_mul_unitCube]
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ by ring
    rw [h2]
    have hle_rt : Real.sqrt (∫ x in unitCube d, Real.sqrt (m_c x) ^ 2) ≤ Real.sqrt Mm :=
      Real.sqrt_le_sqrt hsc_bd
    have hle_diff : Real.sqrt (∫ x in unitCube d,
        (Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)) ^ 2) ≤ Real.sqrt (Km2 * σ) :=
      Real.sqrt_le_sqrt hrt_sq_div
    calc 2 * ∫ x in unitCube d,
          |Real.sqrt (m_c x)| * |Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)|
        ≤ 2 * (Real.sqrt (∫ x in unitCube d, Real.sqrt (m_c x) ^ 2) *
            Real.sqrt (∫ x in unitCube d,
              (Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 2 * (Real.sqrt Mm * Real.sqrt (Km2 * σ)) := by gcongr
      _ = Km1 * Real.sqrt σ := by
          rw [Real.sqrt_mul hKm2_nn]
          dsimp only [Km1, Km2]
          rw [show Real.sqrt (C_base / 4) = Real.sqrt C_base / 2 by
            rw [Real.sqrt_div hC_base0, show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq two_pos.le]]
          rw [show (2 : ℝ) * (Real.sqrt Mm * (Real.sqrt C_base / 2 * Real.sqrt σ)) =
            (Real.sqrt Mm * Real.sqrt C_base) * Real.sqrt σ by ring, ← Real.sqrt_mul hMm0]
  have hsq_final : ∫ x in unitCube d, (Real.sqrt (m_c x) - Real.sqrt (mσ_fun x)) ^ 2 ≤
      Km2 * Real.sqrt σ := hrt_sq_div.trans (mul_le_mul_of_nonneg_left hσ_sub1 hKm2_nn)
  dsimp only [Km1, Km2] at hcs_num hsq_final
  linarith [hi1, hcs_num, hsq_final]

private lemma conv_grad_L2_bound {d : ℕ} {m_c mσ_fun u_c uσ_fun : Euc d → ℝ}
    {c₀ C_base σ : ℝ}
    (hm_c0 : IsPeriodicContDiff 0 m_c) (hmσ0 : IsPeriodicContDiff 0 mσ_fun)
    (hDu_c0 : IsPeriodicContDiff 0 (∇ u_c)) (hDuσ0 : IsPeriodicContDiff 0 (∇ uσ_fun))
    (hc₀ : 0 < c₀) (hc₀_pt : ∀ x, c₀ ≤ m_c x) (hmσ_pos : ∀ x, 0 < mσ_fun x)
    (hC_base0 : 0 ≤ C_base)
    (hbd_grad : (1 / 2) * ∫ x in unitCube d,
      (m_c x + mσ_fun x) * ‖∇ u_c x - ∇ uσ_fun x‖ ^ 2 ≤ C_base * σ) :
    ∫ x in unitCube d, ‖∇ u_c x - ∇ uσ_fun x‖ ^ 2 ≤
      Real.sqrt (2 * C_base / c₀) ^ 2 * σ := by
  have hi1 : Integrable (fun x ↦ (c₀ / 2) * ‖∇ u_c x - ∇ uσ_fun x‖ ^ 2) (torusMeasure d) :=
    ((isPer_normSq_zero (hDu_c0.sub hDuσ0)).smul (c₀ / 2)).integrable
  have hi2 : Integrable
      (fun x ↦ (1 / 2) * ((m_c x + mσ_fun x) * ‖∇ u_c x - ∇ uσ_fun x‖ ^ 2))
      (torusMeasure d) :=
    (((hm_c0.add hmσ0).mul (isPer_normSq_zero (hDu_c0.sub hDuσ0))).smul (1 / 2)).integrable
  have hle : ∫ x in unitCube d, (c₀ / 2) * ‖∇ u_c x - ∇ uσ_fun x‖ ^ 2 ≤
      ∫ x in unitCube d, (1 / 2) * ((m_c x + mσ_fun x) * ‖∇ u_c x - ∇ uσ_fun x‖ ^ 2) :=
    setIntegral_mono_unitCube hi1 hi2 fun x _ ↦ by
      have : c₀ ≤ m_c x + mσ_fun x := by linarith [hc₀_pt x, hmσ_pos x]
      nlinarith [sq_nonneg ‖∇ u_c x - ∇ uσ_fun x‖]
  rw [integral_const_mul_unitCube, integral_const_mul_unitCube] at hle
  have hsq : Real.sqrt (2 * C_base / c₀) ^ 2 = 2 * C_base / c₀ := Real.sq_sqrt (by positivity)
  have hle' : (c₀ / 2) * ∫ x in unitCube d, ‖∇ u_c x - ∇ uσ_fun x‖ ^ 2 ≤ C_base * σ :=
    hle.trans hbd_grad
  rw [hsq]
  calc ∫ x in unitCube d, ‖∇ u_c x - ∇ uσ_fun x‖ ^ 2
      = (c₀ / 2)⁻¹ * ((c₀ / 2) * ∫ x in unitCube d, ‖∇ u_c x - ∇ uσ_fun x‖ ^ 2) := by
        field_simp [hc₀.ne']
    _ ≤ (c₀ / 2)⁻¹ * (C_base * σ) := mul_le_mul_of_nonneg_left hle' (by positivity)
    _ = 2 * C_base / c₀ * σ := by field_simp [hc₀.ne']

private lemma conv_mean_diff_bound {d k : ℕ} (hk1 : 1 ≤ k) (P : LogQuadraticProblem d)
    {m_c u_c mσ_fun uσ_top : Euc d → ℝ} {β_fun : ℝ → ℝ}
    {c₀ C_base Mm MDu Mb σ q : ℝ}
    (hm_c0 : IsPeriodicContDiff 0 m_c) (hmσ_top : IsPeriodicContDiff ∞ mσ_fun)
    (hu_c_cd : IsPeriodicContDiff 2 u_c) (huσ_top : IsPeriodicContDiff ∞ uσ_top)
    (hb0 : IsPeriodicContDiff 0 P.b)
    (hMm : ∀ x, ‖m_c x‖ ≤ Mm) (hMm0 : 0 ≤ Mm)
    (hMDu : ∀ x, ‖∇ u_c x‖ ≤ MDu) (hMb : ∀ x, ‖P.b x‖ ≤ Mb) (hMb0 : 0 ≤ Mb)
    (hc₀ : 0 < c₀) (hc₀_pt : ∀ x, c₀ ≤ m_c x)
    (hmσ_pos : ∀ x, 0 < mσ_fun x) (hC_base0 : 0 ≤ C_base)
    (hσ : 0 < σ) (hσ1 : σ < 1) (hσ_le : σ ≤ c₀ / 2) (hσ_sub1 : σ ≤ Real.sqrt σ)
    (hβ_σ : IsAdmissiblePenalty σ q β_fun)
    (heq1_pt : ∀ x, -u_c x + spatialDiv (fun y ↦ P.a y • ∇ u_c y) x -
      ⟪P.b x, ∇ u_c x⟫_ℝ - ‖∇ u_c x‖ ^ 2 / 2 - P.V x + Real.log (m_c x) = 0)
    (hr1 : ∀ x, -uσ_top x + spatialDiv (fun y ↦ P.a y • ∇ uσ_top y) x -
      ⟪P.b x, ∇ uσ_top x⟫_ℝ - ‖∇ uσ_top x‖ ^ 2 / 2 - P.V x +
      σ * (mσ_fun x + iterLaplacian (2 * k) mσ_fun x) + β_fun (mσ_fun x) =
      -Real.log (mσ_fun x))
    (hbd_β : ∫ x in unitCube d, (m_c x - mσ_fun x) *
      (β_fun (m_c x) - β_fun (mσ_fun x)) ≤ C_base * σ)
    (hbd_log : ∫ x in unitCube d, (m_c x - mσ_fun x) *
      (Real.log (m_c x) - Real.log (mσ_fun x)) ≤ C_base * σ)
    (hm_diff_int : ∫ x in unitCube d, |mσ_fun x - m_c x| ≤
      (Real.sqrt (Mm * C_base) + C_base / 4) * Real.sqrt σ)
    (hgrad_sq_bd : ∫ x in unitCube d, ‖∇ u_c x - ∇ uσ_top x‖ ^ 2 ≤
      Real.sqrt (2 * C_base / c₀) ^ 2 * σ) :
    |∫ x in unitCube d, (u_c x - uσ_top x)| ≤
      (Mb * Real.sqrt (2 * C_base / c₀) + MDu * Real.sqrt (2 * C_base / c₀) +
        Real.sqrt (2 * C_base / c₀) ^ 2 / 2 + 2 * C_base / c₀ + 2 * C_base / c₀ +
        (2 / c₀) * Real.sqrt (Mm * C_base) + (2 / c₀) * (C_base / 4) +
        (Mm + Real.sqrt (Mm * C_base) + C_base / 4)) * Real.sqrt σ := by
  let Km1 : ℝ := Real.sqrt (Mm * C_base)
  let Km2 : ℝ := C_base / 4
  let Ku1 : ℝ := Real.sqrt (2 * C_base / c₀)
  have hKm1_nn : 0 ≤ Km1 := by positivity
  have hKm2_nn : 0 ≤ Km2 := by positivity
  have hKu1_nn : 0 ≤ Ku1 := by positivity
  have hmσ0 : IsPeriodicContDiff 0 mσ_fun := hmσ_top.of_le bot_le
  have huσ0 : IsPeriodicContDiff 0 uσ_top := huσ_top.of_le bot_le
  have hDu_c1 := isPer_grad_one_of_two hu_c_cd
  have hDu_σ1 := isPer_grad_one_of_two (isPer_coe 2 huσ_top)
  have hDu_c0 : IsPeriodicContDiff 0 (∇ u_c) := hDu_c1.of_le bot_le
  have hDuσ0 : IsPeriodicContDiff 0 (∇ uσ_top) := hDu_σ1.of_le bot_le
  have hm_c_pos : ∀ x, 0 < m_c x := fun x ↦ hc₀.trans_le (hc₀_pt x)
  have ha1 : IsPeriodicContDiff 1 P.a := isPer_coe 1 P.ha
  have ha_c_vec : IsPeriodicContDiff 1 (fun y ↦ P.a y • ∇ u_c y) :=
    ⟨ha1.1.smul hDu_c1.1, fun x l ↦ by dsimp only; rw [ha1.2 x l, hDu_c1.2 x l]⟩
  have ha_σ_vec : IsPeriodicContDiff 1 (fun y ↦ P.a y • ∇ uσ_top y) :=
    ⟨ha1.1.smul hDu_σ1.1, fun x l ↦ by dsimp only; rw [ha1.2 x l, hDu_σ1.2 x l]⟩
  have ha_c : ∫ x in unitCube d, spatialDiv (fun y ↦ P.a y • ∇ u_c y) x = 0 :=
    integral_spatialDiv_unitCube_eq_zero ha_c_vec
  have ha_σ : ∫ x in unitCube d, spatialDiv (fun y ↦ P.a y • ∇ uσ_top y) x = 0 :=
    integral_spatialDiv_unitCube_eq_zero ha_σ_vec
  have hm_lap0 : ∫ x in unitCube d, iterLaplacian (2 * k) mσ_fun x = 0 :=
    integral_iterLaplacian_eq_zero (by omega : 1 ≤ 2 * k) hmσ_top
  have hns_uc := isPer_normSq_div_two_zero hDu_c0
  have hns_uσ := isPer_normSq_div_two_zero hDuσ0
  have hβσ_cd : IsPeriodicContDiff 0 (fun x ↦ β_fun (mσ_fun x)) :=
    isPer_comp_zero hβ_σ.1.continuousOn hmσ0 hmσ_pos
  have hlog_σ_cd := isPer_log_zero hmσ0 hmσ_pos
  have hlog_c_cd := isPer_log_zero hm_c0 hm_c_pos
  have hrhs0 : IsPeriodicContDiff 0 (fun x ↦ -⟪P.b x, ∇ u_c x - ∇ uσ_top x⟫_ℝ -
      (‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2) - β_fun (mσ_fun x) -
      (Real.log (mσ_fun x) - Real.log (m_c x)) - σ * mσ_fun x) :=
    (((((hb0.inner (hDu_c0.sub hDuσ0)).neg.sub (hns_uc.sub hns_uσ)).sub hβσ_cd).sub
      (hlog_σ_cd.sub hlog_c_cd)).sub (hmσ0.smul σ))
  have heq_mean : ∫ x in unitCube d, (u_c x - uσ_top x) =
      ∫ x in unitCube d,
        (-⟪P.b x, ∇ u_c x - ∇ uσ_top x⟫_ℝ - (‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2) -
          β_fun (mσ_fun x) - (Real.log (mσ_fun x) - Real.log (m_c x)) - σ * mσ_fun x) := by
    have i_div_c : Integrable (fun x ↦ spatialDiv (fun y ↦ P.a y • ∇ u_c y) x)
        (torusMeasure d) := ha_c_vec.spatialDiv_of_one.integrable
    have i_div_σ : Integrable (fun x ↦ spatialDiv (fun y ↦ P.a y • ∇ uσ_top y) x)
        (torusMeasure d) := ha_σ_vec.spatialDiv_of_one.integrable
    have i_div_sub : Integrable (fun x ↦ spatialDiv (fun y ↦ P.a y • ∇ u_c y) x -
        spatialDiv (fun y ↦ P.a y • ∇ uσ_top y) x) (torusMeasure d) := i_div_c.sub i_div_σ
    have i_lap : Integrable (fun x ↦ σ * iterLaplacian (2 * k) mσ_fun x) (torusMeasure d) :=
      (((isPer_top_iterLaplacian (2 * k) hmσ_top).of_le bot_le).smul σ).integrable
    have i_rem : Integrable (fun x ↦ spatialDiv (fun y ↦ P.a y • ∇ u_c y) x -
        spatialDiv (fun y ↦ P.a y • ∇ uσ_top y) x -
        σ * iterLaplacian (2 * k) mσ_fun x) (torusMeasure d) := i_div_sub.sub i_lap
    have hmain_id : ∀ x, u_c x - uσ_top x =
        (-⟪P.b x, ∇ u_c x - ∇ uσ_top x⟫_ℝ - (‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2) -
          β_fun (mσ_fun x) - (Real.log (mσ_fun x) - Real.log (m_c x)) - σ * mσ_fun x) +
        (spatialDiv (fun y ↦ P.a y • ∇ u_c y) x - spatialDiv (fun y ↦ P.a y • ∇ uσ_top y) x -
          σ * iterLaplacian (2 * k) mσ_fun x) := fun x ↦ by
      rw [inner_sub_right]; linarith [heq1_pt x, hr1 x]
    have hzero_rem : ∫ x in unitCube d, (spatialDiv (fun y ↦ P.a y • ∇ u_c y) x -
        spatialDiv (fun y ↦ P.a y • ∇ uσ_top y) x -
        σ * iterLaplacian (2 * k) mσ_fun x) = 0 := by
      rw [integral_sub_unitCube i_div_sub i_lap, integral_sub_unitCube i_div_c i_div_σ,
        integral_const_mul_unitCube, ha_c, ha_σ, hm_lap0]
      ring
    rw [setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ hmain_id x,
      integral_add_unitCube hrhs0.integrable i_rem, hzero_rem, add_zero]
  have hgrad_rt_bd : Real.sqrt (∫ x in unitCube d, ‖∇ u_c x - ∇ uσ_top x‖ ^ 2) ≤
      Ku1 * Real.sqrt σ := by
    calc Real.sqrt (∫ x in unitCube d, ‖∇ u_c x - ∇ uσ_top x‖ ^ 2)
        ≤ Real.sqrt (Ku1 ^ 2 * σ) := Real.sqrt_le_sqrt hgrad_sq_bd
      _ = Ku1 * Real.sqrt σ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hKu1_nn]
  have hDv_norm_cd : IsPeriodicContDiff 0 (fun x ↦ ‖∇ u_c x - ∇ uσ_top x‖) :=
    ⟨contDiff_zero.mpr (hDu_c0.sub hDuσ0).1.continuous.norm, fun x l ↦ by
      dsimp only; rw [hDu_c0.2 x l, hDuσ0.2 x l]⟩
  have h1_cd : IsPeriodicContDiff 0 (fun _ : Euc d ↦ (1 : ℝ)) :=
    ⟨contDiff_const, IsUnitPeriodic.const 1⟩
  have hDv_L1 : ∫ x in unitCube d, ‖∇ u_c x - ∇ uσ_top x‖ ≤ Ku1 * Real.sqrt σ := by
    have hcs := integral_abs_mul_le_L2 h1_cd hDv_norm_cd
    have hsimp1 : ∫ x in unitCube d, |(1 : ℝ)| * |‖∇ u_c x - ∇ uσ_top x‖| =
        ∫ x in unitCube d, ‖∇ u_c x - ∇ uσ_top x‖ :=
      setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ by
        rw [abs_one, one_mul, abs_of_nonneg (norm_nonneg _)]
    have hsimp2 : ∫ x in unitCube d, ((1 : ℝ)) ^ 2 = 1 := by
      rw [show (fun _ : Euc d ↦ (1 : ℝ) ^ 2) = fun _ ↦ (1 : ℝ) from funext fun _ ↦ one_pow 2,
        integral_const_unitCube]
    rw [hsimp1, hsimp2, Real.sqrt_one, one_mul] at hcs
    exact hcs.trans hgrad_rt_bd
  have ht1 : |∫ x in unitCube d, -⟪P.b x, ∇ u_c x - ∇ uσ_top x⟫_ℝ| ≤
      (Mb * Ku1) * Real.sqrt σ := by
    have h_neg : ∫ x in unitCube d, -⟪P.b x, ∇ u_c x - ∇ uσ_top x⟫_ℝ =
        -∫ x in unitCube d, ⟪P.b x, ∇ u_c x - ∇ uσ_top x⟫_ℝ := by
      change ∫ x, _ ∂torusMeasure d = _; exact integral_neg _
    rw [h_neg, abs_neg]
    have hi := (hb0.inner (hDu_c0.sub hDuσ0)).integrable
    calc |∫ x in unitCube d, ⟪P.b x, ∇ u_c x - ∇ uσ_top x⟫_ℝ|
        ≤ ∫ x in unitCube d, |⟪P.b x, ∇ u_c x - ∇ uσ_top x⟫_ℝ| :=
          abs_integral_unitCube_le_integral_abs _
      _ ≤ ∫ x in unitCube d, Mb * ‖∇ u_c x - ∇ uσ_top x‖ :=
          setIntegral_mono_unitCube hi.abs (hDv_norm_cd.smul Mb).integrable fun x _ ↦
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hMb x) (norm_nonneg _))
      _ = Mb * ∫ x in unitCube d, ‖∇ u_c x - ∇ uσ_top x‖ := integral_const_mul_unitCube _ _
      _ ≤ Mb * (Ku1 * Real.sqrt σ) := mul_le_mul_of_nonneg_left hDv_L1 hMb0
      _ = (Mb * Ku1) * Real.sqrt σ := by ring
  have ht2 : |∫ x in unitCube d, -(‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2)| ≤
      (MDu * Ku1 + Ku1 ^ 2 / 2) * Real.sqrt σ := by
    have h_neg : ∫ x in unitCube d, -(‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2) =
        -∫ x in unitCube d, (‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2) := by
      change ∫ x, _ ∂torusMeasure d = _; exact integral_neg _
    rw [h_neg, abs_neg]
    have hdom_cd : IsPeriodicContDiff 0 (fun x ↦
        MDu * ‖∇ u_c x - ∇ uσ_top x‖ + ‖∇ u_c x - ∇ uσ_top x‖ ^ 2 / 2) :=
      (hDv_norm_cd.smul MDu).add (isPer_normSq_div_two_zero (hDu_c0.sub hDuσ0))
    have hpt : ∀ x, |‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2| ≤
        MDu * ‖∇ u_c x - ∇ uσ_top x‖ + ‖∇ u_c x - ∇ uσ_top x‖ ^ 2 / 2 := fun x ↦ by
      have hid : ‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2 =
          ⟪∇ u_c x, ∇ u_c x - ∇ uσ_top x⟫_ℝ - ‖∇ u_c x - ∇ uσ_top x‖ ^ 2 / 2 := by
        rw [inner_sub_right, norm_sub_sq_real, real_inner_self_eq_norm_sq]; ring
      rw [hid]
      calc |⟪∇ u_c x, ∇ u_c x - ∇ uσ_top x⟫_ℝ - ‖∇ u_c x - ∇ uσ_top x‖ ^ 2 / 2|
          ≤ |⟪∇ u_c x, ∇ u_c x - ∇ uσ_top x⟫_ℝ| + |‖∇ u_c x - ∇ uσ_top x‖ ^ 2 / 2| :=
            abs_sub _ _
        _ ≤ ‖∇ u_c x‖ * ‖∇ u_c x - ∇ uσ_top x‖ + ‖∇ u_c x - ∇ uσ_top x‖ ^ 2 / 2 := by
            rw [abs_of_nonneg (div_nonneg (sq_nonneg ‖∇ u_c x - ∇ uσ_top x‖) (by norm_num))]
            exact add_le_add (abs_real_inner_le_norm _ _) le_rfl
        _ ≤ MDu * ‖∇ u_c x - ∇ uσ_top x‖ + ‖∇ u_c x - ∇ uσ_top x‖ ^ 2 / 2 := by
            gcongr; exact hMDu x
    have hMDu0 : 0 ≤ MDu := (norm_nonneg (∇ u_c 0)).trans (hMDu 0)
    calc |∫ x in unitCube d, (‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2)|
        ≤ ∫ x in unitCube d, |‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2| :=
          abs_integral_unitCube_le_integral_abs _
      _ ≤ ∫ x in unitCube d, (MDu * ‖∇ u_c x - ∇ uσ_top x‖ +
            ‖∇ u_c x - ∇ uσ_top x‖ ^ 2 / 2) :=
          setIntegral_mono_unitCube (hns_uc.sub hns_uσ).integrable.abs hdom_cd.integrable
            fun x _ ↦ hpt x
      _ = MDu * (∫ x in unitCube d, ‖∇ u_c x - ∇ uσ_top x‖) +
            (∫ x in unitCube d, ‖∇ u_c x - ∇ uσ_top x‖ ^ 2) / 2 := by
          have i1 : Integrable (fun x ↦ MDu * ‖∇ u_c x - ∇ uσ_top x‖) (torusMeasure d) :=
            (hDv_norm_cd.smul MDu).integrable
          have i2 : Integrable (fun x ↦ ‖∇ u_c x - ∇ uσ_top x‖ ^ 2 / 2) (torusMeasure d) :=
            (isPer_normSq_div_two_zero (hDu_c0.sub hDuσ0)).integrable
          rw [integral_add_unitCube i1 i2, integral_const_mul_unitCube, ← integral_div]
      _ ≤ MDu * (Ku1 * Real.sqrt σ) + (Ku1 ^ 2 * σ) / 2 := by gcongr
      _ ≤ (MDu * Ku1 + Ku1 ^ 2 / 2) * Real.sqrt σ := by
          have : σ ≤ Real.sqrt σ := hσ_sub1
          nlinarith [sq_nonneg Ku1]
  have ht3 : |∫ x in unitCube d, -β_fun (mσ_fun x)| ≤ (2 * C_base / c₀) * Real.sqrt σ := by
    have hβ_mc : ∀ x, β_fun (m_c x) = 0 := fun x ↦
      hβ_σ.2.2.2.2 (m_c x) (by linarith [hc₀_pt x, hσ_le])
    have hβ_pt : ∀ x, 0 ≤ -β_fun (mσ_fun x) ∧
        -β_fun (mσ_fun x) ≤
          (2 / c₀) * ((m_c x - mσ_fun x) * (β_fun (m_c x) - β_fun (mσ_fun x))) :=
      fun x ↦ by
        have hnp := hβ_σ.2.1 (mσ_fun x) (hmσ_pos x)
        refine ⟨neg_nonneg.mpr hnp, ?_⟩
        by_cases hcmp : mσ_fun x ≤ σ
        · have hm_ge : c₀ / 2 ≤ m_c x - mσ_fun x := by linarith [hc₀_pt x, hσ_le, hcmp]
          have hrw : (m_c x - mσ_fun x) * (β_fun (m_c x) - β_fun (mσ_fun x)) =
              (m_c x - mσ_fun x) * (-β_fun (mσ_fun x)) := by rw [hβ_mc x, zero_sub]
          rw [hrw]
          have hmul : (c₀ / 2) * (-β_fun (mσ_fun x)) ≤
              (m_c x - mσ_fun x) * (-β_fun (mσ_fun x)) :=
            mul_le_mul_of_nonneg_right hm_ge (neg_nonneg.mpr hnp)
          calc -β_fun (mσ_fun x) = (2 / c₀) * ((c₀ / 2) * (-β_fun (mσ_fun x))) := by
                field_simp [hc₀.ne']
            _ ≤ (2 / c₀) * ((m_c x - mσ_fun x) * (-β_fun (mσ_fun x))) :=
                mul_le_mul_of_nonneg_left hmul (by positivity)
        · have hgt : σ < mσ_fun x := lt_of_not_ge hcmp
          have hz : β_fun (mσ_fun x) = 0 := hβ_σ.2.2.2.2 (mσ_fun x) hgt.le
          rw [hz, hβ_mc x]
          simp
    have hdom_cd : IsPeriodicContDiff 0 (fun x ↦
        (2 / c₀) * ((m_c x - mσ_fun x) * (β_fun (m_c x) - β_fun (mσ_fun x)))) :=
      ((hm_c0.sub hmσ0).mul
        ((isPer_comp_zero hβ_σ.1.continuousOn hm_c0 hm_c_pos).sub hβσ_cd)).smul (2 / c₀)
    have hnn : 0 ≤ ∫ x in unitCube d, -β_fun (mσ_fun x) :=
      setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦ (hβ_pt x).1
    have hle := setIntegral_mono_unitCube hβσ_cd.neg.integrable hdom_cd.integrable
      fun x _ ↦ (hβ_pt x).2
    rw [integral_const_mul_unitCube] at hle
    rw [abs_of_nonneg hnn]
    calc ∫ x in unitCube d, -β_fun (mσ_fun x)
        ≤ (2 / c₀) * ∫ x in unitCube d,
            (m_c x - mσ_fun x) * (β_fun (m_c x) - β_fun (mσ_fun x)) := hle
      _ ≤ (2 / c₀) * (C_base * σ) := mul_le_mul_of_nonneg_left hbd_β (by positivity)
      _ ≤ (2 * C_base / c₀) * Real.sqrt σ := by
          rw [show (2 / c₀) * (C_base * σ) = (2 * C_base / c₀) * σ by ring]
          exact mul_le_mul_of_nonneg_left hσ_sub1 (by positivity)
  have ht4 : |∫ x in unitCube d, -(Real.log (mσ_fun x) - Real.log (m_c x))| ≤
      (2 * C_base / c₀ + (2 / c₀) * Km1 + (2 / c₀) * Km2) * Real.sqrt σ := by
    have hpt_log : ∀ x, 0 ≤ (m_c x - mσ_fun x) * (Real.log (m_c x) - Real.log (mσ_fun x)) :=
      fun x ↦ by
        rcases le_total (mσ_fun x) (m_c x) with hle | hge
        · exact mul_nonneg (sub_nonneg.mpr hle)
            (sub_nonneg.mpr (Real.log_le_log (hmσ_pos x) hle))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hge)
            (sub_nonpos.mpr (Real.log_le_log (hm_c_pos x) hge))
    have hlog_pt : ∀ x, |-(Real.log (mσ_fun x) - Real.log (m_c x))| ≤
        (2 / c₀) * ((m_c x - mσ_fun x) * (Real.log (m_c x) - Real.log (mσ_fun x))) +
          (2 / c₀) * |mσ_fun x - m_c x| := fun x ↦ by
      rw [abs_neg, abs_sub_comm (Real.log (mσ_fun x))]
      by_cases hcmp : mσ_fun x ≤ c₀ / 2
      · have hm_ge : c₀ / 2 ≤ m_c x - mσ_fun x := by linarith [hc₀_pt x, hcmp]
        have hlog_pos : 0 ≤ Real.log (m_c x) - Real.log (mσ_fun x) :=
          sub_nonneg.mpr (Real.log_le_log (hmσ_pos x) (by linarith [hc₀_pt x, hcmp]))
        rw [abs_of_nonneg hlog_pos]
        have hmul : (c₀ / 2) * (Real.log (m_c x) - Real.log (mσ_fun x)) ≤
            (m_c x - mσ_fun x) * (Real.log (m_c x) - Real.log (mσ_fun x)) :=
          mul_le_mul_of_nonneg_right hm_ge hlog_pos
        have hnn_a : 0 ≤ (2 / c₀) * |mσ_fun x - m_c x| := by positivity
        calc Real.log (m_c x) - Real.log (mσ_fun x)
            = (2 / c₀) * ((c₀ / 2) * (Real.log (m_c x) - Real.log (mσ_fun x))) := by
              field_simp [hc₀.ne']
          _ ≤ (2 / c₀) * ((m_c x - mσ_fun x) * (Real.log (m_c x) - Real.log (mσ_fun x))) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ ≤ (2 / c₀) * ((m_c x - mσ_fun x) * (Real.log (m_c x) - Real.log (mσ_fun x))) +
                (2 / c₀) * |mσ_fun x - m_c x| := le_add_of_nonneg_right hnn_a
      · have hgt : c₀ / 2 < mσ_fun x := lt_of_not_ge hcmp
        have hmin : c₀ / 2 ≤ min (m_c x) (mσ_fun x) :=
          le_min (by linarith [hc₀_pt x, hc₀]) hgt.le
        have hlip := (abs_log_sub_le_div_min (hm_c_pos x) (hmσ_pos x)).trans
          (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hmin)
        rw [abs_sub_comm (m_c x)] at hlip
        have hnn_log : 0 ≤ (2 / c₀) * ((m_c x - mσ_fun x) *
            (Real.log (m_c x) - Real.log (mσ_fun x))) := mul_nonneg (by positivity) (hpt_log x)
        calc |Real.log (m_c x) - Real.log (mσ_fun x)|
            ≤ |mσ_fun x - m_c x| / (c₀ / 2) := hlip
          _ = (2 / c₀) * |mσ_fun x - m_c x| := by field_simp [hc₀.ne']
          _ ≤ (2 / c₀) * ((m_c x - mσ_fun x) * (Real.log (m_c x) - Real.log (mσ_fun x))) +
                (2 / c₀) * |mσ_fun x - m_c x| := le_add_of_nonneg_left hnn_log
    have hdom_cd : IsPeriodicContDiff 0 (fun x ↦
        (2 / c₀) * ((m_c x - mσ_fun x) * (Real.log (m_c x) - Real.log (mσ_fun x))) +
          (2 / c₀) * |mσ_fun x - m_c x|) := by
      have ha_cd : IsPeriodicContDiff 0 (fun x ↦ |mσ_fun x - m_c x|) :=
        ⟨contDiff_zero.mpr (hmσ0.sub hm_c0).1.continuous.abs, fun x l ↦ by
          dsimp only; rw [hmσ0.2 x l, hm_c0.2 x l]⟩
      exact (((hm_c0.sub hmσ0).mul (hlog_c_cd.sub hlog_σ_cd)).smul (2 / c₀)).add
        (ha_cd.smul (2 / c₀))
    have hi1 : Integrable (fun x ↦ (2 / c₀) *
        ((m_c x - mσ_fun x) * (Real.log (m_c x) - Real.log (mσ_fun x)))) (torusMeasure d) :=
      (((hm_c0.sub hmσ0).mul (hlog_c_cd.sub hlog_σ_cd)).smul (2 / c₀)).integrable
    have hi2 : Integrable (fun x ↦ (2 / c₀) * |mσ_fun x - m_c x|) (torusMeasure d) :=
      ((hmσ0.sub hm_c0).integrable.abs.const_mul _)
    calc |∫ x in unitCube d, -(Real.log (mσ_fun x) - Real.log (m_c x))|
        ≤ ∫ x in unitCube d, |-(Real.log (mσ_fun x) - Real.log (m_c x))| :=
          abs_integral_unitCube_le_integral_abs _
      _ ≤ ∫ x in unitCube d,
            ((2 / c₀) * ((m_c x - mσ_fun x) * (Real.log (m_c x) - Real.log (mσ_fun x))) +
              (2 / c₀) * |mσ_fun x - m_c x|) :=
          setIntegral_mono_unitCube (hlog_σ_cd.sub hlog_c_cd).neg.integrable.abs
            hdom_cd.integrable fun x _ ↦ hlog_pt x
      _ = (2 / c₀) * (∫ x in unitCube d,
            (m_c x - mσ_fun x) * (Real.log (m_c x) - Real.log (mσ_fun x))) +
            (2 / c₀) * (∫ x in unitCube d, |mσ_fun x - m_c x|) := by
          rw [integral_add_unitCube hi1 hi2, integral_const_mul_unitCube,
            integral_const_mul_unitCube]
      _ ≤ (2 / c₀) * (C_base * σ) + (2 / c₀) * ((Km1 + Km2) * Real.sqrt σ) := by gcongr
      _ ≤ (2 * C_base / c₀ + (2 / c₀) * Km1 + (2 / c₀) * Km2) * Real.sqrt σ := by
          have : σ ≤ Real.sqrt σ := hσ_sub1
          have hCnn : 0 ≤ 2 * C_base / c₀ := by positivity
          nlinarith [mul_le_mul_of_nonneg_left this hCnn, show (2 / c₀) * (C_base * σ) =
            (2 * C_base / c₀) * σ by ring]
  have ht5 : |∫ x in unitCube d, -(σ * mσ_fun x)| ≤ (Mm + Km1 + Km2) * Real.sqrt σ := by
    have h_neg : ∫ x in unitCube d, -(σ * mσ_fun x) = -∫ x in unitCube d, σ * mσ_fun x := by
      change ∫ x, _ ∂torusMeasure d = _; exact integral_neg _
    rw [h_neg, abs_neg, integral_const_mul_unitCube, abs_mul, abs_of_pos hσ]
    have hmσ_int : |∫ x in unitCube d, mσ_fun x| ≤ Mm + (Km1 + Km2) * Real.sqrt σ := by
      have hpt : ∀ x, |mσ_fun x| ≤ Mm + |mσ_fun x - m_c x| := fun x ↦ by
        have hadd := abs_add_le (m_c x) (mσ_fun x - m_c x)
        rw [add_sub_cancel] at hadd
        have hmc : |m_c x| ≤ Mm := Real.norm_eq_abs _ ▸ hMm x
        linarith
      have ha_σ : Integrable (fun x ↦ |mσ_fun x|) (torusMeasure d) := hmσ0.integrable.abs
      have ha_dom : Integrable (fun x ↦ Mm + |mσ_fun x - m_c x|) (torusMeasure d) :=
        (integrable_const_unitCube Mm).add ((hmσ0.sub hm_c0).integrable.abs)
      calc |∫ x in unitCube d, mσ_fun x|
          ≤ ∫ x in unitCube d, |mσ_fun x| := abs_integral_unitCube_le_integral_abs _
        _ ≤ ∫ x in unitCube d, (Mm + |mσ_fun x - m_c x|) :=
            setIntegral_mono_unitCube ha_σ ha_dom fun x _ ↦ hpt x
        _ = Mm + ∫ x in unitCube d, |mσ_fun x - m_c x| := by
            rw [integral_add_unitCube (integrable_const_unitCube Mm)
              ((hmσ0.sub hm_c0).integrable.abs), integral_const_unitCube]
        _ ≤ Mm + (Km1 + Km2) * Real.sqrt σ := add_le_add le_rfl hm_diff_int
    have hrt1 : Real.sqrt σ ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hσ1.le
    calc σ * |∫ x in unitCube d, mσ_fun x|
        ≤ σ * (Mm + (Km1 + Km2) * Real.sqrt σ) := mul_le_mul_of_nonneg_left hmσ_int hσ.le
      _ ≤ Real.sqrt σ * (Mm + (Km1 + Km2) * 1) := by
          exact mul_le_mul hσ_sub1 (by gcongr)
            (add_nonneg hMm0 (mul_nonneg (add_nonneg hKm1_nn hKm2_nn) (Real.sqrt_nonneg _)))
            (Real.sqrt_nonneg _)
      _ = (Mm + Km1 + Km2) * Real.sqrt σ := by ring
  have h_split_int : ∫ x in unitCube d,
      (-⟪P.b x, ∇ u_c x - ∇ uσ_top x⟫_ℝ - (‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2) -
        β_fun (mσ_fun x) - (Real.log (mσ_fun x) - Real.log (m_c x)) - σ * mσ_fun x) =
      (∫ x in unitCube d, -⟪P.b x, ∇ u_c x - ∇ uσ_top x⟫_ℝ) +
      (∫ x in unitCube d, -(‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2)) +
      (∫ x in unitCube d, -β_fun (mσ_fun x)) +
      (∫ x in unitCube d, -(Real.log (mσ_fun x) - Real.log (m_c x))) +
      (∫ x in unitCube d, -(σ * mσ_fun x)) := by
    have i1 : Integrable (fun x ↦ -⟪P.b x, ∇ u_c x - ∇ uσ_top x⟫_ℝ) (torusMeasure d) :=
      (hb0.inner (hDu_c0.sub hDuσ0)).integrable.neg
    have i2 : Integrable (fun x ↦ -(‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2))
        (torusMeasure d) := (hns_uc.sub hns_uσ).integrable.neg
    have i3 : Integrable (fun x ↦ -β_fun (mσ_fun x)) (torusMeasure d) :=
      hβσ_cd.neg.integrable
    have i4 : Integrable (fun x ↦ -(Real.log (mσ_fun x) - Real.log (m_c x)))
        (torusMeasure d) := (hlog_σ_cd.sub hlog_c_cd).neg.integrable
    have i5 : Integrable (fun x ↦ -(σ * mσ_fun x)) (torusMeasure d) :=
      (hmσ0.smul σ).integrable.neg
    have i12 : Integrable (fun x ↦ -⟪P.b x, ∇ u_c x - ∇ uσ_top x⟫_ℝ +
        -(‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2)) (torusMeasure d) := i1.add i2
    have i123 : Integrable (fun x ↦ -⟪P.b x, ∇ u_c x - ∇ uσ_top x⟫_ℝ +
        -(‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2) + -β_fun (mσ_fun x))
        (torusMeasure d) := i12.add i3
    have i1234 : Integrable (fun x ↦ -⟪P.b x, ∇ u_c x - ∇ uσ_top x⟫_ℝ +
        -(‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2) + -β_fun (mσ_fun x) +
        -(Real.log (mσ_fun x) - Real.log (m_c x))) (torusMeasure d) := i123.add i4
    have hsub : (fun x ↦ -⟪P.b x, ∇ u_c x - ∇ uσ_top x⟫_ℝ -
        (‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2) - β_fun (mσ_fun x) -
        (Real.log (mσ_fun x) - Real.log (m_c x)) - σ * mσ_fun x) =
        fun x ↦ -⟪P.b x, ∇ u_c x - ∇ uσ_top x⟫_ℝ +
          -(‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ_top x‖ ^ 2 / 2) + -β_fun (mσ_fun x) +
          -(Real.log (mσ_fun x) - Real.log (m_c x)) + -(σ * mσ_fun x) :=
      funext fun _ ↦ by ring
    rw [hsub, integral_add_unitCube i1234 i5, integral_add_unitCube i123 i4,
      integral_add_unitCube i12 i3, integral_add_unitCube i1 i2]
  rw [heq_mean, h_split_int]
  have h5 : ∀ a b c d e : ℝ, |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| :=
    fun a b c d e ↦ by
      have ha1 := abs_add_le (a + b + c + d) e
      have ha2 := abs_add_le (a + b + c) d
      have ha3 := abs_add_le (a + b) c
      have ha4 := abs_add_le a b
      linarith [ha1, ha2, ha3, ha4]
  refine (h5 _ _ _ _ _).trans ?_
  dsimp only [Km1, Km2, Ku1] at ht1 ht2 ht3 ht4 ht5 ⊢
  linarith [ht1, ht2, ht3, ht4, ht5]

private lemma conv_W12_bound {d : ℕ} {u u_c uσ_fun : Euc d → ℝ}
    {Kgrad Kmean σ : ℝ}
    (hu_W12 : MemPeriodicW1p 2 u)
    (hu_c_cd : IsPeriodicContDiff 2 u_c) (huσ_top : IsPeriodicContDiff ∞ uσ_fun)
    (hu_ae : u_c =ᵐ[torusMeasure d] u) (hσ : 0 < σ)
    (hKgrad0 : 0 ≤ Kgrad)
    (hgrad_sq_bd : ∫ x in unitCube d, ‖∇ u_c x - ∇ uσ_fun x‖ ^ 2 ≤ Kgrad ^ 2 * σ)
    (hmean_bd : |∫ x in unitCube d, (u_c x - uσ_fun x)| ≤ Kmean * Real.sqrt σ) :
    periodicW1pNorm d 2 (fun x ↦ uσ_fun x - u x) ≤
      ((1 + (2 * Real.pi)⁻¹) * Kgrad + Kmean) * Real.sqrt σ := by
  have hDu_c0 : IsPeriodicContDiff 0 (∇ u_c) := (isPer_grad_one_of_two hu_c_cd).of_le bot_le
  have hDuσ0 : IsPeriodicContDiff 0 (∇ uσ_fun) :=
    (isPer_grad_one_of_two (isPer_coe 2 huσ_top)).of_le bot_le
  have hgrad_rt_bd : Real.sqrt (∫ x in unitCube d, ‖∇ u_c x - ∇ uσ_fun x‖ ^ 2) ≤
      Kgrad * Real.sqrt σ := by
    calc Real.sqrt (∫ x in unitCube d, ‖∇ u_c x - ∇ uσ_fun x‖ ^ 2)
        ≤ Real.sqrt (Kgrad ^ 2 * σ) := Real.sqrt_le_sqrt hgrad_sq_bd
      _ = Kgrad * Real.sqrt σ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hKgrad0]
  have hu_diff_W12 : MemPeriodicW1p 2 (fun x ↦ u_c x - uσ_fun x) :=
    ((hu_c_cd.of_le (by simp)).memPeriodicW1p 2).sub
      ((huσ_top.of_le (WithTop.coe_le_coe.mpr (by simp : (1 : ℕ∞) ≤ ⊤))).memPeriodicW1p 2)
  have hDu_diff_ae : periodicWeakGrad (fun x ↦ u_c x - uσ_fun x) =ᵐ[torusMeasure d]
      fun x ↦ ∇ u_c x - ∇ uσ_fun x := by
    have hsub := (((hu_c_cd.of_le (by simp)).memPeriodicW1p 2).hasPeriodicWeakGrad.sub
      ((huσ_top.of_le (WithTop.coe_le_coe.mpr
        (by simp : (1 : ℕ∞) ≤ ⊤))).memPeriodicW1p 2).hasPeriodicWeakGrad).periodicWeakGrad_ae_eq
    filter_upwards [hsub, (hu_c_cd.of_le (by simp)).hasPeriodicWeakGrad.periodicWeakGrad_ae_eq,
      (huσ_top.of_le (WithTop.coe_le_coe.mpr
        (by simp : (1 : ℕ∞) ≤ ⊤))).hasPeriodicWeakGrad.periodicWeakGrad_ae_eq]
      with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have hpoinc := torus_poincare_wirtinger_norm_le hu_diff_W12
  have hgrad_congr : ∫ x in unitCube d,
      ‖periodicWeakGrad (fun x ↦ u_c x - uσ_fun x) x‖ ^ 2 =
      ∫ x in unitCube d, ‖∇ u_c x - ∇ uσ_fun x‖ ^ 2 := by
    rw [← torusMeasure_eq]
    refine integral_congr_ae ?_
    filter_upwards [hDu_diff_ae] with x hx; rw [hx]
  have hL2_val : (eLpNorm (fun x ↦ u_c x - uσ_fun x) 2 (torusMeasure d)).toReal ≤
      ((2 * Real.pi)⁻¹ * Kgrad + Kmean) * Real.sqrt σ := by
    have hnorm : (eLpNorm (fun x ↦ u_c x - uσ_fun x) 2 (torusMeasure d)).toReal =
        ‖hu_diff_W12.memLp.toLp (fun x ↦ u_c x - uσ_fun x)‖ := by
      rw [Lp.norm_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae hu_diff_W12.memLp.coeFn_toLp.symm)
    rw [hnorm]
    rw [hgrad_congr] at hpoinc
    calc ‖hu_diff_W12.memLp.toLp (fun x ↦ u_c x - uσ_fun x)‖
        ≤ (2 * Real.pi)⁻¹ * Real.sqrt (∫ x in unitCube d, ‖∇ u_c x - ∇ uσ_fun x‖ ^ 2) +
            |∫ x in unitCube d, (u_c x - uσ_fun x)| := hpoinc
      _ ≤ (2 * Real.pi)⁻¹ * (Kgrad * Real.sqrt σ) + Kmean * Real.sqrt σ := by
          have : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
          gcongr
      _ = ((2 * Real.pi)⁻¹ * Kgrad + Kmean) * Real.sqrt σ := by ring
  have hL2_grad : (eLpNorm (periodicWeakGrad (fun x ↦ u_c x - uσ_fun x)) 2
      (torusMeasure d)).toReal ≤ Kgrad * Real.sqrt σ := by
    rw [eLpNorm_congr_ae hDu_diff_ae]
    have hbd := eLpNorm_two_toReal_le_sqrt (hDu_c0.sub hDuσ0 |>.memLp 2)
      (mul_nonneg (sq_nonneg Kgrad) hσ.le) hgrad_sq_bd
    calc (eLpNorm (fun x ↦ ∇ u_c x - ∇ uσ_fun x) 2 (torusMeasure d)).toReal
        ≤ Real.sqrt (Kgrad ^ 2 * σ) := hbd
      _ = Kgrad * Real.sqrt σ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hKgrad0]
  have hu_ae_w : (fun x ↦ uσ_fun x - u x) =ᵐ[torusMeasure d] fun x ↦ -(u_c x - uσ_fun x) := by
    filter_upwards [hu_ae] with x hx; rw [hx]; ring
  have hu_wg_w : periodicWeakGrad (fun x ↦ uσ_fun x - u x) =ᵐ[torusMeasure d]
      fun x ↦ -periodicWeakGrad (fun x ↦ u_c x - uσ_fun x) x := by
    have hu_σu_W12 : MemPeriodicW1p 2 (fun x ↦ uσ_fun x - u x) :=
      ((huσ_top.of_le (WithTop.coe_le_coe.mpr (by simp : (1 : ℕ∞) ≤ ⊤))).memPeriodicW1p 2).sub
        hu_W12
    have hw1 := hu_σu_W12.hasPeriodicWeakGrad
    have hw2 := (hu_diff_W12.hasPeriodicWeakGrad.neg).congr_ae hu_ae_w.symm EventuallyEq.rfl
    exact hw1.ae_eq hw2
  rw [periodicW1pNorm_def, eLpNorm_congr_ae hu_ae_w, eLpNorm_congr_ae hu_wg_w]
  change (eLpNorm (-(fun x ↦ u_c x - uσ_fun x)) 2 (torusMeasure d)).toReal +
      (eLpNorm (-(periodicWeakGrad (fun x ↦ u_c x - uσ_fun x))) 2
        (torusMeasure d)).toReal ≤ _
  rw [eLpNorm_neg, eLpNorm_neg]
  linarith [hL2_val, hL2_grad]

/-- **Theorem 5.12 (`\label{Th:strong-conv}`)**: Strong `L¹ × W^{1,2}` convergence of the
classical regularized solutions `(m_σ, u_σ)` of `\eqref{Rmfg}` to a sufficiently regular strong
solution `(m, u)` of Problem 4 (`\label{Qproblem-log}`, `d + 10 < 4 * k` i.e.
`2k - 4 > d/2 + 1`) as `σ → 0+`. -/
theorem theorem_5_12_strong_convergence {d k : ℕ} (hk : d + 10 < 4 * k)
    {P : LogQuadraticProblem d} {m u : Euc d → ℝ}
    (hm_H : MemPeriodicH2k k m) (hu_H : MemPeriodicH2k k u)
    (hstrong : IsQuadraticStrongSol P.toQuadratic 2 2 m u)
    (hm_pos : Assump2_2 m) {q : ℝ} {β : ℝ → ℝ → ℝ}
    {mσ uσ : ℝ → Euc d → ℝ}
    (hβ : ∀ σ ∈ Ioo (0 : ℝ) 1, IsAdmissiblePenalty σ q (β σ))
    (hreg : ∀ σ ∈ Ioo (0 : ℝ) 1,
      IsRegularizedClassicalSol P k σ (β σ) (mσ σ) (uσ σ)) :
    ∀ ε > 0, ∃ σ₀ ∈ Ioo (0 : ℝ) 1, ∀ σ ∈ Ioo 0 σ₀,
      (eLpNorm (fun x ↦ mσ σ x - m x) 1 (torusMeasure d)).toReal < ε ∧
      periodicW1pNorm d 2 (fun x ↦ uσ σ x - u x) < ε := by
  let mSob : UnitAddTorus.PeriodicSobolev d 1 (2 * k) :=
    ⟨torusL2Equiv d (hm_H.choose.toLp m), hm_H.choose_spec⟩
  let uSob : UnitAddTorus.PeriodicSobolev d 1 (2 * k) :=
    ⟨torusL2Equiv d (hu_H.choose.toLp u), hu_H.choose_spec⟩
  let m_c : Euc d → ℝ := fourierEval mSob
  let u_c : Euc d → ℝ := fourierEval uSob
  obtain ⟨hm_c_cd, hu_c_cd, hm_ae, hu_ae, _, _, ⟨c₀, hc₀, hc₀_pt⟩, heq1_pt, heq2_pt⟩ :=
    pointwise_strong_log_eqs hk P hm_H hu_H hstrong hm_pos
  change IsPeriodicContDiff 2 m_c at hm_c_cd
  change IsPeriodicContDiff 2 u_c at hu_c_cd
  change m_c =ᵐ[torusMeasure d] m at hm_ae
  change u_c =ᵐ[torusMeasure d] u at hu_ae
  change ∀ x, c₀ ≤ m_c x at hc₀_pt
  let C_base : ℝ := (HΔNormSq k mSob + HΔNormSq k uSob) / 2
  obtain ⟨hC_base0, hkey⟩ :=
    key_comparison_bounds hk hm_H hu_H hc₀ hc₀_pt heq1_pt heq2_pt
  have hm_c0 : IsPeriodicContDiff 0 m_c := hm_c_cd.of_le bot_le
  have hDu_c0 : IsPeriodicContDiff 0 (∇ u_c) := (isPer_grad_one_of_two hu_c_cd).of_le bot_le
  have hb0 : IsPeriodicContDiff 0 P.b := isPer_coe 0 P.hb
  obtain ⟨Mm, _, hMm⟩ := hm_c0.bounded
  obtain ⟨MDu, _, hMDu⟩ := hDu_c0.bounded
  obtain ⟨Mb, _, hMb⟩ := hb0.bounded
  have hMm0 : 0 ≤ Mm := (norm_nonneg (m_c 0)).trans (hMm 0)
  have hMDu0 : 0 ≤ MDu := (norm_nonneg (∇ u_c 0)).trans (hMDu 0)
  have hMb0 : 0 ≤ Mb := (norm_nonneg (P.b 0)).trans (hMb 0)
  let Km1 : ℝ := Real.sqrt (Mm * C_base)
  let Km2 : ℝ := C_base / 4
  let Ku1 : ℝ := Real.sqrt (2 * C_base / c₀)
  let Kmean : ℝ := Mb * Ku1 + MDu * Ku1 + Ku1 ^ 2 / 2 + 2 * C_base / c₀ +
    2 * C_base / c₀ + (2 / c₀) * Km1 + (2 / c₀) * Km2 + (Mm + Km1 + Km2)
  let Kgrad : ℝ := Ku1
  let KW12 : ℝ := (1 + (2 * Real.pi)⁻¹) * Kgrad + Kmean
  have hK_nn : 0 ≤ Km1 ∧ 0 ≤ Km2 ∧ 0 ≤ Ku1 ∧ 0 ≤ Kmean ∧ 0 ≤ KW12 := by
    refine ⟨by positivity, by positivity, by positivity, ?_, ?_⟩
    · have hKm1 : 0 ≤ Km1 := by positivity
      have hKm2 : 0 ≤ Km2 := by positivity
      have hp1 : 0 ≤ Mb * Ku1 := by positivity
      have hp2 : 0 ≤ MDu * Ku1 := by positivity
      have hp3 : 0 ≤ Ku1 ^ 2 / 2 := by positivity
      have hp4 : 0 ≤ 2 * C_base / c₀ := by positivity
      have hp5 : 0 ≤ (2 / c₀) * Km1 := by positivity
      have hp6 : 0 ≤ (2 / c₀) * Km2 := by positivity
      dsimp only [Kmean]
      linarith [hp1, hp2, hp3, hp4, hp5, hp6, hMm0, hKm1, hKm2]
    · have hp : 0 ≤ (1 + (2 * Real.pi)⁻¹) * Kgrad := mul_nonneg (by positivity) (by positivity)
      have hKm1 : 0 ≤ Km1 := by positivity
      have hKm2 : 0 ≤ Km2 := by positivity
      have hKu1 : 0 ≤ Ku1 := by positivity
      have hp1 : 0 ≤ Mb * Ku1 := by positivity
      have hp2 : 0 ≤ MDu * Ku1 := by positivity
      have hp3 : 0 ≤ Ku1 ^ 2 / 2 := by positivity
      have hp4 : 0 ≤ 2 * C_base / c₀ := by positivity
      have hp5 : 0 ≤ (2 / c₀) * Km1 := by positivity
      have hp6 : 0 ≤ (2 / c₀) * Km2 := by positivity
      dsimp only [KW12, Kmean, Kgrad]
      linarith [hp, hp1, hp2, hp3, hp4, hp5, hp6, hMm0, hKm1, hKm2, hKu1]
  have hbound : ∀ {σ : ℝ}, σ ∈ Ioo 0 (min 1 (c₀ / 2)) →
      (eLpNorm (fun x ↦ mσ σ x - m x) 1 (torusMeasure d)).toReal ≤
        (Km1 + Km2) * Real.sqrt σ ∧
      periodicW1pNorm d 2 (fun x ↦ uσ σ x - u x) ≤ KW12 * Real.sqrt σ := by
    intro σ hσ_in
    have hσ : 0 < σ := hσ_in.1
    have hσ1 : σ < 1 := hσ_in.2.trans_le (min_le_left _ _)
    have hσ_le : σ ≤ c₀ / 2 := (hσ_in.2.trans_le (min_le_right _ _)).le
    have hσ_sub1 : σ ≤ Real.sqrt σ := by
      have : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ.le
      nlinarith [Real.sqrt_pos.mpr hσ]
    have hβ_σ := hβ σ ⟨hσ, hσ1⟩
    have hreg_σ := hreg σ ⟨hσ, hσ1⟩
    obtain ⟨hmσ_top, huσ_top, hmσ_pos, hr1, hr2⟩ := hreg_σ
    have hmσ0 : IsPeriodicContDiff 0 (mσ σ) := hmσ_top.of_le bot_le
    have hDuσ0 : IsPeriodicContDiff 0 (∇ (uσ σ)) :=
      (isPer_grad_one_of_two (isPer_coe 2 huσ_top)).of_le bot_le
    have hkey_σ : (1 / 2) * (∫ x in unitCube d, (m_c x + mσ σ x) * ‖∇ u_c x - ∇ (uσ σ) x‖ ^ 2) +
        (∫ x in unitCube d, (m_c x - mσ σ x) * (β σ (m_c x) - β σ (mσ σ x))) +
        (∫ x in unitCube d, (m_c x - mσ σ x) * (Real.log (m_c x) - Real.log (mσ σ x))) ≤
        C_base * σ := hkey hσ hσ_le hβ_σ ⟨hmσ_top, huσ_top, hmσ_pos, hr1, hr2⟩
    have hm_c_pos : ∀ x, 0 < m_c x := fun x ↦ hc₀.trans_le (hc₀_pt x)
    have hpt_grad : ∀ x, 0 ≤ (m_c x + mσ σ x) * ‖∇ u_c x - ∇ (uσ σ) x‖ ^ 2 := fun x ↦ by
      have : 0 < m_c x + mσ σ x := add_pos (hm_c_pos x) (hmσ_pos x)
      positivity
    have hpt_β : ∀ x, 0 ≤ (m_c x - mσ σ x) * (β σ (m_c x) - β σ (mσ σ x)) := fun x ↦ by
      rcases le_total (mσ σ x) (m_c x) with hle | hge
      · exact mul_nonneg (sub_nonneg.mpr hle)
          (sub_nonneg.mpr (hβ_σ.monotoneOn (hmσ_pos x) (hm_c_pos x) hle))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hge)
          (sub_nonpos.mpr (hβ_σ.monotoneOn (hm_c_pos x) (hmσ_pos x) hge))
    have hpt_log : ∀ x, 0 ≤ (m_c x - mσ σ x) * (Real.log (m_c x) - Real.log (mσ σ x)) :=
      fun x ↦ by
        rcases le_total (mσ σ x) (m_c x) with hle | hge
        · exact mul_nonneg (sub_nonneg.mpr hle)
            (sub_nonneg.mpr (Real.log_le_log (hmσ_pos x) hle))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hge)
            (sub_nonpos.mpr (Real.log_le_log (hm_c_pos x) hge))
    have hnn_grad : 0 ≤ (1 / 2) * ∫ x in unitCube d,
        (m_c x + mσ σ x) * ‖∇ u_c x - ∇ (uσ σ) x‖ ^ 2 :=
      mul_nonneg (by norm_num) (setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦ hpt_grad x)
    have hnn_β : 0 ≤ ∫ x in unitCube d, (m_c x - mσ σ x) * (β σ (m_c x) - β σ (mσ σ x)) :=
      setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦ hpt_β x
    have hnn_log : 0 ≤ ∫ x in unitCube d, (m_c x - mσ σ x) *
        (Real.log (m_c x) - Real.log (mσ σ x)) :=
      setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦ hpt_log x
    have hbd_grad : (1 / 2) * ∫ x in unitCube d, (m_c x + mσ σ x) * ‖∇ u_c x - ∇ (uσ σ) x‖ ^ 2 ≤
        C_base * σ := by linarith
    have hbd_β : ∫ x in unitCube d, (m_c x - mσ σ x) * (β σ (m_c x) - β σ (mσ σ x)) ≤
        C_base * σ := by linarith
    have hbd_log : ∫ x in unitCube d, (m_c x - mσ σ x) * (Real.log (m_c x) - Real.log (mσ σ x)) ≤
        C_base * σ := by linarith
    have hm_diff_int := conv_density_L1_bound hm_c0 hmσ0 hm_c_pos hmσ_pos hMm hMm0 hC_base0
      hσ hσ_sub1 hbd_log
    have hm_L1_bd : (eLpNorm (fun x ↦ mσ σ x - m x) 1 (torusMeasure d)).toReal ≤
        (Km1 + Km2) * Real.sqrt σ := by
      have hae_m : (fun x ↦ mσ σ x - m x) =ᵐ[torusMeasure d] fun x ↦ mσ σ x - m_c x := by
        filter_upwards [hm_ae] with x hx; rw [hx]
      rw [eLpNorm_congr_ae hae_m,
        eLpNorm_one_toReal_eq_integral_abs ((hmσ0.sub hm_c0).memLp 1)]
      exact hm_diff_int
    have hgrad_sq_bd := conv_grad_L2_bound hm_c0 hmσ0 hDu_c0 hDuσ0 hc₀ hc₀_pt hmσ_pos
      hC_base0 hbd_grad
    have hmean_bd := conv_mean_diff_bound (by omega : 1 ≤ k) P hm_c0 hmσ_top hu_c_cd huσ_top hb0
      hMm hMm0 hMDu hMb hMb0 hc₀ hc₀_pt hmσ_pos hC_base0 hσ hσ1 hσ_le hσ_sub1 hβ_σ heq1_pt hr1
      hbd_β hbd_log hm_diff_int hgrad_sq_bd
    have hu_W12_bd := conv_W12_bound hstrong.2.1 hu_c_cd huσ_top hu_ae hσ hK_nn.2.2.1
      hgrad_sq_bd hmean_bd
    exact ⟨hm_L1_bd, hu_W12_bd⟩
  intro ε hε
  let M_all : ℝ := Km1 + Km2 + KW12 + 1
  have hM_all : 0 < M_all := by
    have : 0 ≤ Km1 + Km2 + KW12 := add_nonneg (add_nonneg hK_nn.1 hK_nn.2.1) hK_nn.2.2.2.2
    linarith
  let σ₀ : ℝ := min (min (1 / 2 : ℝ) (c₀ / 2)) ((ε / M_all) ^ 2)
  have hσ₀_pos : 0 < σ₀ :=
    lt_min (lt_min (by norm_num) (half_pos hc₀)) (sq_pos_of_pos (div_pos hε hM_all))
  have hσ₀_lt1 : σ₀ < 1 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  refine ⟨σ₀, ⟨hσ₀_pos, hσ₀_lt1⟩, fun σ hσ ↦ ?_⟩
  have hσ_min : σ ∈ Ioo 0 (min 1 (c₀ / 2)) :=
    ⟨hσ.1, hσ.2.trans_le (le_min
      ((min_le_left _ _).trans ((min_le_left (1 / 2) (c₀ / 2)).trans (by norm_num)))
      ((min_le_left _ _).trans (min_le_right _ _)))⟩
  have hrt : Real.sqrt σ ≤ ε / M_all := by
    have hsq : σ ≤ (ε / M_all) ^ 2 := hσ.2.le.trans (min_le_right _ _)
    calc Real.sqrt σ ≤ Real.sqrt ((ε / M_all) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ε / M_all := Real.sqrt_sq (div_pos hε hM_all).le
  obtain ⟨hm_b, hu_b⟩ := hbound hσ_min
  have hM_lt : (Km1 + Km2) * Real.sqrt σ < ε := by
    have h1 : (Km1 + Km2) * Real.sqrt σ ≤ (Km1 + Km2) * (ε / M_all) :=
      mul_le_mul_of_nonneg_left hrt (add_nonneg hK_nn.1 hK_nn.2.1)
    have h2 : Km1 + Km2 < M_all := by dsimp only [M_all]; linarith [hK_nn.2.2.2.2]
    have h3 : (Km1 + Km2) * (ε / M_all) < M_all * (ε / M_all) :=
      mul_lt_mul_of_pos_right h2 (div_pos hε hM_all)
    rw [mul_div_cancel₀ _ hM_all.ne'] at h3
    exact h1.trans_lt h3
  have hU_lt : KW12 * Real.sqrt σ < ε := by
    have h1 : KW12 * Real.sqrt σ ≤ KW12 * (ε / M_all) :=
      mul_le_mul_of_nonneg_left hrt hK_nn.2.2.2.2
    have h2 : KW12 < M_all := by
      dsimp only [M_all]; linarith [add_nonneg hK_nn.1 hK_nn.2.1]
    have h3 : KW12 * (ε / M_all) < M_all * (ε / M_all) :=
      mul_lt_mul_of_pos_right h2 (div_pos hε hM_all)
    rw [mul_div_cancel₀ _ hM_all.ne'] at h3
    exact h1.trans_lt h3
  exact ⟨hm_b.trans_lt hM_lt, hu_b.trans_lt hU_lt⟩

/-- Filter-convergence formulation of Theorem 5.12 (`\label{Th:strong-conv}`): as `σ → 0+`,
`(m_σ, u_σ) → (m, u)` strongly in `L¹(𝕋^d) × W^{1,2}(𝕋^d)`. -/
theorem theorem_5_12_strong_convergence_tendsto {d k : ℕ} (hk : d + 10 < 4 * k)
    {P : LogQuadraticProblem d} {m u : Euc d → ℝ}
    (hm_H : MemPeriodicH2k k m) (hu_H : MemPeriodicH2k k u)
    (hstrong : IsQuadraticStrongSol P.toQuadratic 2 2 m u)
    (hm_pos : Assump2_2 m) {q : ℝ} {β : ℝ → ℝ → ℝ}
    {mσ uσ : ℝ → Euc d → ℝ}
    (hβ : ∀ σ ∈ Ioo (0 : ℝ) 1, IsAdmissiblePenalty σ q (β σ))
    (hreg : ∀ σ ∈ Ioo (0 : ℝ) 1,
      IsRegularizedClassicalSol P k σ (β σ) (mσ σ) (uσ σ)) :
    Tendsto (fun σ ↦ (eLpNorm (fun x ↦ mσ σ x - m x) 1 (torusMeasure d)).toReal)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun σ ↦ periodicW1pNorm d 2 (fun x ↦ uσ σ x - u x)) (𝓝[>] 0) (𝓝 0) := by
  have hconv := theorem_5_12_strong_convergence hk hm_H hu_H hstrong hm_pos hβ hreg
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨σ₀, hσ₀, hb⟩ := hconv ε hε
    filter_upwards [Ioo_mem_nhdsGT hσ₀.1] with σ hσ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (hb σ hσ).1
  · obtain ⟨σ₀, hσ₀, hb⟩ := hconv ε hε
    filter_upwards [Ioo_mem_nhdsGT hσ₀.1] with σ hσ
    have hnn : 0 ≤ periodicW1pNorm d 2 (fun x ↦ uσ σ x - u x) := by
      rw [periodicW1pNorm_def]
      exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (hb σ hσ).2

end Theorem5_12

/-! ### 2. Unconditional Non-Degenerate Witness (`Theorem 5.12`) -/

section Witness

private def witSCLogProb : LogQuadraticProblem 1 where
  a _ := 1
  b _ := 0
  V _ := 0
  ha := ⟨contDiff_const, IsUnitPeriodic.const 1⟩
  ha_pos _ := zero_lt_one
  hb := ⟨contDiff_const, IsUnitPeriodic.const 0⟩
  hV := ⟨contDiff_const, IsUnitPeriodic.const 0⟩

private def witRegPair (σ : ℝ) : (Euc 1 → ℝ) × (Euc 1 → ℝ) := by
  classical
  exact if h : σ ∈ Ioo (0 : ℝ) 1 then
    let hex := exists_regularized_classical_sol (by decide : 1 + 4 < 4 * 3)
      witSCLogProb h (by norm_num : ((1 : ℕ) : ℝ) < 2)
      (isAdmissiblePenalty_betaSigma h.1 (by norm_num : (0 : ℝ) < 2))
    (hex.choose, hex.choose_spec.choose)
  else (fun _ ↦ 1, fun _ ↦ 0)

private lemma witRegPair_spec {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    IsRegularizedClassicalSol witSCLogProb 3 σ (betaSigma σ 2)
      (witRegPair σ).1 (witRegPair σ).2 := by
  classical
  dsimp only [witRegPair]
  split_ifs
  exact (exists_regularized_classical_sol (by decide : 1 + 4 < 4 * 3)
    witSCLogProb hσ (by norm_num : ((1 : ℕ) : ℝ) < 2)
    (isAdmissiblePenalty_betaSigma hσ.1 (by norm_num : (0 : ℝ) < 2))).choose_spec.choose_spec

/-- Unconditional non-degenerate joint-hypothesis witness for `theorem_5_12_strong_convergence`
and `theorem_5_12_strong_convergence_tendsto` (`\label{Th:strong-conv}`) on `𝕋¹`. -/
theorem witness_theorem_5_12_strong_convergence :
    ∃ (d k : ℕ) (_ : d + 10 < 4 * k) (P : LogQuadraticProblem d) (m u : Euc d → ℝ)
      (_ : MemPeriodicH2k k m) (_ : MemPeriodicH2k k u)
      (_ : IsQuadraticStrongSol P.toQuadratic 2 2 m u)
      (_ : Assump2_2 m) (q : ℝ) (β : ℝ → ℝ → ℝ) (mσ uσ : ℝ → Euc d → ℝ),
      (∀ σ ∈ Ioo (0 : ℝ) 1, IsAdmissiblePenalty σ q (β σ)) ∧
      (∀ σ ∈ Ioo (0 : ℝ) 1, IsRegularizedClassicalSol P k σ (β σ) (mσ σ) (uσ σ)) ∧
      Tendsto (fun σ ↦ (eLpNorm (fun x ↦ mσ σ x - m x) 1 (torusMeasure d)).toReal)
          (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun σ ↦ periodicW1pNorm d 2 (fun x ↦ uσ σ x - u x)) (𝓝[>] 0) (𝓝 0) := by
  let m : Euc 1 → ℝ := fun _ ↦ 1
  let u : Euc 1 → ℝ := fun _ ↦ 0
  have hm_cd : IsPeriodicContDiff ((2 * 3 : ℕ) : WithTop ℕ∞) m :=
    ⟨contDiff_const, IsUnitPeriodic.const 1⟩
  have hu_cd : IsPeriodicContDiff ((2 * 3 : ℕ) : WithTop ℕ∞) u :=
    ⟨contDiff_const, IsUnitPeriodic.const 0⟩
  have hm_H : MemPeriodicH2k 3 m :=
    ⟨(hm_cd.of_le bot_le).memLp 2, memPeriodicSobolev_of_isPeriodicContDiff (2 * 3) hm_cd⟩
  have hu_H : MemPeriodicH2k 3 u :=
    ⟨(hu_cd.of_le bot_le).memLp 2, memPeriodicSobolev_of_isPeriodicContDiff (2 * 3) hu_cd⟩
  have hm_top : IsPeriodicContDiff ∞ m := ⟨contDiff_const, IsUnitPeriodic.const 1⟩
  have hu_top : IsPeriodicContDiff ∞ u := ⟨contDiff_const, IsUnitPeriodic.const 0⟩
  have hm_W1 : MemPeriodicW1p 2 m :=
    (hm_top.of_le (WithTop.coe_le_coe.mpr (by simp : (1 : ℕ∞) ≤ ⊤))).memPeriodicW1p 2
  have hu_W1 : MemPeriodicW1p 2 u :=
    (hu_top.of_le (WithTop.coe_le_coe.mpr (by simp : (1 : ℕ∞) ≤ ⊤))).memPeriodicW1p 2
  have hu_wg : periodicWeakGrad u =ᵐ[torusMeasure 1] 0 := by
    filter_upwards [(hu_top.of_le (WithTop.coe_le_coe.mpr
      (by simp : (1 : ℕ∞) ≤ ⊤))).hasPeriodicWeakGrad.periodicWeakGrad_ae_eq] with x hx
    rw [Pi.zero_apply, hx]
    exact congrFun (gradient_const' (0 : ℝ)) x
  have hm_wg : periodicWeakGrad m =ᵐ[torusMeasure 1] 0 := by
    filter_upwards [(hm_top.of_le (WithTop.coe_le_coe.mpr
      (by simp : (1 : ℕ∞) ≤ ⊤))).hasPeriodicWeakGrad.periodicWeakGrad_ae_eq] with x hx
    rw [Pi.zero_apply, hx]
    exact congrFun (gradient_const' (1 : ℝ)) x
  have hstrong : IsQuadraticStrongSol witSCLogProb.toQuadratic 2 2 m u := by
    refine ⟨hm_W1, hu_W1, ae_of_all _ fun _ ↦ zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
    · simp [witSCLogProb, m]
    · exact (integrable_zero _ _ _).congr (hu_wg.mono fun x hx ↦ by simp [hx])
    · exact (integrable_zero _ _ _).congr (hu_wg.mono fun x hx ↦ by simp [hx])
    · intro φ _
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hu_wg] with x hx
      simp [witSCLogProb, m, u, hx]
    · intro ψ _
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hm_wg, hu_wg] with x hmx hux
      simp [witSCLogProb, m, u, hmx, hux]
  have hm_pos : Assump2_2 m := ⟨1, zero_lt_one, ae_of_all _ fun _ ↦ le_rfl⟩
  let β : ℝ → ℝ → ℝ := fun σ ↦ betaSigma σ 2
  let mσ : ℝ → Euc 1 → ℝ := fun σ ↦ (witRegPair σ).1
  let uσ : ℝ → Euc 1 → ℝ := fun σ ↦ (witRegPair σ).2
  have hβ : ∀ σ ∈ Ioo (0 : ℝ) 1, IsAdmissiblePenalty σ 2 (β σ) := fun σ hσ ↦
    isAdmissiblePenalty_betaSigma hσ.1 (by norm_num : (0 : ℝ) < 2)
  have hreg : ∀ σ ∈ Ioo (0 : ℝ) 1,
      IsRegularizedClassicalSol witSCLogProb 3 σ (β σ) (mσ σ) (uσ σ) :=
    fun σ hσ ↦ witRegPair_spec hσ
  obtain ⟨ht1, ht2⟩ := theorem_5_12_strong_convergence_tendsto (by decide : 1 + 10 < 4 * 3)
    hm_H hu_H hstrong hm_pos hβ hreg
  exact ⟨1, 3, by decide, witSCLogProb, m, u, hm_H, hu_H, hstrong, hm_pos, 2, β, mσ, uσ,
    hβ, hreg, ht1, ht2⟩

end Witness

end Papers.arxiv_2604_00681
