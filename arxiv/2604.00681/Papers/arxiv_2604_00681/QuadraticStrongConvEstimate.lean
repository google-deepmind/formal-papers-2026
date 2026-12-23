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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Regularized Logarithmic Comparison Estimate (`Section 5`, Theorem 5.12 Setup)

This module proves the elementary logarithmic inequalities, `H^{2k}` Hilbert norm identity,
`C^2_per` pointwise representation of regular `H^{2k}` strong solutions, and the key regularized
monotonicity estimate `\eqref{eq:key-identity}` used in Theorem 5.12 (`\label{Th:strong-conv}`)
from:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

## Main declarations

* `MemPeriodicH2k`: `H^{2k}(𝕋^d)` membership predicate matching Theorem 5.12.
* `four_mul_sq_sqrt_sub_le`, `abs_log_sub_le_div_min`: elementary logarithmic inequalities.
* `HΔNormSq`: Hilbert norm squared `‖w‖_{L^2}^2 + ‖Δ^k w‖_{L^2}^2` on `H^{2k}(𝕋^d)`.
* `pointwise_strong_log_eqs`: `C^2_per` representative `(m_c, u_c)` solving `\eqref{QMFG-log}`
  pointwise with `c₀ ≤ m_c`.
* `key_comparison_bounds`: uniform `σ`-linear monotonicity comparison bound
  `\eqref{eq:key-identity}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Sobolev Predicates `H^{2k}(𝕋^d)` and Elementary Logarithmic Inequalities -/

section ElemInequalities

/-- Periodic `H^{2k}(𝕋^d)` membership predicate for `u : Euc d → ℝ`. -/
@[expose] def MemPeriodicH2k {d : ℕ} (k : ℕ) (u : Euc d → ℝ) : Prop :=
  ∃ hu2 : MemLp u 2 (torusMeasure d),
    UnitAddTorus.MemPeriodicSobolev 1 (2 * k) (torusL2Equiv d (hu2.toLp u))

private lemma two_sub_div_add_le_log {t : ℝ} (ht : 1 ≤ t) :
    2 * (t - 1) / (t + 1) ≤ Real.log t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  let g : ℝ → ℝ := fun s ↦ Real.log s - 2 * (s - 1) / (s + 1)
  have hg_cont : ContinuousOn g (Icc 1 t) := by
    have hlog : ContinuousOn Real.log (Icc 1 t) :=
      continuousOn_id.log fun s hs ↦ (zero_lt_one.trans_le hs.1).ne'
    refine hlog.sub ?_
    exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
      (continuousOn_id.add continuousOn_const) fun s hs ↦ by linarith [hs.1]
  have hg_deriv : ∀ s ∈ Ioo 1 t,
      HasDerivAt g ((s - 1) ^ 2 / (s * (s + 1) ^ 2)) s := fun s hs ↦ by
    have hs0 : 0 < s := zero_lt_one.trans hs.1
    have hs1 : s + 1 ≠ 0 := by linarith
    have hd_log : HasDerivAt Real.log (s⁻¹) s := Real.hasDerivAt_log hs0.ne'
    have hd_num : HasDerivAt (fun x : ℝ ↦ 2 * (x - 1)) 2 s := by
      simpa using ((hasDerivAt_id s).sub_const 1).const_mul 2
    have hd_den : HasDerivAt (fun x : ℝ ↦ x + 1) 1 s := by
      simpa using (hasDerivAt_id s).add_const 1
    have hsub := hd_log.sub (hd_num.div hd_den hs1)
    convert hsub using 1
    field_simp [hs0.ne', hs1]
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt hg_cont hg_deriv
  have hc0 : 0 < c := zero_lt_one.trans hc.1
  have hc_nn : 0 ≤ (c - 1) ^ 2 / (c * (c + 1) ^ 2) := by positivity
  have hgt : 0 ≤ (g t - g 1) / (t - 1) := hslope ▸ hc_nn
  have hgt0 : 0 ≤ g t - g 1 := by
    rw [← div_mul_cancel₀ (g t - g 1) (sub_pos.mpr hlt).ne']
    exact mul_nonneg hgt (sub_pos.mpr hlt).le
  have hg1 : g 1 = 0 := by simp [g]
  have hgte : 0 ≤ g t := by linarith [hgt0, hg1]
  dsimp only [g] at hgte
  linarith

/-- Elementary logarithmic monotonicity bound:
`4 * (√a - √b)^2 ≤ (a - b) * (log a - log b)` for all `a, b > 0`. -/
theorem four_mul_sq_sqrt_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 * (Real.sqrt a - Real.sqrt b) ^ 2 ≤ (a - b) * (Real.log a - Real.log b) := by
  suffices h : ∀ {x y : ℝ}, 0 < y → y ≤ x →
      4 * (Real.sqrt x - Real.sqrt y) ^ 2 ≤ (x - y) * (Real.log x - Real.log y) by
    rcases le_total b a with hba | hab
    · exact h hb hba
    · have := h ha hab
      calc 4 * (Real.sqrt a - Real.sqrt b) ^ 2
          = 4 * (Real.sqrt b - Real.sqrt a) ^ 2 := by ring
        _ ≤ (b - a) * (Real.log b - Real.log a) := this
        _ = (a - b) * (Real.log a - Real.log b) := by ring
  intro x y hy hyx
  let t : ℝ := Real.sqrt (x / y)
  have ht1 : 1 ≤ t := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((one_le_div hy).mpr hyx)
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hlog_bd := two_sub_div_add_le_log ht1
  have htp1 : 0 < t + 1 := by positivity
  have hmul : 2 * (t - 1) ≤ (t + 1) * Real.log t := by
    have hlog' := (div_le_iff₀ htp1).mp hlog_bd
    linarith
  have htm1 : 0 ≤ t - 1 := sub_nonneg.mpr ht1
  have hsq : 4 * (t - 1) ^ 2 ≤ (t ^ 2 - 1) * (2 * Real.log t) := by
    have h1 : 2 * (t - 1) * (2 * (t - 1)) ≤ (t + 1) * Real.log t * (2 * (t - 1)) :=
      mul_le_mul_of_nonneg_right hmul (by positivity)
    linarith [h1]
  have ht2 : t ^ 2 = x / y := Real.sq_sqrt (div_nonneg (hy.le.trans hyx) hy.le)
  have h2log : 2 * Real.log t = Real.log (x / y) := by
    rw [← ht2, Real.log_pow]; norm_num
  rw [ht2, h2log, Real.log_div (hy.trans_le hyx).ne' hy.ne'] at hsq
  have hscale := mul_le_mul_of_nonneg_right hsq hy.le
  have hlhs : 4 * (t - 1) ^ 2 * y = 4 * (Real.sqrt x - Real.sqrt y) ^ 2 := by
    have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    have hrt : t * Real.sqrt y = Real.sqrt x := by
      dsimp only [t]
      rw [← Real.sqrt_mul (div_nonneg (hy.le.trans hyx) hy.le), div_mul_cancel₀ _ hy.ne']
    calc 4 * (t - 1) ^ 2 * y = 4 * (t - 1) ^ 2 * Real.sqrt y ^ 2 := by rw [hsqy]
      _ = 4 * (t * Real.sqrt y - Real.sqrt y) ^ 2 := by ring
      _ = 4 * (Real.sqrt x - Real.sqrt y) ^ 2 := by rw [hrt]
  have hrhs : (x / y - 1) * (Real.log x - Real.log y) * y =
      (x - y) * (Real.log x - Real.log y) := by
    field_simp [hy.ne']
  linarith

/-- Quantitative Lipschitz bound on `log`: `|log a - log b| ≤ |a - b| / min a b` for `a, b > 0`. -/
theorem abs_log_sub_le_div_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ |a - b| / min a b := by
  suffices h : ∀ {x y : ℝ}, 0 < y → y ≤ x →
      |Real.log x - Real.log y| ≤ |x - y| / min x y by
    rcases le_total b a with hba | hab
    · exact h hb hba
    · rw [abs_sub_comm (Real.log a), abs_sub_comm a b, min_comm a b]
      exact h ha hab
  intro x y hy hyx
  have hx : 0 < x := hy.trans_le hyx
  rw [min_eq_right hyx, abs_of_nonneg (sub_nonneg.mpr hyx),
    abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy hyx)),
    ← Real.log_div hx.ne' hy.ne']
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  calc Real.log (x / y) ≤ x / y - 1 := h1
    _ = (x - y) / y := by field_simp [hy.ne']

end ElemInequalities

/-! ### 2. Shared Periodic Calculus Helpers & `H^{2k}` Elliptic Identity -/

section HilbertNormAndElliptic

lemma isPer_normSq_zero {d : ℕ} {g : Euc d → Euc d} (hg : IsPeriodicContDiff 0 g) :
    IsPeriodicContDiff 0 (fun x ↦ ‖g x‖ ^ 2) := by
  have hf : (fun x ↦ ‖g x‖ ^ 2) = fun x ↦ ⟪g x, g x⟫_ℝ :=
    funext fun x ↦ (real_inner_self_eq_norm_sq _).symm
  rw [hf]
  exact hg.inner hg

lemma isPer_normSq_div_two_zero {d : ℕ} {g : Euc d → Euc d} (hg : IsPeriodicContDiff 0 g) :
    IsPeriodicContDiff 0 (fun x ↦ ‖g x‖ ^ 2 / 2) := by
  have hsq := isPer_normSq_zero hg
  exact ⟨hsq.1.div_const 2, fun x l ↦ congrArg (· / 2) (hsq.2 x l)⟩

lemma isPer_log_zero {d : ℕ} {f : Euc d → ℝ} (hf : IsPeriodicContDiff 0 f)
    (hf_pos : ∀ x, 0 < f x) :
    IsPeriodicContDiff 0 (fun x ↦ Real.log (f x)) :=
  ⟨contDiff_zero.mpr (hf.1.continuous.log fun x ↦ (hf_pos x).ne'),
    fun x l ↦ congrArg Real.log (hf.2 x l)⟩

lemma isPer_comp_zero {d : ℕ} {s : Set ℝ} {β : ℝ → ℝ} (hβ : ContinuousOn β s)
    {f : Euc d → ℝ} (hf : IsPeriodicContDiff 0 f) (hfs : ∀ x, f x ∈ s) :
    IsPeriodicContDiff 0 (fun x ↦ β (f x)) :=
  ⟨contDiff_zero.mpr (hβ.comp_continuous hf.1.continuous hfs),
    fun x l ↦ congrArg β (hf.2 x l)⟩

lemma isPer_grad_one_of_two {d : ℕ} {f : Euc d → ℝ} (hf : IsPeriodicContDiff 2 f) :
    IsPeriodicContDiff 1 (∇ f) :=
  (show IsPeriodicContDiff ((1 : WithTop ℕ∞) + 1) f by
    rwa [one_add_one_eq_two]).gradient_periodic

lemma grad_sub_eq_of_one {d : ℕ} {f g : Euc d → ℝ}
    (hf : IsPeriodicContDiff 1 f) (hg : IsPeriodicContDiff 1 g) (x : Euc d) :
    ∇ (fun y ↦ f y - g y) x = ∇ f x - ∇ g x := by
  have hdf := hf.1.differentiable one_ne_zero x
  have hdg := hg.1.differentiable one_ne_zero x
  have hfd : fderiv ℝ (fun y ↦ f y - g y) x = fderiv ℝ f x - fderiv ℝ g x :=
    (hdf.hasFDerivAt.sub hdg.hasFDerivAt).fderiv
  rw [gradient, gradient, gradient, hfd, map_sub]

/-- Squared equivalent `H^{2k}` Hilbert norm `‖w‖_{L^2}^2 + ‖Δ^k w‖_{L^2}^2` matching
`\eqref{eq:key-identity}`. -/
@[expose] def HΔNormSq {d : ℕ} (k : ℕ) (w : UnitAddTorus.PeriodicSobolev d 1 (2 * k)) : ℝ :=
  ‖w.toL2‖ ^ 2 +
    ‖(iterPeriodicLaplacianL d 1 0 k (w.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^ 2

private def HΔInner {d : ℕ} (k : ℕ)
    (w₁ w₂ : UnitAddTorus.PeriodicSobolev d 1 (2 * k)) : ℝ :=
  ⟪w₁.toL2, w₂.toL2⟫_ℝ +
    ⟪(iterPeriodicLaplacianL d 1 0 k (w₁.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2,
      (iterPeriodicLaplacianL d 1 0 k (w₂.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2⟫_ℝ

private lemma HΔInner_self_eq {d : ℕ} (k : ℕ)
    (w : UnitAddTorus.PeriodicSobolev d 1 (2 * k)) :
    HΔInner k w w = HΔNormSq k w := by
  simp only [HΔInner, HΔNormSq, real_inner_self_eq_norm_sq]

private lemma HΔNormSq_nonneg {d : ℕ} (k : ℕ)
    (w : UnitAddTorus.PeriodicSobolev d 1 (2 * k)) :
    0 ≤ HΔNormSq k w := by
  dsimp only [HΔNormSq]; positivity

private lemma HΔInner_sub_right {d : ℕ} (k : ℕ)
    (u v w : UnitAddTorus.PeriodicSobolev d 1 (2 * k)) :
    HΔInner k u (v - w) = HΔInner k u v - HΔInner k u w := by
  have h1 : (v - w).toL2 = v.toL2 - w.toL2 := map_sub _ _ _
  have h2 : (iterPeriodicLaplacianL d 1 0 k ((v - w).toLower (by omega))).toL2 =
      (iterPeriodicLaplacianL d 1 0 k (v.toLower (by omega))).toL2 -
        (iterPeriodicLaplacianL d 1 0 k (w.toLower (by omega))).toL2 := by
    rw [map_sub, map_sub, map_sub]
  dsimp only [HΔInner]
  rw [h1, h2, inner_sub_right, inner_sub_right]
  ring

private lemma HΔInner_le_half_sum {d : ℕ} (k : ℕ)
    (u v : UnitAddTorus.PeriodicSobolev d 1 (2 * k)) :
    HΔInner k u v ≤ (HΔNormSq k u + HΔNormSq k v) / 2 := by
  have h1 : ⟪u.toL2, v.toL2⟫_ℝ ≤ (‖u.toL2‖ ^ 2 + ‖v.toL2‖ ^ 2) / 2 := by
    have hcs := real_inner_le_norm u.toL2 v.toL2
    nlinarith [sq_nonneg (‖u.toL2‖ - ‖v.toL2‖)]
  have h2 : ⟪(iterPeriodicLaplacianL d 1 0 k (u.toLower (by omega))).toL2,
      (iterPeriodicLaplacianL d 1 0 k (v.toLower (by omega))).toL2⟫_ℝ ≤
      (‖(iterPeriodicLaplacianL d 1 0 k (u.toLower (by omega))).toL2‖ ^ 2 +
        ‖(iterPeriodicLaplacianL d 1 0 k (v.toLower (by omega))).toL2‖ ^ 2) / 2 := by
    have hcs := real_inner_le_norm
      (iterPeriodicLaplacianL d 1 0 k (u.toLower (by omega))).toL2
      (iterPeriodicLaplacianL d 1 0 k (v.toLower (by omega))).toL2
    nlinarith [sq_nonneg (‖(iterPeriodicLaplacianL d 1 0 k (u.toLower (by omega))).toL2‖ -
      ‖(iterPeriodicLaplacianL d 1 0 k (v.toLower (by omega))).toL2‖)]
  dsimp only [HΔInner, HΔNormSq]
  linarith

private lemma inner_torusL2Equiv_fun' {d : ℕ} {f g : Euc d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) (hg : MemLp g 2 (torusMeasure d)) :
    ⟪torusL2Equiv d (hf.toLp f), torusL2Equiv d (hg.toLp g)⟫_ℝ =
      ∫ x in unitCube d, f x * g x := by
  rw [inner_torusL2Equiv, L2.inner_def]
  calc (∫ a : Euc d, ⟪(hf.toLp f : Euc d → ℝ) a, (hg.toLp g : Euc d → ℝ) a⟫_ℝ
        ∂torusMeasure d)
      = ∫ x : Euc d, f x * g x ∂torusMeasure d := by
          refine integral_congr_ae ?_
          filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2
          rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    _ = ∫ x in unitCube d, f x * g x := by rw [torusMeasure_eq]

private lemma integral_mul_regElliptic_eq {d k : ℕ} (hk1 : 1 ≤ k) (hr : d < 2 * (2 * k))
    {σ : ℝ} (_hσ : 0 < σ) {f : Euc d → ℝ} (hf : IsPeriodicContDiff ∞ f)
    (vSob : UnitAddTorus.PeriodicSobolev d 1 (2 * k)) :
    let f_2k : UnitAddTorus.PeriodicSobolev d 1 (2 * k) :=
      ⟨torusL2Equiv d (((hf.of_le bot_le).memLp 2).toLp f),
        memPeriodicSobolev_of_isPeriodicContDiff (2 * k) (isPer_coe (2 * k) hf)⟩
    ∫ x in unitCube d, fourierEval vSob x * (σ * (f x + iterLaplacian (2 * k) f x)) =
      σ * HΔInner k vSob f_2k := by
  intro f_2k
  have h1 := ((hf.of_le bot_le).memLp 2)
  have h2 := (((isPer_top_iterLaplacian (2 * k) hf).of_le bot_le).memLp 2)
  have hv_cd : IsPeriodicContDiff 0 (fourierEval vSob) :=
    fourierEval_isPeriodicContDiff (r := 0) (by omega) (by simpa using hr) vSob
  have hv_mem : MemLp (fourierEval vSob) 2 (torusMeasure d) := hv_cd.memLp 2
  have hvf : ∫ x in unitCube d, fourierEval vSob x * f x = ⟪vSob.toL2, f_2k.toL2⟫_ℝ := by
    have hc : ∫ x in unitCube d, fourierEval vSob x * f x =
        ∫ x in unitCube d, f x * fourierEval vSob x :=
      setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _
    rw [hc, ← inner_torusL2Equiv_fun' h1 hv_mem,
      torusL2Equiv_fourierEval (by omega) hr vSob hv_mem, real_inner_comm]
    simp only [UnitAddTorus.PeriodicSobolev.toL2_apply, f_2k]
  let f_4k : UnitAddTorus.PeriodicSobolev d 1 (0 + 2 * (2 * k)) :=
    ⟨torusL2Equiv d (h1.toLp f), memPeriodicSobolev_of_isPeriodicContDiff _ (isPer_coe _ hf)⟩
  let f_0 : UnitAddTorus.PeriodicSobolev d 1 0 :=
    ⟨torusL2Equiv d (h2.toLp (iterLaplacian (2 * k) f)),
      memPeriodicSobolev_of_isPeriodicContDiff 0
        ((isPer_top_iterLaplacian (2 * k) hf).of_le bot_le)⟩
  have hf0_val : f_0.val = (iterPeriodicLaplacianL d 1 0 (2 * k) f_4k).val :=
    (torusL2Equiv_iterLaplacian (d := d) (m := 0) (2 * k)
      (isPer_coe (0 + 2 * (2 * k)) hf)).symm
  have hvDf : ∫ x in unitCube d, fourierEval vSob x * iterLaplacian (2 * k) f x =
      ⟪(iterPeriodicLaplacianL d 1 0 k (vSob.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2,
        (iterPeriodicLaplacianL d 1 0 k
          (f_2k.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2⟫_ℝ := by
    have hlhs : ∫ x in unitCube d, fourierEval vSob x * iterLaplacian (2 * k) f x =
        ⟪vSob.toL2, f_0.toL2⟫_ℝ := by
      have hc : ∫ x in unitCube d, fourierEval vSob x * iterLaplacian (2 * k) f x =
          ∫ x in unitCube d, iterLaplacian (2 * k) f x * fourierEval vSob x :=
        setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _
      rw [hc, ← inner_torusL2Equiv_fun' h2 hv_mem,
        torusL2Equiv_fourierEval (by omega) hr vSob hv_mem, real_inner_comm]
      simp only [UnitAddTorus.PeriodicSobolev.toL2_apply, f_0]
    rw [hlhs]
    have hs1 := UnitAddTorus.hasSum_inner_periodicBoxMeasure zero_lt_one vSob.toL2 f_0.toL2
    have hs2 := UnitAddTorus.hasSum_inner_periodicBoxMeasure zero_lt_one
      (iterPeriodicLaplacianL d 1 0 k (vSob.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2
      (iterPeriodicLaplacianL d 1 0 k (f_2k.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2
    refine hs1.unique (hs2.congr_fun fun ξ ↦ ?_)
    simp only [UnitAddTorus.PeriodicSobolev.toL2_apply, hf0_val,
      torusCosCoeff_iterPeriodicLaplacianL, torusSinCoeff_iterPeriodicLaplacianL,
      UnitAddTorus.PeriodicSobolev.val_toLower]
    have hfc_eq : UnitAddTorus.torusCosCoeff f_4k.val ξ =
        UnitAddTorus.torusCosCoeff f_2k.val ξ := rfl
    have hfs_eq : UnitAddTorus.torusSinCoeff f_4k.val ξ =
        UnitAddTorus.torusSinCoeff f_2k.val ξ := rfl
    have hpow : (-UnitAddTorus.periodicFreqSq (d := d) 1 ξ) ^ (2 * k) =
        (-UnitAddTorus.periodicFreqSq (d := d) 1 ξ) ^ k *
          (-UnitAddTorus.periodicFreqSq (d := d) 1 ξ) ^ k := by
      rw [two_mul, pow_add]
    rw [hfc_eq, hfs_eq, hpow]
    ring
  have hi1 : Integrable (fun x ↦ fourierEval vSob x * f x) (torusMeasure d) :=
    (hv_cd.mul (hf.of_le bot_le)).integrable
  have hi2 : Integrable (fun x ↦ fourierEval vSob x * iterLaplacian (2 * k) f x)
      (torusMeasure d) :=
    (hv_cd.mul ((isPer_top_iterLaplacian (2 * k) hf).of_le bot_le)).integrable
  have hsp : (fun x ↦ fourierEval vSob x * (σ * (f x + iterLaplacian (2 * k) f x))) =
      fun x ↦ σ * (fourierEval vSob x * f x +
        fourierEval vSob x * iterLaplacian (2 * k) f x) :=
    funext fun x ↦ by ring
  rw [hsp, integral_const_mul_unitCube, integral_add_unitCube hi1 hi2, hvf, hvDf]
  rfl

end HilbertNormAndElliptic

/-! ### 3. Smooth `C^2_per` Strong Representative `(m_c, u_c)` -/

section SmoothRepresentative

private lemma ae_le_implies_forall_of_isPeriodicContDiff {d : ℕ} {g : Euc d → ℝ} {c : ℝ}
    (hg : IsPeriodicContDiff 0 g) (hae : ∀ᵐ x ∂torusMeasure d, c ≤ g x) :
    ∀ x : Euc d, c ≤ g x := by
  intro x
  by_contra hlt
  push Not at hlt
  let k : Fin d → ℤ := fun i ↦ ⌊x i + 1 / 2⌋
  let x₀ : Euc d := x + intVec (-k)
  have hx₀_eq : g x₀ = g x := hg.2 x (-k)
  have hU_open : IsOpen {y : Euc d | g y < c} := isOpen_lt hg.1.continuous continuous_const
  have hx₀_mem : x₀ ∈ {y : Euc d | g y < c} := by
    change g x₀ < c; rw [hx₀_eq]; exact hlt
  have hx₀_cl : x₀ ∈ closure (unitCube d) := by
    rw [closure_unitCube]
    intro i
    change x i + (-k i : ℤ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    have hfl := Int.floor_le (x i + 1 / 2)
    have hltf := Int.lt_floor_add_one (x i + 1 / 2)
    push_cast [k]
    constructor <;> linarith
  obtain ⟨y, hyU, hyQ⟩ := mem_closure_iff.mp hx₀_cl _ hU_open hx₀_mem
  have hpos : 0 < volume ({y : Euc d | g y < c} ∩ unitCube d) :=
    (hU_open.inter (isOpen_unitCube d)).measure_pos volume ⟨y, hyU, hyQ⟩
  have hzero : volume ({y : Euc d | g y < c} ∩ unitCube d) = 0 := by
    have hae' : ∀ᵐ z ∂(volume.restrict (unitCube d)), ¬ (g z < c) := by
      rw [← torusMeasure_eq]
      filter_upwards [hae] with z hz
      exact not_lt.mpr hz
    rw [ae_restrict_iff' (measurableSet_unitCube d)] at hae'
    exact measure_mono_null (t := {a : Euc d | ¬ (a ∈ unitCube d → ¬ g a < c)})
      (fun z hz himp ↦ himp hz.2 hz.1) (ae_iff.mp hae')
  exact hpos.ne' hzero

/-- Extract a `C^2_per` representative `(m_c, u_c)` of an `H^{2k}` strong solution `(m, u)`
(`d + 10 < 4 * k`) satisfying `\eqref{QMFG-log}` pointwise everywhere with `c₀ ≤ m_c`. -/
theorem pointwise_strong_log_eqs {d k : ℕ} (hk : d + 10 < 4 * k)
    (P : LogQuadraticProblem d) {m u : Euc d → ℝ}
    (hm_H : MemPeriodicH2k k m) (hu_H : MemPeriodicH2k k u)
    (hstrong : IsQuadraticStrongSol P.toQuadratic 2 2 m u) (hm_pos : Assump2_2 m) :
    let mSob : UnitAddTorus.PeriodicSobolev d 1 (2 * k) :=
      ⟨torusL2Equiv d (hm_H.choose.toLp m), hm_H.choose_spec⟩
    let uSob : UnitAddTorus.PeriodicSobolev d 1 (2 * k) :=
      ⟨torusL2Equiv d (hu_H.choose.toLp u), hu_H.choose_spec⟩
    let m_c : Euc d → ℝ := fourierEval mSob
    let u_c : Euc d → ℝ := fourierEval uSob
    IsPeriodicContDiff 2 m_c ∧ IsPeriodicContDiff 2 u_c ∧
    m_c =ᵐ[torusMeasure d] m ∧ u_c =ᵐ[torusMeasure d] u ∧
    ∇ m_c =ᵐ[torusMeasure d] periodicWeakGrad m ∧
    ∇ u_c =ᵐ[torusMeasure d] periodicWeakGrad u ∧
    (∃ c₀ > 0, ∀ x : Euc d, c₀ ≤ m_c x) ∧
    (∀ x : Euc d, -u_c x + spatialDiv (fun y ↦ P.a y • ∇ u_c y) x -
      ⟪P.b x, ∇ u_c x⟫_ℝ - ‖∇ u_c x‖ ^ 2 / 2 - P.V x + Real.log (m_c x) = 0) ∧
    (∀ x : Euc d, m_c x - spatialDiv (fun y ↦ P.a y • ∇ m_c y) x -
      spatialDiv (fun y ↦ m_c y • P.b y) x -
      spatialDiv (fun y ↦ m_c y • ∇ u_c y) x - 1 = 0) := by
  intro mSob uSob m_c u_c
  have hm_c_cd : IsPeriodicContDiff 2 m_c :=
    fourierEval_isPeriodicContDiff (by omega : 2 ≤ 2 * k) (by omega : d < 2 * (2 * k - 2)) mSob
  have hu_c_cd : IsPeriodicContDiff 2 u_c :=
    fourierEval_isPeriodicContDiff (by omega : 2 ≤ 2 * k) (by omega : d < 2 * (2 * k - 2)) uSob
  have hm_ae : m_c =ᵐ[torusMeasure d] m :=
    (fourierEval_ae_eq (by omega : 0 < 2 * k) (by omega : d < 2 * (2 * k)) mSob).trans
      (toEucFun_torusL2Equiv_ae hm_H.choose)
  have hu_ae : u_c =ᵐ[torusMeasure d] u :=
    (fourierEval_ae_eq (by omega : 0 < 2 * k) (by omega : d < 2 * (2 * k)) uSob).trans
      (toEucFun_torusL2Equiv_ae hu_H.choose)
  have hDm_ae : ∇ m_c =ᵐ[torusMeasure d] periodicWeakGrad m := by
    have hw1 := (hm_c_cd.of_le (by simp)).hasPeriodicWeakGrad
    have hw2 := hstrong.1.hasPeriodicWeakGrad.congr_ae hm_ae.symm EventuallyEq.rfl
    exact hw1.ae_eq hw2
  have hDu_ae : ∇ u_c =ᵐ[torusMeasure d] periodicWeakGrad u := by
    have hw1 := (hu_c_cd.of_le (by simp)).hasPeriodicWeakGrad
    have hw2 := hstrong.2.1.hasPeriodicWeakGrad.congr_ae hu_ae.symm EventuallyEq.rfl
    exact hw1.ae_eq hw2
  obtain ⟨c₀, hc₀, hc₀_ae⟩ := hm_pos
  have hc₀_c_ae : ∀ᵐ x ∂torusMeasure d, c₀ ≤ m_c x := by
    filter_upwards [hc₀_ae, hm_ae] with x h1 h2; linarith
  have hc₀_pt : ∀ x : Euc d, c₀ ≤ m_c x :=
    ae_le_implies_forall_of_isPeriodicContDiff (hm_c_cd.of_le bot_le) hc₀_c_ae
  have hm_c_pos : ∀ x : Euc d, 0 < m_c x := fun x ↦ hc₀.trans_le (hc₀_pt x)
  have ha1 : IsPeriodicContDiff 1 P.a := isPer_coe 1 P.ha
  have hb1 : IsPeriodicContDiff 1 P.b := isPer_coe 1 P.hb
  have hm1 : IsPeriodicContDiff 1 m_c := hm_c_cd.of_le (by simp)
  have hu1 : IsPeriodicContDiff 1 u_c := hu_c_cd.of_le (by simp)
  have hDu_c1 := isPer_grad_one_of_two hu_c_cd
  have hDm_c1 := isPer_grad_one_of_two hm_c_cd
  have haDu_cd : IsPeriodicContDiff 1 (fun y ↦ P.a y • ∇ u_c y) :=
    ⟨ha1.1.smul hDu_c1.1, fun x l ↦ by dsimp only; rw [ha1.2 x l, hDu_c1.2 x l]⟩
  have haDm_cd : IsPeriodicContDiff 1 (fun y ↦ P.a y • ∇ m_c y) :=
    ⟨ha1.1.smul hDm_c1.1, fun x l ↦ by dsimp only; rw [ha1.2 x l, hDm_c1.2 x l]⟩
  have hmb_cd : IsPeriodicContDiff 1 (fun y ↦ m_c y • P.b y) :=
    ⟨hm1.1.smul hb1.1, fun x l ↦ by dsimp only; rw [hm1.2 x l, hb1.2 x l]⟩
  have hmDu_cd : IsPeriodicContDiff 1 (fun y ↦ m_c y • ∇ u_c y) :=
    ⟨hm1.1.smul hDu_c1.1, fun x l ↦ by dsimp only; rw [hm1.2 x l, hDu_c1.2 x l]⟩
  let eq1 : Euc d → ℝ := fun x ↦
    -u_c x + spatialDiv (fun y ↦ P.a y • ∇ u_c y) x - ⟪P.b x, ∇ u_c x⟫_ℝ -
      ‖∇ u_c x‖ ^ 2 / 2 - P.V x + Real.log (m_c x)
  let eq2 : Euc d → ℝ := fun x ↦
    m_c x - spatialDiv (fun y ↦ P.a y • ∇ m_c y) x - spatialDiv (fun y ↦ m_c y • P.b y) x -
      spatialDiv (fun y ↦ m_c y • ∇ u_c y) x - 1
  have hDu0 := hDu_c1.of_le bot_le
  have hns_uc := isPer_normSq_div_two_zero hDu0
  have hlog_mc := isPer_log_zero (hm_c_cd.of_le bot_le) hm_c_pos
  have heq1_cd : IsPeriodicContDiff 0 eq1 :=
    ((((((hu_c_cd.of_le bot_le).neg.add haDu_cd.spatialDiv_of_one).sub
      ((isPer_coe 0 P.hb).inner hDu0)).sub hns_uc).sub (isPer_coe 0 P.hV)).add hlog_mc)
  have heq2_cd : IsPeriodicContDiff 0 eq2 :=
    ((((hm_c_cd.of_le bot_le).sub haDm_cd.spatialDiv_of_one).sub
      hmb_cd.spatialDiv_of_one).sub hmDu_cd.spatialDiv_of_one).sub
      ⟨contDiff_const, IsUnitPeriodic.const 1⟩
  have heq1_pt : ∀ x, eq1 x = 0 := fun x ↦ by
    refine eq_of_isPeriodicContDiff_ae_eq heq1_cd ⟨contDiff_const, IsUnitPeriodic.const 0⟩ ?_ x
    refine ae_eq_zero_of_integral_periodic_contDiff_mul_eq_zero heq1_cd.integrable fun φ hφ ↦ ?_
    have h1 := hstrong.2.2.2.2.2.2.1 φ hφ
    change ∫ x in unitCube d, (-u x * φ x - ⟪P.a x • periodicWeakGrad u x, ∇ φ x⟫_ℝ -
        (⟪P.b x, periodicWeakGrad u x⟫_ℝ + ‖periodicWeakGrad u x‖ ^ 2 / 2 -
          P.toQuadratic.F x (m x)) * φ x) = 0 at h1
    have hφ1 : IsPeriodicContDiff 1 φ := isPer_coe 1 hφ
    have hcongr : ∫ x in unitCube d, (-u x * φ x - ⟪P.a x • periodicWeakGrad u x, ∇ φ x⟫_ℝ -
        (⟪P.b x, periodicWeakGrad u x⟫_ℝ + ‖periodicWeakGrad u x‖ ^ 2 / 2 -
          P.toQuadratic.F x (m x)) * φ x) =
        ∫ x in unitCube d, (-u_c x * φ x - ⟪P.a x • ∇ u_c x, ∇ φ x⟫_ℝ -
          (⟪P.b x, ∇ u_c x⟫_ℝ + ‖∇ u_c x‖ ^ 2 / 2 - (-P.V x + Real.log (m_c x))) * φ x) := by
      refine integral_congr_ae ?_
      filter_upwards [hm_ae, hu_ae, hDu_ae] with y hmy huy hDuy
      dsimp [LogQuadraticProblem.toQuadratic]
      rw [← hmy, ← huy, ← hDuy]
    have hibp := integral_mul_spatialDiv_eq_neg hφ1 haDu_cd
    have hint1 : Integrable (fun y ↦ φ y * (-u_c y - ⟪P.b y, ∇ u_c y⟫_ℝ -
        ‖∇ u_c y‖ ^ 2 / 2 - P.V y + Real.log (m_c y))) (torusMeasure d) :=
      ((hφ.of_le bot_le).mul (((((hu_c_cd.of_le bot_le).neg.sub
        ((isPer_coe 0 P.hb).inner hDu0)).sub hns_uc).sub (isPer_coe 0 P.hV)).add
          hlog_mc)).integrable
    have hint2 : Integrable (fun y ↦ φ y * spatialDiv (fun z ↦ P.a z • ∇ u_c z) y)
        (torusMeasure d) := ((hφ.of_le bot_le).mul haDu_cd.spatialDiv_of_one).integrable
    have heq_in : ∫ y in unitCube d, (-u_c y * φ y - ⟪P.a y • ∇ u_c y, ∇ φ y⟫_ℝ -
        (⟪P.b y, ∇ u_c y⟫_ℝ + ‖∇ u_c y‖ ^ 2 / 2 - (-P.V y + Real.log (m_c y))) * φ y) =
        (∫ y in unitCube d, φ y * (-u_c y - ⟪P.b y, ∇ u_c y⟫_ℝ -
          ‖∇ u_c y‖ ^ 2 / 2 - P.V y + Real.log (m_c y))) +
        ∫ y in unitCube d, φ y * spatialDiv (fun z ↦ P.a z • ∇ u_c z) y := by
      have hibp' : -∫ y in unitCube d, ⟪P.a y • ∇ u_c y, ∇ φ y⟫_ℝ =
          ∫ y in unitCube d, φ y * spatialDiv (fun z ↦ P.a z • ∇ u_c z) y := by
        rw [hibp]; simp_rw [real_inner_comm (∇ φ _)]
      have hsub1 : (fun y ↦ -u_c y * φ y - ⟪P.a y • ∇ u_c y, ∇ φ y⟫_ℝ -
          (⟪P.b y, ∇ u_c y⟫_ℝ + ‖∇ u_c y‖ ^ 2 / 2 - (-P.V y + Real.log (m_c y))) * φ y) =
          fun y ↦ φ y * (-u_c y - ⟪P.b y, ∇ u_c y⟫_ℝ -
            ‖∇ u_c y‖ ^ 2 / 2 - P.V y + Real.log (m_c y)) - ⟪P.a y • ∇ u_c y, ∇ φ y⟫_ℝ :=
        funext fun y ↦ by ring
      have hint3 : Integrable (fun y ↦ ⟪P.a y • ∇ u_c y, ∇ φ y⟫_ℝ) (torusMeasure d) :=
        ((haDu_cd.of_le bot_le).inner hφ1.gradient_of_one).integrable
      rw [hsub1, integral_sub_unitCube hint1 hint3, sub_eq_add_neg, hibp']
    have heq_sum : ∫ y in unitCube d, φ y * eq1 y =
        (∫ y in unitCube d, φ y * (-u_c y - ⟪P.b y, ∇ u_c y⟫_ℝ -
          ‖∇ u_c y‖ ^ 2 / 2 - P.V y + Real.log (m_c y))) +
        ∫ y in unitCube d, φ y * spatialDiv (fun z ↦ P.a z • ∇ u_c z) y := by
      rw [← integral_add_unitCube hint1 hint2]
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun y _ ↦ ?_
      dsimp only [eq1]; ring
    linarith [h1, hcongr, heq_in, heq_sum]
  have heq2_pt : ∀ x, eq2 x = 0 := fun x ↦ by
    refine eq_of_isPeriodicContDiff_ae_eq heq2_cd ⟨contDiff_const, IsUnitPeriodic.const 0⟩ ?_ x
    refine ae_eq_zero_of_integral_periodic_contDiff_mul_eq_zero heq2_cd.integrable fun ψ hψ ↦ ?_
    have h2 := hstrong.2.2.2.2.2.2.2 ψ hψ
    change ∫ y in unitCube d, ((m y - 1) * ψ y +
        ⟪P.a y • periodicWeakGrad m y + m y • P.b y +
          m y • periodicWeakGrad u y, ∇ ψ y⟫_ℝ) = 0 at h2
    have hψ1 : IsPeriodicContDiff 1 ψ := isPer_coe 1 hψ
    have hcongr : ∫ y in unitCube d, ((m y - 1) * ψ y +
        ⟪P.a y • periodicWeakGrad m y + m y • P.b y + m y • periodicWeakGrad u y, ∇ ψ y⟫_ℝ) =
        ∫ y in unitCube d, ((m_c y - 1) * ψ y +
          ⟪P.a y • ∇ m_c y + m_c y • P.b y + m_c y • ∇ u_c y, ∇ ψ y⟫_ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [hm_ae, hDm_ae, hDu_ae] with y hmy hDmy hDuy
      rw [← hmy, ← hDmy, ← hDuy]
    have hG_cd : IsPeriodicContDiff 1 (fun y ↦ P.a y • ∇ m_c y + m_c y • P.b y +
        m_c y • ∇ u_c y) := (haDm_cd.add hmb_cd).add hmDu_cd
    have hG_div : ∀ y, spatialDiv (fun z ↦ P.a z • ∇ m_c z + m_c z • P.b z +
        m_c z • ∇ u_c z) y =
        spatialDiv (fun z ↦ P.a z • ∇ m_c z) y + spatialDiv (fun z ↦ m_c z • P.b z) y +
          spatialDiv (fun z ↦ m_c z • ∇ u_c z) y := fun y ↦ by
      simp only [spatialDiv_apply]
      have hd1 := haDm_cd.1.differentiable one_ne_zero y
      have hd2 := hmb_cd.1.differentiable one_ne_zero y
      have hd3 := hmDu_cd.1.differentiable one_ne_zero y
      have hsum : ∀ i : Fin d, partialDeriv i (fun z ↦
          (P.a z • ∇ m_c z + m_c z • P.b z + m_c z • ∇ u_c z) i) y =
          partialDeriv i (fun z ↦ (P.a z • ∇ m_c z) i) y +
            partialDeriv i (fun z ↦ (m_c z • P.b z) i) y +
            partialDeriv i (fun z ↦ (m_c z • ∇ u_c z) i) y := fun i ↦ by
        let p := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i
        have hp1 := (p.differentiableAt).comp y hd1
        have hp2 := (p.differentiableAt).comp y hd2
        have hp3 := (p.differentiableAt).comp y hd3
        have h12 := partialDeriv_add i (hp1.add hp2) hp3
        have h12' := partialDeriv_add i hp1 hp2
        exact h12.trans (congrArg (· + _) h12')
      simp_rw [hsum, Finset.sum_add_distrib]
    have hibp := integral_mul_spatialDiv_eq_neg hψ1 hG_cd
    have hint1 : Integrable (fun y ↦ (m_c y - 1) * ψ y) (torusMeasure d) :=
      (((hm_c_cd.of_le bot_le).sub ⟨contDiff_const, IsUnitPeriodic.const 1⟩).mul
        (hψ.of_le bot_le)).integrable
    have hint2 : Integrable (fun y ↦ ⟪P.a y • ∇ m_c y + m_c y • P.b y +
        m_c y • ∇ u_c y, ∇ ψ y⟫_ℝ) (torusMeasure d) :=
      ((hG_cd.of_le bot_le).inner hψ1.gradient_of_one).integrable
    have hint3 : Integrable (fun y ↦ -(ψ y * spatialDiv (fun z ↦ P.a z • ∇ m_c z +
        m_c z • P.b z + m_c z • ∇ u_c z) y)) (torusMeasure d) :=
      ((hψ.of_le bot_le).mul hG_cd.spatialDiv_of_one).integrable.neg
    have hswap : ∫ y in unitCube d, ⟪P.a y • ∇ m_c y + m_c y • P.b y +
        m_c y • ∇ u_c y, ∇ ψ y⟫_ℝ =
        ∫ y in unitCube d, -(ψ y * spatialDiv (fun z ↦ P.a z • ∇ m_c z +
          m_c z • P.b z + m_c z • ∇ u_c z) y) := by
      have hng : ∫ y in unitCube d, -(ψ y * spatialDiv (fun z ↦ P.a z • ∇ m_c z +
          m_c z • P.b z + m_c z • ∇ u_c z) y) =
          -∫ y in unitCube d, ψ y * spatialDiv (fun z ↦ P.a z • ∇ m_c z +
            m_c z • P.b z + m_c z • ∇ u_c z) y := by
        change ∫ y, _ ∂torusMeasure d = _; exact integral_neg _
      rw [hng, hibp, neg_neg]
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun y _ ↦ ?_
      rw [real_inner_comm]
    rw [integral_add_unitCube hint1 hint2, hswap, ← integral_add_unitCube hint1 hint3] at hcongr
    have hpt_eq : (fun y ↦ ψ y * eq2 y) = fun y ↦
        (m_c y - 1) * ψ y + -(ψ y * spatialDiv (fun z ↦ P.a z • ∇ m_c z +
          m_c z • P.b z + m_c z • ∇ u_c z) y) := funext fun y ↦ by
      dsimp only [eq2]; rw [hG_div]; ring
    rw [hpt_eq]
    linarith [h2, hcongr]
  exact ⟨hm_c_cd, hu_c_cd, hm_ae, hu_ae, hDm_ae, hDu_ae, ⟨c₀, hc₀, hc₀_pt⟩, heq1_pt, heq2_pt⟩

end SmoothRepresentative

/-! ### 4. Key Regularized Monotonicity Estimate (`\eqref{eq:key-identity}`) -/

section KeyComparisonEstimate

/-- Uniform `σ`-linear monotonicity comparison bound `\eqref{eq:key-identity}` between the `C^2_per`
strong representative `(m_c, u_c)` and any classical solution `(m_σ, u_σ)` of `\eqref{Rmfg}`. -/
theorem key_comparison_bounds {d k : ℕ} (hk : d + 10 < 4 * k)
    {P : LogQuadraticProblem d} {m u : Euc d → ℝ}
    (hm_H : MemPeriodicH2k k m) (hu_H : MemPeriodicH2k k u)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc₀_pt : ∀ x, c₀ ≤ fourierEval ⟨torusL2Equiv d (hm_H.choose.toLp m), hm_H.choose_spec⟩ x)
    (heq1_pt : ∀ x, -fourierEval ⟨torusL2Equiv d (hu_H.choose.toLp u), hu_H.choose_spec⟩ x +
      spatialDiv (fun y ↦ P.a y •
        ∇ (fourierEval ⟨torusL2Equiv d (hu_H.choose.toLp u), hu_H.choose_spec⟩) y) x -
      ⟪P.b x, ∇ (fourierEval ⟨torusL2Equiv d (hu_H.choose.toLp u), hu_H.choose_spec⟩) x⟫_ℝ -
      ‖∇ (fourierEval ⟨torusL2Equiv d (hu_H.choose.toLp u), hu_H.choose_spec⟩) x‖ ^ 2 / 2 -
      P.V x + Real.log (fourierEval ⟨torusL2Equiv d (hm_H.choose.toLp m), hm_H.choose_spec⟩ x) = 0)
    (heq2_pt : ∀ x, fourierEval ⟨torusL2Equiv d (hm_H.choose.toLp m), hm_H.choose_spec⟩ x -
      spatialDiv (fun y ↦ P.a y •
        ∇ (fourierEval ⟨torusL2Equiv d (hm_H.choose.toLp m), hm_H.choose_spec⟩) y) x -
      spatialDiv (fun y ↦
        fourierEval ⟨torusL2Equiv d (hm_H.choose.toLp m), hm_H.choose_spec⟩ y • P.b y) x -
      spatialDiv (fun y ↦
        fourierEval ⟨torusL2Equiv d (hm_H.choose.toLp m), hm_H.choose_spec⟩ y •
        ∇ (fourierEval ⟨torusL2Equiv d (hu_H.choose.toLp u), hu_H.choose_spec⟩) y) x - 1 = 0) :
    let mSob : UnitAddTorus.PeriodicSobolev d 1 (2 * k) :=
      ⟨torusL2Equiv d (hm_H.choose.toLp m), hm_H.choose_spec⟩
    let uSob : UnitAddTorus.PeriodicSobolev d 1 (2 * k) :=
      ⟨torusL2Equiv d (hu_H.choose.toLp u), hu_H.choose_spec⟩
    let m_c := fourierEval mSob
    let u_c := fourierEval uSob
    let C_base : ℝ := (HΔNormSq k mSob + HΔNormSq k uSob) / 2
    0 ≤ C_base ∧
    ∀ {σ q : ℝ} {β : ℝ → ℝ} {mσ uσ : Euc d → ℝ},
      0 < σ → σ ≤ c₀ / 2 →
      IsAdmissiblePenalty σ q β →
      IsRegularizedClassicalSol P k σ β mσ uσ →
      (1 / 2) * (∫ x in unitCube d, (m_c x + mσ x) * ‖∇ u_c x - ∇ uσ x‖ ^ 2) +
        (∫ x in unitCube d, (m_c x - mσ x) * (β (m_c x) - β (mσ x))) +
        (∫ x in unitCube d, (m_c x - mσ x) * (Real.log (m_c x) - Real.log (mσ x))) ≤
        C_base * σ := by
  intro mSob uSob m_c u_c C_base
  refine ⟨div_nonneg (add_nonneg (HΔNormSq_nonneg k mSob) (HΔNormSq_nonneg k uSob)) (by norm_num),
    ?_⟩
  intro σ q β mσ uσ hσ hσ_le hβ hreg
  have hk1 : 1 ≤ k := by omega
  have hr : d < 2 * (2 * k) := by omega
  have hm_c_cd : IsPeriodicContDiff 2 m_c :=
    fourierEval_isPeriodicContDiff (by omega : 2 ≤ 2 * k) (by omega : d < 2 * (2 * k - 2)) mSob
  have hu_c_cd : IsPeriodicContDiff 2 u_c :=
    fourierEval_isPeriodicContDiff (by omega : 2 ≤ 2 * k) (by omega : d < 2 * (2 * k - 2)) uSob
  obtain ⟨hmσ_top, huσ_top, hmσ_pos, hr1, hr2⟩ := hreg
  have hm_c_pos : ∀ x, 0 < m_c x := fun x ↦ hc₀.trans_le (hc₀_pt x)
  have hβ_mc : ∀ x, β (m_c x) = 0 := fun x ↦ hβ.2.2.2.2 (m_c x) (by linarith [hc₀_pt x, hσ_le])
  have hm1 : IsPeriodicContDiff 1 (fun x ↦ m_c x - mσ x) :=
    (hm_c_cd.of_le (by simp)).sub (isPer_coe 1 hmσ_top)
  have hu1 : IsPeriodicContDiff 1 (fun x ↦ u_c x - uσ x) :=
    (hu_c_cd.of_le (by simp)).sub (isPer_coe 1 huσ_top)
  have ha1 : IsPeriodicContDiff 1 P.a := isPer_coe 1 P.ha
  have hb1 : IsPeriodicContDiff 1 P.b := isPer_coe 1 P.hb
  have hm_c1 : IsPeriodicContDiff 1 m_c := hm_c_cd.of_le (by simp)
  have hu_c1 : IsPeriodicContDiff 1 u_c := hu_c_cd.of_le (by simp)
  have hmσ1 : IsPeriodicContDiff 1 mσ := isPer_coe 1 hmσ_top
  have huσ1 : IsPeriodicContDiff 1 uσ := isPer_coe 1 huσ_top
  have hDu_c1 := isPer_grad_one_of_two hu_c_cd
  have hDm_c1 := isPer_grad_one_of_two hm_c_cd
  have hDu_σ1 := isPer_grad_one_of_two (isPer_coe 2 huσ_top)
  have hDm_σ1 := isPer_grad_one_of_two (isPer_coe 2 hmσ_top)
  have hDu_diff_cd : IsPeriodicContDiff 1 (fun x ↦ ∇ u_c x - ∇ uσ x) := hDu_c1.sub hDu_σ1
  have hDm_diff_cd : IsPeriodicContDiff 1 (fun x ↦ ∇ m_c x - ∇ mσ x) := hDm_c1.sub hDm_σ1
  have haDu_diff_cd : IsPeriodicContDiff 1 (fun y ↦ P.a y • (∇ u_c y - ∇ uσ y)) :=
    ⟨ha1.1.smul hDu_diff_cd.1, fun x l ↦ by
      dsimp only; rw [ha1.2 x l, hDu_c1.2 x l, hDu_σ1.2 x l]⟩
  have haDm_diff_cd : IsPeriodicContDiff 1 (fun y ↦ P.a y • (∇ m_c y - ∇ mσ y)) :=
    ⟨ha1.1.smul hDm_diff_cd.1, fun x l ↦ by
      dsimp only; rw [ha1.2 x l, hDm_c1.2 x l, hDm_σ1.2 x l]⟩
  have hmb_diff_cd : IsPeriodicContDiff 1 (fun y ↦ (m_c y - mσ y) • P.b y) :=
    ⟨hm1.1.smul hb1.1, fun x l ↦ by
      dsimp only; rw [hm_c1.2 x l, hmσ1.2 x l, hb1.2 x l]⟩
  have hmDu_c_cd : IsPeriodicContDiff 1 (fun y ↦ m_c y • ∇ u_c y) :=
    ⟨hm_c1.1.smul hDu_c1.1, fun x l ↦ by dsimp only; rw [hm_c1.2 x l, hDu_c1.2 x l]⟩
  have hmDu_σ_cd : IsPeriodicContDiff 1 (fun y ↦ mσ y • ∇ uσ y) :=
    ⟨hmσ1.1.smul hDu_σ1.1, fun x l ↦ by dsimp only; rw [hmσ1.2 x l, hDu_σ1.2 x l]⟩
  have hmDu_diff_cd : IsPeriodicContDiff 1 (fun y ↦ m_c y • ∇ u_c y - mσ y • ∇ uσ y) :=
    hmDu_c_cd.sub hmDu_σ_cd
  have hdiv_lin : ∀ {F₁ F₂ : Euc d → Euc d}, IsPeriodicContDiff 1 F₁ → IsPeriodicContDiff 1 F₂ →
      ∀ y, spatialDiv (fun z ↦ F₁ z - F₂ z) y = spatialDiv F₁ y - spatialDiv F₂ y := by
    intro F₁ F₂ hF₁ hF₂ y
    simp only [spatialDiv_apply]
    have hpd : ∀ i : Fin d, partialDeriv i (fun z ↦ (F₁ z - F₂ z) i) y =
        partialDeriv i (fun z ↦ F₁ z i) y - partialDeriv i (fun z ↦ F₂ z i) y := fun i ↦ by
      let p := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i
      exact partialDeriv_sub i ((p.differentiableAt).comp y (hF₁.1.differentiable one_ne_zero y))
        ((p.differentiableAt).comp y (hF₂.1.differentiable one_ne_zero y))
    simp_rw [hpd, Finset.sum_sub_distrib]
  have haDu_c_cd : IsPeriodicContDiff 1 (fun y ↦ P.a y • ∇ u_c y) :=
    ⟨ha1.1.smul hDu_c1.1, fun x l ↦ by dsimp only; rw [ha1.2 x l, hDu_c1.2 x l]⟩
  have haDu_σ_cd : IsPeriodicContDiff 1 (fun y ↦ P.a y • ∇ uσ y) :=
    ⟨ha1.1.smul hDu_σ1.1, fun x l ↦ by dsimp only; rw [ha1.2 x l, hDu_σ1.2 x l]⟩
  have haDm_c_cd : IsPeriodicContDiff 1 (fun y ↦ P.a y • ∇ m_c y) :=
    ⟨ha1.1.smul hDm_c1.1, fun x l ↦ by dsimp only; rw [ha1.2 x l, hDm_c1.2 x l]⟩
  have haDm_σ_cd : IsPeriodicContDiff 1 (fun y ↦ P.a y • ∇ mσ y) :=
    ⟨ha1.1.smul hDm_σ1.1, fun x l ↦ by dsimp only; rw [ha1.2 x l, hDm_σ1.2 x l]⟩
  have hmb_c_cd : IsPeriodicContDiff 1 (fun y ↦ m_c y • P.b y) :=
    ⟨hm_c1.1.smul hb1.1, fun x l ↦ by dsimp only; rw [hm_c1.2 x l, hb1.2 x l]⟩
  have hmb_σ_cd : IsPeriodicContDiff 1 (fun y ↦ mσ y • P.b y) :=
    ⟨hmσ1.1.smul hb1.1, fun x l ↦ by dsimp only; rw [hmσ1.2 x l, hb1.2 x l]⟩
  have hzero_pt : ∀ x,
      ((m_c x - mσ x) * (-(u_c x - uσ x) +
          spatialDiv (fun y ↦ P.a y • (∇ u_c y - ∇ uσ y)) x -
          ⟪P.b x, ∇ u_c x - ∇ uσ x⟫_ℝ - (‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ x‖ ^ 2 / 2) +
          (Real.log (m_c x) - Real.log (mσ x)) + (β (m_c x) - β (mσ x)) -
          σ * (mσ x + iterLaplacian (2 * k) mσ x)) +
        (u_c x - uσ x) * ((m_c x - mσ x) -
          spatialDiv (fun y ↦ P.a y • (∇ m_c y - ∇ mσ y)) x -
          spatialDiv (fun y ↦ (m_c y - mσ y) • P.b y) x -
          spatialDiv (fun y ↦ m_c y • ∇ u_c y - mσ y • ∇ uσ y) x -
          σ * (uσ x + iterLaplacian (2 * k) uσ x))) = 0 := fun x ↦ by
    have h1 : -u_c x + spatialDiv (fun y ↦ P.a y • ∇ u_c y) x -
        ⟪P.b x, ∇ u_c x⟫_ℝ - ‖∇ u_c x‖ ^ 2 / 2 - P.V x + Real.log (m_c x) = 0 := heq1_pt x
    have h2 : m_c x - spatialDiv (fun y ↦ P.a y • ∇ m_c y) x -
        spatialDiv (fun y ↦ m_c y • P.b y) x -
        spatialDiv (fun y ↦ m_c y • ∇ u_c y) x - 1 = 0 := heq2_pt x
    have hr1x := hr1 x
    have hr2x := hr2 x
    have hdiv_au := hdiv_lin haDu_c_cd haDu_σ_cd x
    have hdiv_am := hdiv_lin haDm_c_cd haDm_σ_cd x
    have hdiv_mb := hdiv_lin hmb_c_cd hmb_σ_cd x
    have hdiv_mdu := hdiv_lin hmDu_c_cd hmDu_σ_cd x
    have hsm_au : (fun y ↦ P.a y • (∇ u_c y - ∇ uσ y)) =
        fun y ↦ P.a y • ∇ u_c y - P.a y • ∇ uσ y := funext fun y ↦ smul_sub _ _ _
    have hsm_am : (fun y ↦ P.a y • (∇ m_c y - ∇ mσ y)) =
        fun y ↦ P.a y • ∇ m_c y - P.a y • ∇ mσ y := funext fun y ↦ smul_sub _ _ _
    have hsm_mb : (fun y ↦ (m_c y - mσ y) • P.b y) =
        fun y ↦ m_c y • P.b y - mσ y • P.b y := funext fun y ↦ sub_smul _ _ _
    have hA : -(u_c x - uσ x) +
        (spatialDiv (fun y ↦ P.a y • ∇ u_c y) x - spatialDiv (fun y ↦ P.a y • ∇ uσ y) x) -
        (⟪P.b x, ∇ u_c x⟫_ℝ - ⟪P.b x, ∇ uσ x⟫_ℝ) - (‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ x‖ ^ 2 / 2) +
        (Real.log (m_c x) - Real.log (mσ x)) + (0 - β (mσ x)) -
        σ * (mσ x + iterLaplacian (2 * k) mσ x) = 0 := by linarith [h1, hr1x]
    have hB : (m_c x - mσ x) -
        (spatialDiv (fun y ↦ P.a y • ∇ m_c y) x - spatialDiv (fun y ↦ P.a y • ∇ mσ y) x) -
        (spatialDiv (fun y ↦ m_c y • P.b y) x - spatialDiv (fun y ↦ mσ y • P.b y) x) -
        (spatialDiv (fun y ↦ m_c y • ∇ u_c y) x - spatialDiv (fun y ↦ mσ y • ∇ uσ y) x) -
        σ * (uσ x + iterLaplacian (2 * k) uσ x) = 0 := by linarith [h2, hr2x]
    rw [hsm_au, hsm_am, hsm_mb, hdiv_au, hdiv_am, hdiv_mb, hdiv_mdu, inner_sub_right, hβ_mc x,
      hA, hB]
    ring
  have hzero_int : ∫ x in unitCube d,
      ((m_c x - mσ x) * (-(u_c x - uσ x) +
          spatialDiv (fun y ↦ P.a y • (∇ u_c y - ∇ uσ y)) x -
          ⟪P.b x, ∇ u_c x - ∇ uσ x⟫_ℝ - (‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ x‖ ^ 2 / 2) +
          (Real.log (m_c x) - Real.log (mσ x)) + (β (m_c x) - β (mσ x)) -
          σ * (mσ x + iterLaplacian (2 * k) mσ x)) +
        (u_c x - uσ x) * ((m_c x - mσ x) -
          spatialDiv (fun y ↦ P.a y • (∇ m_c y - ∇ mσ y)) x -
          spatialDiv (fun y ↦ (m_c y - mσ y) • P.b y) x -
          spatialDiv (fun y ↦ m_c y • ∇ u_c y - mσ y • ∇ uσ y) x -
          σ * (uσ x + iterLaplacian (2 * k) uσ x))) = 0 := by
    simp_rw [hzero_pt]; exact integral_zero _ _
  have hm0 : IsPeriodicContDiff 0 (fun x ↦ m_c x - mσ x) := hm1.of_le bot_le
  have hu0 : IsPeriodicContDiff 0 (fun x ↦ u_c x - uσ x) := hu1.of_le bot_le
  have hD_c0 : IsPeriodicContDiff 0 (∇ u_c) := hDu_c1.of_le bot_le
  have hD_σ0 : IsPeriodicContDiff 0 (∇ uσ) := hDu_σ1.of_le bot_le
  have hDu_diff0 : IsPeriodicContDiff 0 (fun x ↦ ∇ u_c x - ∇ uσ x) := hDu_diff_cd.of_le bot_le
  have hibp_au := integral_mul_spatialDiv_eq_neg hm1 haDu_diff_cd
  have hibp_am := integral_mul_spatialDiv_eq_neg hu1 haDm_diff_cd
  have hibp_mb := integral_mul_spatialDiv_eq_neg hu1 hmb_diff_cd
  have hibp_mdu := integral_mul_spatialDiv_eq_neg hu1 hmDu_diff_cd
  have hcanc_ab : ∫ x in unitCube d,
      ((m_c x - mσ x) * spatialDiv (fun y ↦ P.a y • (∇ u_c y - ∇ uσ y)) x -
        (m_c x - mσ x) * ⟪P.b x, ∇ u_c x - ∇ uσ x⟫_ℝ -
        (u_c x - uσ x) * spatialDiv (fun y ↦ P.a y • (∇ m_c y - ∇ mσ y)) x -
        (u_c x - uσ x) * spatialDiv (fun y ↦ (m_c y - mσ y) • P.b y) x) = 0 := by
    have i1 : Integrable
        (fun x ↦ (m_c x - mσ x) * spatialDiv (fun y ↦ P.a y • (∇ u_c y - ∇ uσ y)) x)
        (torusMeasure d) := (hm0.mul haDu_diff_cd.spatialDiv_of_one).integrable
    have i2 : Integrable
        (fun x ↦ (m_c x - mσ x) * ⟪P.b x, ∇ u_c x - ∇ uσ x⟫_ℝ) (torusMeasure d) :=
      (hm0.mul ((isPer_coe 0 P.hb).inner hDu_diff0)).integrable
    have i3 : Integrable
        (fun x ↦ (u_c x - uσ x) * spatialDiv (fun y ↦ P.a y • (∇ m_c y - ∇ mσ y)) x)
        (torusMeasure d) := (hu0.mul haDm_diff_cd.spatialDiv_of_one).integrable
    have i4 : Integrable
        (fun x ↦ (u_c x - uσ x) * spatialDiv (fun y ↦ (m_c y - mσ y) • P.b y) x)
        (torusMeasure d) := (hu0.mul hmb_diff_cd.spatialDiv_of_one).integrable
    have i12 : Integrable (fun x ↦
        (m_c x - mσ x) * spatialDiv (fun y ↦ P.a y • (∇ u_c y - ∇ uσ y)) x -
          (m_c x - mσ x) * ⟪P.b x, ∇ u_c x - ∇ uσ x⟫_ℝ) (torusMeasure d) := i1.sub i2
    have i123 : Integrable (fun x ↦
        (m_c x - mσ x) * spatialDiv (fun y ↦ P.a y • (∇ u_c y - ∇ uσ y)) x -
          (m_c x - mσ x) * ⟪P.b x, ∇ u_c x - ∇ uσ x⟫_ℝ -
          (u_c x - uσ x) * spatialDiv (fun y ↦ P.a y • (∇ m_c y - ∇ mσ y)) x)
        (torusMeasure d) := i12.sub i3
    rw [integral_sub_unitCube i123 i4, integral_sub_unitCube i12 i3,
      integral_sub_unitCube i1 i2, hibp_au, hibp_am, hibp_mb]
    have ha_symm : ∫ x in unitCube d, ⟪∇ (fun x ↦ m_c x - mσ x) x,
          P.a x • (∇ u_c x - ∇ uσ x)⟫_ℝ =
        ∫ x in unitCube d, ⟪∇ (fun x ↦ u_c x - uσ x) x,
          P.a x • (∇ m_c x - ∇ mσ x)⟫_ℝ := by
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
      rw [grad_sub_eq_of_one hm_c1 hmσ1 x, grad_sub_eq_of_one hu_c1 huσ1 x,
        real_inner_smul_right, real_inner_smul_right, real_inner_comm]
    have hb_symm : ∫ x in unitCube d, (m_c x - mσ x) * ⟪P.b x, ∇ u_c x - ∇ uσ x⟫_ℝ =
        ∫ x in unitCube d, ⟪∇ (fun x ↦ u_c x - uσ x) x, (m_c x - mσ x) • P.b x⟫_ℝ := by
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
      rw [grad_sub_eq_of_one hu_c1 huσ1 x, real_inner_smul_right, real_inner_comm]
    linarith [ha_symm, hb_symm]
  have hcoerc_grad : ∫ x in unitCube d,
      (-(m_c x - mσ x) * (‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ x‖ ^ 2 / 2) -
        (u_c x - uσ x) * spatialDiv (fun y ↦ m_c y • ∇ u_c y - mσ y • ∇ uσ y) x) =
      (1 / 2) * ∫ x in unitCube d, (m_c x + mσ x) * ‖∇ u_c x - ∇ uσ x‖ ^ 2 := by
    have hns_c := isPer_normSq_div_two_zero hD_c0
    have hns_σ := isPer_normSq_div_two_zero hD_σ0
    have i1 : Integrable
        (fun x ↦ -(m_c x - mσ x) * (‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ x‖ ^ 2 / 2))
        (torusMeasure d) := (hm0.neg.mul (hns_c.sub hns_σ)).integrable
    have i2 : Integrable
        (fun x ↦ (u_c x - uσ x) * spatialDiv (fun y ↦ m_c y • ∇ u_c y - mσ y • ∇ uσ y) x)
        (torusMeasure d) := (hu0.mul hmDu_diff_cd.spatialDiv_of_one).integrable
    rw [integral_sub_unitCube i1 i2, hibp_mdu, sub_neg_eq_add]
    have i3 : Integrable (fun x ↦ ⟪∇ (fun y ↦ u_c y - uσ y) x,
        m_c x • ∇ u_c x - mσ x • ∇ uσ x⟫_ℝ) (torusMeasure d) :=
      (hu1.gradient_of_one.inner (hmDu_diff_cd.of_le bot_le)).integrable
    rw [← integral_add_unitCube i1 i3, ← integral_const_mul_unitCube]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
    rw [grad_sub_eq_of_one hu_c1 huσ1 x, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      real_inner_comm (∇ uσ x) (∇ u_c x)]
    ring
  let mσSob_2k : UnitAddTorus.PeriodicSobolev d 1 (2 * k) :=
    ⟨torusL2Equiv d (((hmσ_top.of_le bot_le).memLp 2).toLp mσ),
      memPeriodicSobolev_of_isPeriodicContDiff (2 * k) (isPer_coe (2 * k) hmσ_top)⟩
  let uσSob_2k : UnitAddTorus.PeriodicSobolev d 1 (2 * k) :=
    ⟨torusL2Equiv d (((huσ_top.of_le bot_le).memLp 2).toLp uσ),
      memPeriodicSobolev_of_isPeriodicContDiff (2 * k) (isPer_coe (2 * k) huσ_top)⟩
  have hm_ev_diff : fourierEval (mSob - mσSob_2k) = fun x ↦ m_c x - mσ x := funext fun x ↦ by
    rw [fourierEval_sub (by omega) hr]
    have hσ_eq : fourierEval mσSob_2k x = mσ x := eq_of_isPeriodicContDiff_ae_eq
      (fourierEval_isPeriodicContDiff (r := 0) (by omega) (by simpa using hr) mσSob_2k)
      (hmσ_top.of_le bot_le)
      ((fourierEval_ae_eq (by omega) hr mσSob_2k).trans
        (toEucFun_torusL2Equiv_ae ((hmσ_top.of_le bot_le).memLp 2))) x
    rw [hσ_eq]
  have hu_ev_diff : fourierEval (uSob - uσSob_2k) = fun x ↦ u_c x - uσ x := funext fun x ↦ by
    rw [fourierEval_sub (by omega) hr]
    have hσ_eq : fourierEval uσSob_2k x = uσ x := eq_of_isPeriodicContDiff_ae_eq
      (fourierEval_isPeriodicContDiff (r := 0) (by omega) (by simpa using hr) uσSob_2k)
      (huσ_top.of_le bot_le)
      ((fourierEval_ae_eq (by omega) hr uσSob_2k).trans
        (toEucFun_torusL2Equiv_ae ((huσ_top.of_le bot_le).memLp 2))) x
    rw [hσ_eq]
  have hreg_m := integral_mul_regElliptic_eq hk1 hr hσ hmσ_top (mSob - mσSob_2k)
  have hreg_u := integral_mul_regElliptic_eq hk1 hr hσ huσ_top (uSob - uσSob_2k)
  simp only [hm_ev_diff, hu_ev_diff] at hreg_m hreg_u
  have hβ_cd : IsPeriodicContDiff 0 (fun x ↦ β (m_c x) - β (mσ x)) :=
    (isPer_comp_zero hβ.1.continuousOn (hm_c_cd.of_le bot_le) hm_c_pos).sub
      (isPer_comp_zero hβ.1.continuousOn (hmσ_top.of_le bot_le) hmσ_pos)
  have hlog_cd : IsPeriodicContDiff 0 (fun x ↦ Real.log (m_c x) - Real.log (mσ x)) :=
    (isPer_log_zero (hm_c_cd.of_le bot_le) hm_c_pos).sub
      (isPer_log_zero (hmσ_top.of_le bot_le) hmσ_pos)
  have hsum_id : (1 / 2) * (∫ x in unitCube d, (m_c x + mσ x) * ‖∇ u_c x - ∇ uσ x‖ ^ 2) +
      (∫ x in unitCube d, (m_c x - mσ x) * (β (m_c x) - β (mσ x))) +
      (∫ x in unitCube d, (m_c x - mσ x) * (Real.log (m_c x) - Real.log (mσ x))) =
      σ * (HΔInner k (mSob - mσSob_2k) mσSob_2k + HΔInner k (uSob - uσSob_2k) uσSob_2k) := by
    have iA : Integrable (fun x ↦ (m_c x - mσ x) * (β (m_c x) - β (mσ x))) (torusMeasure d) :=
      (hm0.mul hβ_cd).integrable
    have iB : Integrable (fun x ↦ (m_c x - mσ x) * (Real.log (m_c x) - Real.log (mσ x)))
        (torusMeasure d) := (hm0.mul hlog_cd).integrable
    have iC : Integrable (fun x ↦ (-(m_c x - mσ x) * (‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ x‖ ^ 2 / 2) -
        (u_c x - uσ x) * spatialDiv (fun y ↦ m_c y • ∇ u_c y - mσ y • ∇ uσ y) x))
        (torusMeasure d) :=
      (hm0.neg.mul ((isPer_normSq_div_two_zero hD_c0).sub
        (isPer_normSq_div_two_zero hD_σ0))).integrable.sub
        (hu0.mul hmDu_diff_cd.spatialDiv_of_one).integrable
    have iD : Integrable (fun x ↦
        (m_c x - mσ x) * spatialDiv (fun y ↦ P.a y • (∇ u_c y - ∇ uσ y)) x -
          (m_c x - mσ x) * ⟪P.b x, ∇ u_c x - ∇ uσ x⟫_ℝ -
          (u_c x - uσ x) * spatialDiv (fun y ↦ P.a y • (∇ m_c y - ∇ mσ y)) x -
          (u_c x - uσ x) * spatialDiv (fun y ↦ (m_c y - mσ y) • P.b y) x)
        (torusMeasure d) :=
      (((hm0.mul haDu_diff_cd.spatialDiv_of_one).integrable.sub
        (hm0.mul ((isPer_coe 0 P.hb).inner hDu_diff0)).integrable).sub
        (hu0.mul haDm_diff_cd.spatialDiv_of_one).integrable).sub
        (hu0.mul hmb_diff_cd.spatialDiv_of_one).integrable
    have iE : Integrable (fun x ↦ (m_c x - mσ x) * (σ * (mσ x + iterLaplacian (2 * k) mσ x)))
        (torusMeasure d) :=
      (hm0.mul (((hmσ_top.of_le bot_le).add
        ((isPer_top_iterLaplacian (2 * k) hmσ_top).of_le bot_le)).smul σ)).integrable
    have iF : Integrable (fun x ↦ (u_c x - uσ x) * (σ * (uσ x + iterLaplacian (2 * k) uσ x)))
        (torusMeasure d) :=
      (hu0.mul (((huσ_top.of_le bot_le).add
        ((isPer_top_iterLaplacian (2 * k) huσ_top).of_le bot_le)).smul σ)).integrable
    have iAB : Integrable (fun x ↦
        (m_c x - mσ x) * (β (m_c x) - β (mσ x)) +
          (m_c x - mσ x) * (Real.log (m_c x) - Real.log (mσ x))) (torusMeasure d) := iA.add iB
    have iABC : Integrable (fun x ↦
        (m_c x - mσ x) * (β (m_c x) - β (mσ x)) +
          (m_c x - mσ x) * (Real.log (m_c x) - Real.log (mσ x)) +
          (-(m_c x - mσ x) * (‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ x‖ ^ 2 / 2) -
            (u_c x - uσ x) * spatialDiv (fun y ↦ m_c y • ∇ u_c y - mσ y • ∇ uσ y) x))
        (torusMeasure d) := iAB.add iC
    have iABCD : Integrable (fun x ↦
        (m_c x - mσ x) * (β (m_c x) - β (mσ x)) +
          (m_c x - mσ x) * (Real.log (m_c x) - Real.log (mσ x)) +
          (-(m_c x - mσ x) * (‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ x‖ ^ 2 / 2) -
            (u_c x - uσ x) * spatialDiv (fun y ↦ m_c y • ∇ u_c y - mσ y • ∇ uσ y) x) +
          ((m_c x - mσ x) * spatialDiv (fun y ↦ P.a y • (∇ u_c y - ∇ uσ y)) x -
            (m_c x - mσ x) * ⟪P.b x, ∇ u_c x - ∇ uσ x⟫_ℝ -
            (u_c x - uσ x) * spatialDiv (fun y ↦ P.a y • (∇ m_c y - ∇ mσ y)) x -
            (u_c x - uσ x) * spatialDiv (fun y ↦ (m_c y - mσ y) • P.b y) x))
        (torusMeasure d) := iABC.add iD
    have iEF : Integrable (fun x ↦
        (m_c x - mσ x) * (σ * (mσ x + iterLaplacian (2 * k) mσ x)) +
          (u_c x - uσ x) * (σ * (uσ x + iterLaplacian (2 * k) uσ x)))
        (torusMeasure d) := iE.add iF
    have hdecomp : ∫ x in unitCube d, (
        ((m_c x - mσ x) * (β (m_c x) - β (mσ x)) +
          (m_c x - mσ x) * (Real.log (m_c x) - Real.log (mσ x)) +
          (-(m_c x - mσ x) * (‖∇ u_c x‖ ^ 2 / 2 - ‖∇ uσ x‖ ^ 2 / 2) -
            (u_c x - uσ x) * spatialDiv (fun y ↦ m_c y • ∇ u_c y - mσ y • ∇ uσ y) x) +
          ((m_c x - mσ x) * spatialDiv (fun y ↦ P.a y • (∇ u_c y - ∇ uσ y)) x -
            (m_c x - mσ x) * ⟪P.b x, ∇ u_c x - ∇ uσ x⟫_ℝ -
            (u_c x - uσ x) * spatialDiv (fun y ↦ P.a y • (∇ m_c y - ∇ mσ y)) x -
            (u_c x - uσ x) * spatialDiv (fun y ↦ (m_c y - mσ y) • P.b y) x)) -
        ((m_c x - mσ x) * (σ * (mσ x + iterLaplacian (2 * k) mσ x)) +
          (u_c x - uσ x) * (σ * (uσ x + iterLaplacian (2 * k) uσ x)))) = 0 := by
      rw [← hzero_int]
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_; ring
    rw [integral_sub_unitCube iABCD iEF, integral_add_unitCube iABC iD,
      integral_add_unitCube iAB iC, integral_add_unitCube iA iB, integral_add_unitCube iE iF,
      hcanc_ab, hcoerc_grad, add_zero] at hdecomp
    linarith [hdecomp, hreg_m, hreg_u]
  have hm_hil : HΔInner k (mSob - mσSob_2k) mσSob_2k =
      HΔInner k (mSob - mσSob_2k) mSob - HΔNormSq k (mSob - mσSob_2k) := by
    have hsplit : mσSob_2k = mSob - (mSob - mσSob_2k) := by abel
    calc HΔInner k (mSob - mσSob_2k) mσSob_2k
        = HΔInner k (mSob - mσSob_2k) (mSob - (mSob - mσSob_2k)) := congrArg _ hsplit
      _ = HΔInner k (mSob - mσSob_2k) mSob - HΔNormSq k (mSob - mσSob_2k) := by
          rw [HΔInner_sub_right, HΔInner_self_eq]
  have hu_hil : HΔInner k (uSob - uσSob_2k) uσSob_2k =
      HΔInner k (uSob - uσSob_2k) uSob - HΔNormSq k (uSob - uσSob_2k) := by
    have hsplit : uσSob_2k = uSob - (uSob - uσSob_2k) := by abel
    calc HΔInner k (uSob - uσSob_2k) uσSob_2k
        = HΔInner k (uSob - uσSob_2k) (uSob - (uSob - uσSob_2k)) := congrArg _ hsplit
      _ = HΔInner k (uSob - uσSob_2k) uSob - HΔNormSq k (uSob - uσSob_2k) := by
          rw [HΔInner_sub_right, HΔInner_self_eq]
  have hbd_m := HΔInner_le_half_sum k (mSob - mσSob_2k) mSob
  have hbd_u := HΔInner_le_half_sum k (uSob - uσSob_2k) uSob
  have hdiff_m : HΔInner k (mSob - mσSob_2k) mσSob_2k ≤ HΔNormSq k mSob / 2 := by
    have h1 : 0 ≤ HΔNormSq k (mSob - mσSob_2k) := HΔNormSq_nonneg k _
    linarith [hm_hil, hbd_m]
  have hdiff_u : HΔInner k (uSob - uσSob_2k) uσSob_2k ≤ HΔNormSq k uSob / 2 := by
    have h1 : 0 ≤ HΔNormSq k (uSob - uσSob_2k) := HΔNormSq_nonneg k _
    linarith [hu_hil, hbd_u]
  have hrhs : σ * (HΔInner k (mSob - mσSob_2k) mσSob_2k +
      HΔInner k (uSob - uσSob_2k) uσSob_2k) ≤ C_base * σ := by
    dsimp only [C_base]
    nlinarith [hσ, hdiff_m, hdiff_u]
  linarith [hsum_id, hrhs]

end KeyComparisonEstimate

end Papers.arxiv_2604_00681
