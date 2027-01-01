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

public import Papers.arxiv_2604_00681.EvolutionaryComparison

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Parabolic `Remark 2.5` and Step 1 Variational Comparison (`\eqref{E4t}`, `\eqref{E5t}`)

Formalizes parabolic regularity upgrade `Remark 2.5` (`evolutionary_strongSol_memParabolicW21p`) and
Step 1 of the proof of Theorem 1.10 (`Th:uniq-time`) for:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

## Main declarations

* `eLpNorm_cylWeakLaplacian_le_mul_hessian`: control of `‖Δ_w f‖_{L^p}` by `d * ‖D²_w f‖_{L^p}`.
* `tendsto_eLpNorm_toReal_mono_cyl` and `tendsto_integral_diff_bilin_cyl`: exponent-monotonicity
  and bilinear Hölder limit helpers on `𝕋^d × (0, T)`.
* `evolutionary_strongSol_memParabolicW21p` (`\label{2.5}`): strong solutions belong to
  `W^{1,r'}(0, T; L^{r'}(𝕋^d)) ∩ L^{r'}(0, T; W^{2,r'}(𝕋^d))` and satisfy
  `u_t + a(x) Δ_w u - H(x, Du, m) = 0` a.e.
* `evol_weak_ineq_smooth` (`\eqref{E4t}`): integrated weak-solution variational inequality for
  smooth `(η, v)`.
* `evol_strong_eq_extended` (`\eqref{E5t}`): strong-solution variational identity tested against
  Sobolev perturbations `(η - m_t, v - u_t)`.
* `evol_subtracted_var_ineq` (`\eqref{eq:weaktimes}`): subtracted parabolic variational inequality
  on the `W^{1,r₁} × (W^{1,γ₁} ∩ W^{2,1}_{r'})` neighborhood of `(m, u)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Parabolic `Remark 2.5`, Cylindric Laplacian Bounds, and Limit Helpers -/

section ParabolicRemark25

theorem opNorm_innerSL_le_one (d : ℕ) :
    ‖(innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg x)) fun y ↦ ?_
  rw [one_mul, innerSL_apply_apply]
  exact abs_real_inner_le_norm x y

lemma eLpNorm_cylWeakLaplacian_le_mul_hessian {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    {f : Euc d × ℝ → ℝ} (hf : MemCylinderSpaceW2p T p f) :
    (eLpNorm (cylWeakLaplacian T f) p (cylinderMeasure d T)).toReal ≤
      (d : ℝ) * (eLpNorm (cylWeakHessian T f) p (cylinderMeasure d T)).toReal := by
  have hH := hf.memLp_hessian hT
  have hlap := hf.memLp_laplacian hT
  have hmono : eLpNorm (cylWeakLaplacian T f) p (cylinderMeasure d T) ≤
      ENNReal.ofReal (d : ℝ) * eLpNorm (cylWeakHessian T f) p (cylinderMeasure d T) := by
    calc eLpNorm (cylWeakLaplacian T f) p (cylinderMeasure d T)
        ≤ eLpNorm (fun q ↦ (d : ℝ) * ‖cylWeakHessian T f q‖) p (cylinderMeasure d T) := by
          refine eLpNorm_mono_ae hlap.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
          rw [cylWeakLaplacian, Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 : |∑ i : Fin d, cylWeakHessian T f q i i| ≤
              ∑ i : Fin d, |cylWeakHessian T f q i i| := Finset.abs_sum_le_sum_abs _ _
          have h2 : ∑ i : Fin d, |cylWeakHessian T f q i i| ≤
              ∑ _i : Fin d, ‖cylWeakHessian T f q‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact (norm_le_pi_norm (cylWeakHessian T f q i) i).trans
              (norm_le_pi_norm (cylWeakHessian T f q) i)
          have h3 : (∑ _i : Fin d, ‖cylWeakHessian T f q‖) = (d : ℝ) * ‖cylWeakHessian T f q‖ :=
            by simp [Finset.sum_const, nsmul_eq_mul]
          have hnn : 0 ≤ (d : ℝ) * ‖cylWeakHessian T f q‖ := by positivity
          exact (h1.trans (h2.trans_eq h3)).trans_eq (abs_of_nonneg hnn).symm
      _ = ‖(d : ℝ)‖ₑ * eLpNorm (cylWeakHessian T f) p (cylinderMeasure d T) := by
          rw [show (fun q ↦ (d : ℝ) * ‖cylWeakHessian T f q‖) =
                (d : ℝ) • fun q ↦ ‖cylWeakHessian T f q‖ by funext q; simp,
              eLpNorm_const_smul, eLpNorm_norm _ hH.aestronglyMeasurable]
      _ = ENNReal.ofReal (d : ℝ) * eLpNorm (cylWeakHessian T f) p (cylinderMeasure d T) := by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg d)]
  calc (eLpNorm (cylWeakLaplacian T f) p (cylinderMeasure d T)).toReal
      ≤ (ENNReal.ofReal (d : ℝ) * eLpNorm (cylWeakHessian T f) p (cylinderMeasure d T)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH.eLpNorm_lt_top).ne hmono
    _ = (d : ℝ) * (eLpNorm (cylWeakHessian T f) p (cylinderMeasure d T)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg d)]

lemma eLpNorm_toReal_mono_exponent_cyl {d : ℕ} {T : ℝ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] {p q : ℝ≥0∞} (hpq : p ≤ q)
    {f : Euc d × ℝ → E} (hf : AEStronglyMeasurable f (cylinderMeasure d T))
    (hq : MemLp f q (cylinderMeasure d T)) :
    (eLpNorm f p (cylinderMeasure d T)).toReal ≤
      T ^ (p.toReal⁻¹ - q.toReal⁻¹) * (eLpNorm f q (cylinderMeasure d T)).toReal := by
  have hle := eLpNorm_mono_exponent_cylinderMeasure hT.le hpq hf
  rw [ENNReal.ofReal_rpow_of_pos hT] at hle
  have htop : ENNReal.ofReal (T ^ (p.toReal⁻¹ - q.toReal⁻¹)) *
      eLpNorm f q (cylinderMeasure d T) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq.eLpNorm_lt_top.ne
  calc (eLpNorm f p (cylinderMeasure d T)).toReal
      ≤ (ENNReal.ofReal (T ^ (p.toReal⁻¹ - q.toReal⁻¹)) *
          eLpNorm f q (cylinderMeasure d T)).toReal :=
        ENNReal.toReal_mono htop hle
    _ = T ^ (p.toReal⁻¹ - q.toReal⁻¹) * (eLpNorm f q (cylinderMeasure d T)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hT.le _)]

lemma tendsto_eLpNorm_toReal_mono_cyl {d : ℕ} {T : ℝ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] {p q : ℝ≥0∞} (hpq : p ≤ q)
    {F : ℕ → Euc d × ℝ → E} (hFm : ∀ k, MemLp (F k) q (cylinderMeasure d T))
    (htend : Tendsto (fun k ↦ (eLpNorm (F k) q (cylinderMeasure d T)).toReal) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (eLpNorm (F k) p (cylinderMeasure d T)).toReal) atTop (𝓝 0) := by
  refine squeeze_zero (g := fun k ↦ T ^ (p.toReal⁻¹ - q.toReal⁻¹) *
      (eLpNorm (F k) q (cylinderMeasure d T)).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_) ?_
  · exact eLpNorm_toReal_mono_exponent_cyl hT hpq (hFm k).aestronglyMeasurable (hFm k)
  · simpa only [mul_zero] using
      tendsto_const_nhds (x := T ^ (p.toReal⁻¹ - q.toReal⁻¹)) |>.mul htend

theorem tendsto_integral_diff_bilin_cyl {d : ℕ} {T : ℝ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) {p q : ℝ} (hpq : p.HolderConjugate q)
    {f₀ : Euc d × ℝ → E₁} {g₀ : Euc d × ℝ → E₂}
    {f₁ : ℕ → Euc d × ℝ → E₁} {g₁ : ℕ → Euc d × ℝ → E₂}
    (hf₀ : MemLp f₀ (ENNReal.ofReal p) (cylinderMeasure d T))
    (hf₁ : ∀ k, MemLp (f₁ k) (ENNReal.ofReal p) (cylinderMeasure d T))
    (hg₀ : MemLp g₀ (ENNReal.ofReal q) (cylinderMeasure d T))
    (hg₁ : ∀ k, MemLp (g₁ k) (ENNReal.ofReal q) (cylinderMeasure d T))
    (hdf : Tendsto (fun k ↦ (eLpNorm (fun z ↦ f₁ k z - f₀ z)
      (ENNReal.ofReal p) (cylinderMeasure d T)).toReal) atTop (𝓝 0))
    (hdg : Tendsto (fun k ↦ (eLpNorm (fun z ↦ g₁ k z - g₀ z)
      (ENNReal.ofReal q) (cylinderMeasure d T)).toReal) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ z in cylinderSet d T, B (f₁ k z) (g₁ k z)) atTop
      (𝓝 (∫ z in cylinderSet d T, B (f₀ z) (g₀ z))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hq1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hpq.symm.lt.le
  let err : ℕ → ℝ := fun k ↦
    ‖B‖ * (eLpNorm (fun z ↦ f₁ k z - f₀ z) (ENNReal.ofReal p) (cylinderMeasure d T)).toReal *
      ((eLpNorm (fun z ↦ g₁ k z - g₀ z) (ENNReal.ofReal q) (cylinderMeasure d T)).toReal +
        (eLpNorm g₀ (ENNReal.ofReal q) (cylinderMeasure d T)).toReal) +
    ‖B‖ * (eLpNorm f₀ (ENNReal.ofReal p) (cylinderMeasure d T)).toReal *
      (eLpNorm (fun z ↦ g₁ k z - g₀ z) (ENNReal.ofReal q) (cylinderMeasure d T)).toReal
  have herr : Tendsto err atTop (𝓝 0) := by
    let c₀ := (eLpNorm g₀ (ENNReal.ofReal q) (cylinderMeasure d T)).toReal
    have ht1 : Tendsto (fun k ↦ ‖B‖ * (eLpNorm (fun z ↦ f₁ k z - f₀ z) (ENNReal.ofReal p)
        (cylinderMeasure d T)).toReal * ((eLpNorm (fun z ↦ g₁ k z - g₀ z) (ENNReal.ofReal q)
          (cylinderMeasure d T)).toReal + c₀)) atTop (𝓝 ((‖B‖ * 0) * (0 + c₀))) :=
      (tendsto_const_nhds.mul hdf).mul (hdg.add tendsto_const_nhds)
    have ht1' : Tendsto (fun k ↦ ‖B‖ * (eLpNorm (fun z ↦ f₁ k z - f₀ z) (ENNReal.ofReal p)
        (cylinderMeasure d T)).toReal * ((eLpNorm (fun z ↦ g₁ k z - g₀ z) (ENNReal.ofReal q)
          (cylinderMeasure d T)).toReal + c₀)) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using ht1
    have ht2 : Tendsto (fun k ↦ ‖B‖ * (eLpNorm f₀ (ENNReal.ofReal p)
        (cylinderMeasure d T)).toReal * (eLpNorm (fun z ↦ g₁ k z - g₀ z) (ENNReal.ofReal q)
          (cylinderMeasure d T)).toReal) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := ‖B‖ * (eLpNorm f₀ (ENNReal.ofReal p)
          (cylinderMeasure d T)).toReal)).mul hdg
    simpa only [err, add_zero] using ht1'.add ht2
  refine squeeze_zero (g := err) (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) herr
  rw [Real.norm_eq_abs]
  have hle := integral_diff_bilin_cyl_le B hpq (hf₁ k) hf₀ (hg₁ k) hg₀
  have hg1_bd : (eLpNorm (g₁ k) (ENNReal.ofReal q) (cylinderMeasure d T)).toReal ≤
      (eLpNorm (fun z ↦ g₁ k z - g₀ z) (ENNReal.ofReal q) (cylinderMeasure d T)).toReal +
        (eLpNorm g₀ (ENNReal.ofReal q) (cylinderMeasure d T)).toReal := by
    have hsplit : g₁ k = (fun z ↦ g₁ k z - g₀ z) + g₀ := by
      funext z; simp only [Pi.add_apply, sub_add_cancel]
    have htop : eLpNorm (fun z ↦ g₁ k z - g₀ z) (ENNReal.ofReal q) (cylinderMeasure d T) +
        eLpNorm g₀ (ENNReal.ofReal q) (cylinderMeasure d T) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨((hg₁ k).sub hg₀).eLpNorm_lt_top.ne, hg₀.eLpNorm_lt_top.ne⟩
    calc (eLpNorm (g₁ k) (ENNReal.ofReal q) (cylinderMeasure d T)).toReal
        ≤ (eLpNorm (fun z ↦ g₁ k z - g₀ z) (ENNReal.ofReal q) (cylinderMeasure d T) +
            eLpNorm g₀ (ENNReal.ofReal q) (cylinderMeasure d T)).toReal := by
          refine ENNReal.toReal_mono htop ?_
          conv_lhs => rw [hsplit]
          exact eLpNorm_add_le hq1
      _ = _ := ENNReal.toReal_add ((hg₁ k).sub hg₀).eLpNorm_lt_top.ne hg₀.eLpNorm_lt_top.ne
  exact hle.trans (add_le_add (mul_le_mul_of_nonneg_left hg1_bd (by positivity)) le_rfl)

theorem eq_zero_of_abs_le_evol {x : ℝ} (h : ∀ α > 0, |x| ≤ α) : x = 0 := by
  by_contra hx
  have hpos : 0 < |x| := abs_pos.mpr hx
  linarith [h (|x| / 2) (half_pos hpos)]

private lemma integrable_mul_contDiff0_cyl {d : ℕ} {T : ℝ} {f φ : Euc d × ℝ → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) (hφ : IsCylinderContDiff T 0 φ) :
    Integrable (fun q ↦ f q * φ q) (cylinderMeasure d T) := by
  simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff hf hφ

private lemma integrable_inner_contDiff0_cyl {d : ℕ} {T : ℝ}
    {F G : Euc d × ℝ → Euc d} (hF : Integrable F (cylinderMeasure d T))
    (hG : IsCylinderContDiff T 0 G) :
    Integrable (fun q ↦ ⟪F q, G q⟫_ℝ) (cylinderMeasure d T) := by
  obtain ⟨M, _, hM⟩ := hG.bounded_on_Icc
  have hcyl_mem : ∀ᵐ q ∂cylinderMeasure d T, q ∈ cylinderSet d T := by
    rw [cylinderMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_cylinderSet d T)
  refine (hF.norm.const_mul M).mono'
    (hF.aestronglyMeasurable.inner hG.1.continuous.aestronglyMeasurable) ?_
  filter_upwards [hcyl_mem] with q hq
  rw [Real.norm_eq_abs]
  calc |⟪F q, G q⟫_ℝ| ≤ ‖F q‖ * ‖G q‖ := abs_real_inner_le_norm (F q) (G q)
    _ ≤ ‖F q‖ * M := mul_le_mul_of_nonneg_left (hM q.1 q.2 ⟨hq.2.1.le, hq.2.2.le⟩) (norm_nonneg _)
    _ = M * ‖F q‖ := mul_comm _ _

private lemma memLp_periodic_mul_cyl {d : ℕ} {T : ℝ} {p : ℝ≥0∞} {a : Euc d → ℝ}
    {f : Euc d × ℝ → ℝ} (ha : IsPeriodicContDiff 0 a) (hf : MemLp f p (cylinderMeasure d T)) :
    MemLp (fun q ↦ a q.1 * f q) p (cylinderMeasure d T) := by
  obtain ⟨Ma, hMa_nn, hMa⟩ := ha.bounded
  refine (eLpNorm_mono_ae ((ha.1.continuous.comp continuous_fst).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) (g := Ma • f) (ae_of_all _ fun q ↦ ?_)).trans_lt ?_
  · change ‖a q.1 * f q‖ ≤ ‖(Ma • f) q‖
    rw [Real.norm_eq_abs, abs_mul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hMa_nn]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hMa q.1) (abs_nonneg _)
  · rw [eLpNorm_const_smul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top

/-- **Parabolic Remark 2.5 (`\label{2.5}`)**: under Assumptions 2.1, 2.2, 2.4, and 2.12, any
strong solution `(m, u)` satisfies `u ∈ W^{1,r'}(0, T; L^{r'}(𝕋^d)) ∩ L^{r'}(0, T; W^{2,r'}(𝕋^d))`
and `∂_t u + a(x) Δ_w u - H(x, D_x u, m) = 0` a.e. on `𝕋^d × (0, T)`. -/
theorem evolutionary_strongSol_memParabolicW21p {d : ℕ} {P : EvolutionaryProblem d}
    {r γ r₁ γ₁ : ℝ} {m u : Euc d × ℝ → ℝ}
    (h1 : Assump2_1 r γ r₁ γ₁) (h2 : EvolAssump2_2 P m)
    (h4 : EvolAssump24 P r γ r₁ γ₁ m u) (h12 : EvolAssump212 P r γ m u)
    (hstrong : IsEvolutionaryStrongSol P r₁ γ₁ m u) :
    MemCylinderParabolicW21p P.T (ENNReal.ofReal (Real.conjExponent r)) u ∧
      (fun q ↦ cylWeakTimeDeriv P.T u q + P.a q.1 * cylWeakLaplacian P.T u q -
        P.H q.1 (cylWeakGrad P.T u q) (m q)) =ᵐ[cylinderMeasure d P.T] 0 := by
  rcases hstrong with ⟨hm_w1p, hu_w1p, _, _, _, hm_init, hu_term, hhj, _⟩
  let r' := Real.conjExponent r
  have hr'1 : 1 < r' := one_lt_conjExponent h1.1.1
  have hr'0 : 0 < r' := zero_lt_one.trans hr'1
  have hpr'1 : 1 < ENNReal.ofReal r' := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hr'0).mpr hr'1
  have hr'_γ : r' < γ := stat_conj_r_lt_gamma h1.1.1 h1.2.1 h12.1.2
  have hu_r' : MemCylinderW1p P.T (ENNReal.ofReal r') u :=
    hu_w1p.mono_exponent (ENNReal.ofReal_le_ofReal (hr'_γ.le.trans h1.2.2))
  have hu_mem : MemLp u (ENNReal.ofReal r') (cylinderMeasure d P.T) := hu_r'.memLp
  have hut_mem : MemLp (cylWeakTimeDeriv P.T u) (ENNReal.ofReal r') (cylinderMeasure d P.T) :=
    hu_r'.memLp_timeDeriv P.hT
  obtain ⟨ε₀, hε₀, h4spec⟩ := h4
  have hnorm0 : evolW1pNorm d P.T (ENNReal.ofReal r₁) (fun q ↦ m q - m q) +
      evolW1pNorm d P.T (ENNReal.ofReal γ₁) (fun q ↦ u q - u q) ≤ ε₀ := by
    rw [evolW1pNorm_sub_self_eq_zero P.hT, evolW1pNorm_sub_self_eq_zero P.hT, add_zero]
    exact hε₀.le
  obtain ⟨hH_mem, _⟩ := h4spec m u hm_w1p hu_w1p hnorm0 h2 hm_init hu_term
  let g : Euc d × ℝ → ℝ := fun q ↦ P.H q.1 (cylWeakGrad P.T u q) (m q) - cylWeakTimeDeriv P.T u q
  have hg_mem : MemLp g (ENNReal.ofReal r') (cylinderMeasure d P.T) := hH_mem.sub hut_mem
  have hweak : ∀ φ : Euc d × ℝ → ℝ, IsCylinderCompactTest P.T φ →
      ∫ q in cylinderSet d P.T, u q * cylLaplacian (fun p ↦ P.a p.1 * φ p) q =
        ∫ q in cylinderSet d P.T, g q * φ q := by
    intro φ hφ
    have hφ0 : IsCylinderContDiff P.T 0 φ := hφ.1.of_le bot_le
    have hφ2 : IsCylinderContDiff P.T ((1 + 1 : ℕ) : WithTop ℕ∞) φ :=
      hφ.1.of_le (WithTop.coe_le_coe.mpr le_top)
    have haφ2 : IsCylinderContDiff P.T ((0 + 2 : ℕ) : WithTop ℕ∞) (fun p ↦ P.a p.1 * φ p) :=
      ⟨(P.ha.1.comp contDiff_fst).mul hφ2.1, fun x t k ↦ by simp [P.ha.2 x k, hφ2.2 x t k]⟩
    have hlap_cd : IsCylinderContDiff P.T 0 (cylLaplacian (fun p ↦ P.a p.1 * φ p)) := by
      simpa using haφ2.laplacian (m := 0)
    have hu_int : Integrable u (cylinderMeasure d P.T) :=
      memLp_one_iff_integrable.mp (hu_mem.mono_exponent (ENNReal.one_le_ofReal.mpr hr'1.le))
    have hut_int : Integrable (cylWeakTimeDeriv P.T u) (cylinderMeasure d P.T) :=
      memLp_one_iff_integrable.mp (hut_mem.mono_exponent (ENNReal.one_le_ofReal.mpr hr'1.le))
    have hH_int : Integrable (fun q ↦ P.H q.1 (cylWeakGrad P.T u q) (m q))
        (cylinderMeasure d P.T) :=
      memLp_one_iff_integrable.mp (hH_mem.mono_exponent (ENNReal.one_le_ofReal.mpr hr'1.le))
    have hint_lap : Integrable (fun q ↦ u q * cylLaplacian (fun p ↦ P.a p.1 * φ p) q)
        (cylinderMeasure d P.T) := integrable_mul_contDiff0_cyl hu_int hlap_cd
    have hint_H : Integrable (fun q ↦ P.H q.1 (cylWeakGrad P.T u q) (m q) * φ q)
        (cylinderMeasure d P.T) := integrable_mul_contDiff0_cyl hH_int hφ0
    have hint_ut : Integrable (fun q ↦ cylWeakTimeDeriv P.T u q * φ q)
        (cylinderMeasure d P.T) := integrable_mul_contDiff0_cyl hut_int hφ0
    have hint_udt : Integrable (fun q ↦ u q * cylTimeDeriv φ q) (cylinderMeasure d P.T) :=
      integrable_mul_contDiff0_cyl hu_int (hφ.1.timeDeriv_of_top.of_le bot_le)
    have htd := (hu_r'.hasCylinderWeakTimeDeriv P.hT).2.2 φ hφ
    have h_ut_eq : ∫ q, -u q * cylTimeDeriv φ q ∂cylinderMeasure d P.T =
        ∫ q, cylWeakTimeDeriv P.T u q * φ q ∂cylinderMeasure d P.T := by
      simp only [setIntegral_cylinderSet_eq_cylinder] at htd
      rw [integral_add hint_udt hint_ut] at htd
      have h_neg_int : ∫ q, -u q * cylTimeDeriv φ q ∂cylinderMeasure d P.T =
          -∫ q, u q * cylTimeDeriv φ q ∂cylinderMeasure d P.T := by
        rw [← integral_neg]
        exact integral_congr_ae (ae_of_all _ fun q ↦ by ring)
      linarith
    have hint_neg_udt : Integrable (fun q ↦ -u q * cylTimeDeriv φ q) (cylinderMeasure d P.T) :=
      hint_udt.neg.congr (ae_of_all _ fun q ↦ by simp only [Pi.neg_apply]; ring)
    have h0 := hhj φ hφ
    simp only [setIntegral_cylinderSet_eq_cylinder] at h0 ⊢
    have hint_lap_sub_H : Integrable
        (fun q ↦ u q * cylLaplacian (fun p ↦ P.a p.1 * φ p) q -
          P.H q.1 (cylWeakGrad P.T u q) (m q) * φ q) (cylinderMeasure d P.T) := hint_lap.sub hint_H
    have h0_eq : ∫ q, (-u q * cylTimeDeriv φ q +
        u q * cylLaplacian (fun p ↦ P.a p.1 * φ p) q -
        P.H q.1 (cylWeakGrad P.T u q) (m q) * φ q) ∂cylinderMeasure d P.T =
        (∫ q, -u q * cylTimeDeriv φ q ∂cylinderMeasure d P.T) +
          ((∫ q, u q * cylLaplacian (fun p ↦ P.a p.1 * φ p) q ∂cylinderMeasure d P.T) -
            (∫ q, P.H q.1 (cylWeakGrad P.T u q) (m q) * φ q ∂cylinderMeasure d P.T)) := by
      rw [← integral_sub hint_lap hint_H, ← integral_add hint_neg_udt hint_lap_sub_H]
      exact integral_congr_ae (ae_of_all _ fun q ↦ by ring)
    rw [h0_eq] at h0
    have hg_eq : ∫ q, g q * φ q ∂cylinderMeasure d P.T =
        (∫ q, P.H q.1 (cylWeakGrad P.T u q) (m q) * φ q ∂cylinderMeasure d P.T) -
          (∫ q, cylWeakTimeDeriv P.T u q * φ q ∂cylinderMeasure d P.T) := by
      rw [← integral_sub hint_H hint_ut]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); dsimp only [g]; ring
    linarith
  obtain ⟨hw2p, hlap⟩ := memCylinderSpaceW2p_of_div_elliptic_weak P.hT hpr'1 ENNReal.ofReal_ne_top
    P.ha P.ha_pos hu_mem hg_mem hweak
  refine ⟨⟨hu_r', hw2p⟩, hlap.mono fun q hq ↦ ?_⟩
  dsimp only [g, Pi.zero_apply] at hq ⊢
  linarith

end ParabolicRemark25

/-! ### 2. Step 1: Smooth Weak Inequality (`\eqref{E4t}`), Extended Strong Identity (`\eqref{E5t}`),
and Subtracted Variational Inequality (`\eqref{eq:weaktimes}`) -/

section Step1Comparison

private lemma isCylinderContDiff_comp_H {d : ℕ} (P : EvolutionaryProblem d) {η v : Euc d × ℝ → ℝ}
    (hη : IsCylinderContDiff P.T 1 η) (hη_mem : ∀ q, η q ∈ P.E.set)
    (hv : IsCylinderContDiff P.T 2 v) :
    IsCylinderContDiff P.T 0 (fun q ↦ P.H q.1 (cylGrad v q) (η q)) := by
  have hv2 : IsCylinderContDiff P.T ((1 + 1 : ℕ) : WithTop ℕ∞) v := hv
  have hdv : IsCylinderContDiff P.T 1 (cylGrad v) := hv2.grad (m := 1)
  have hcomp : Continuous (fun q : Euc d × ℝ ↦ (q.1, cylGrad v q, η q)) :=
    continuous_fst.prodMk (hdv.1.continuous.prodMk hη.1.continuous)
  refine ⟨contDiff_zero.mpr <|
    (P.hH_cd.continuousOn.comp_continuous hcomp fun q ↦ ⟨trivial, trivial, hη_mem q⟩),
    fun x t k ↦ ?_⟩
  simp only [hdv.2 x t k, hη.2 x t k]
  exact P.hH_per x (cylGrad v (x, t)) (η (x, t)) k

private lemma isCylinderContDiff_comp_mul_gradP {d : ℕ} (P : EvolutionaryProblem d)
    {η v : Euc d × ℝ → ℝ} (hη : IsCylinderContDiff P.T 2 η) (hη_mem : ∀ q, η q ∈ P.E.set)
    (hv : IsCylinderContDiff P.T ((2 + 1 : ℕ) : WithTop ℕ∞) v) :
    IsCylinderContDiff P.T 1 (fun q ↦ η q • P.toStationary.gradP q.1 (cylGrad v q) (η q)) := by
  have hdv : IsCylinderContDiff P.T 2 (cylGrad v) := hv.grad (m := 2)
  have hη1 : IsCylinderContDiff P.T 1 η := hη.of_le (by simp)
  have hdv1 : IsCylinderContDiff P.T 1 (cylGrad v) := hdv.of_le (by simp)
  have hcomp_cd : ContDiff ℝ 1 (fun q : Euc d × ℝ ↦ (q.1, cylGrad v q, η q)) :=
    contDiff_fst.prodMk (hdv1.1.prodMk hη1.1)
  have hgradP_cd : ContDiff ℝ 1 (fun q : Euc d × ℝ ↦
      P.toStationary.gradP q.1 (cylGrad v q) (η q)) :=
    P.toStationary.contDiffOn_gradP.comp_contDiff hcomp_cd fun q ↦ ⟨trivial, trivial, hη_mem q⟩
  refine ⟨hη1.1.smul hgradP_cd, fun x t k ↦ ?_⟩
  simp only [hη.2 x t k, hdv.2 x t k, P.toStationary.isUnitPeriodic_gradP]

private lemma isCylinderContDiff_spatialDiv {d : ℕ} {T : ℝ} {F : Euc d × ℝ → Euc d}
    (hF : IsCylinderContDiff T 1 F) : IsCylinderContDiff T 0 (cylSpatialDiv F) := by
  have heq : cylSpatialDiv F = fun p ↦ ∑ i : Fin d, cylPartialDeriv i (fun q ↦ F q i) p := by
    funext p; simp [cylSpatialDiv, spatialDiv_apply, cylPartialDeriv]
  rw [heq]
  have hcomp : ∀ i : Fin d, IsCylinderContDiff T ((0 + 1 : ℕ) : WithTop ℕ∞) (fun q ↦ F q i) :=
    fun i ↦ by
      have hproj : (fun q ↦ F q i) = (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ) ∘ F := rfl
      refine ⟨by rw [hproj]; exact (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff.comp hF.1,
        fun x t k ↦ by simp [hF.2 x t k]⟩
  have hpd : ∀ i : Fin d, IsCylinderContDiff T 0 (cylPartialDeriv i (fun q ↦ F q i)) :=
    fun i ↦ (hcomp i).partialDeriv (m := 0) i
  refine ⟨ContDiff.sum fun i _ ↦ (hpd i).1, fun x t k ↦ ?_⟩
  exact Finset.sum_congr rfl fun i _ ↦ (hpd i).2 x t k

private lemma differentiableAt_slice_coord {d : ℕ} {T : ℝ} {F : Euc d × ℝ → Euc d}
    (hF : IsCylinderContDiff T 1 F) (t : ℝ) (x : Euc d) (i : Fin d) :
    DifferentiableAt ℝ (fun y : Euc d ↦ F (y, t) i) x := by
  have hproj : (fun q ↦ F q i) = (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ) ∘ F := rfl
  have h1 : ContDiff ℝ 1 (fun q : Euc d × ℝ ↦ F q i) := by
    rw [hproj]
    exact (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff.comp hF.1
  exact ((h1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) x

private lemma cylSpatialDiv_add {d : ℕ} {T : ℝ} {F₁ F₂ : Euc d × ℝ → Euc d}
    (h₁ : IsCylinderContDiff T 1 F₁) (h₂ : IsCylinderContDiff T 1 F₂) (q : Euc d × ℝ) :
    cylSpatialDiv (fun p ↦ F₁ p + F₂ p) q = cylSpatialDiv F₁ q + cylSpatialDiv F₂ q := by
  rcases q with ⟨x, t⟩
  simp only [cylSpatialDiv, spatialDiv_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd1 := differentiableAt_slice_coord h₁ t x i
  have hd2 := differentiableAt_slice_coord h₂ t x i
  have hfun : (fun y : Euc d ↦ (F₁ (y, t) + F₂ (y, t)) i) =
      (fun y ↦ F₁ (y, t) i) + (fun y ↦ F₂ (y, t) i) := by
    funext y; simp [PiLp.add_apply]
  rw [partialDeriv, partialDeriv, partialDeriv, hfun, fderiv_add hd1 hd2, add_apply]

private lemma cylSpatialDiv_cylGrad {d : ℕ} {T : ℝ} {g : Euc d × ℝ → ℝ}
    (hg : IsCylinderContDiff T 2 g) (q : Euc d × ℝ) :
    cylSpatialDiv (cylGrad g) q = cylLaplacian g q := by
  rcases q with ⟨x, t⟩
  rw [cylSpatialDiv, cylLaplacian, spatialDiv_apply]
  have hcd2 : ContDiff ℝ (2 : WithTop ℕ∞) (fun y : Euc d ↦ g (y, t)) :=
    hg.1.comp (contDiff_id.prodMk contDiff_const)
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ g (y, t))) x :=
    (hcd2.fderiv_right (m := (1 : ℕ∞)) le_rfl).differentiable (by simp) x
  rw [laplacian_eq_sum_partialDeriv hdiff2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : (fun y : Euc d ↦ cylGrad g (y, t) i) =
      partialDeriv i (fun y : Euc d ↦ g (y, t)) := by
    funext y; exact gradient_apply_eq_partialDeriv _ _ _
  rw [heq]

private lemma isCylinderContDiff_mul_a_eta {d : ℕ} (P : EvolutionaryProblem d)
    {η : Euc d × ℝ → ℝ} (hη : IsCylinderContDiff P.T 2 η) :
    IsCylinderContDiff P.T ((1 + 1 : ℕ) : WithTop ℕ∞) (fun p ↦ P.a p.1 * η p) :=
  ⟨(P.ha.1.comp contDiff_fst).mul hη.1, fun x t k ↦ by simp [P.ha.2 x k, hη.2 x t k]⟩

/-- **Step 1 weak inequality (`\eqref{E4t}`)**: testing a weak solution `(m_t, u_t)` against smooth
`(η, v)` satisfying the boundary conditions and integrating by parts in space yields
`\eqref{E4t}`. -/
theorem evol_weak_ineq_smooth {d : ℕ} {P : EvolutionaryProblem d} {r γ : ℝ}
    (_hr : 1 < r) (hγ : 1 < γ) {m_t u_t : Euc d × ℝ → ℝ}
    (hw : IsEvolutionaryWeakSol P r γ m_t u_t) {η v : Euc d × ℝ → ℝ}
    (hη : IsCylinderContDiff P.T ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hη_mem : ∀ q, η q ∈ P.E.set)
    (hη_0 : ∀ x : Euc d, η (x, 0) = P.m₀ x)
    (hv : IsCylinderContDiff P.T ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hv_T : ∀ x : Euc d, v (x, P.T) = P.uT x) :
    0 ≤ ∫ q in cylinderSet d P.T,
      ((η q - m_t q) * (cylTimeDeriv v q + P.a q.1 * cylLaplacian v q -
          P.H q.1 (cylGrad v q) (η q)) +
       (v q - u_t q) * cylTimeDeriv η q +
       ⟪cylGrad v q - cylWeakGrad P.T u_t q,
         cylGrad (fun p ↦ P.a p.1 * η p) q +
           η q • P.toStationary.gradP q.1 (cylGrad v q) (η q)⟫_ℝ) := by
  rcases hw with ⟨hm_t_Lr, hu_t_W1γ, _, hvar⟩
  have hwineq := hvar η v hη (fun q _ ↦ hη_mem q) hη_0 hv hv_T
  have hη1 : IsCylinderContDiff P.T 1 η := hη.of_le (WithTop.coe_le_coe.mpr le_top)
  have hη2 : IsCylinderContDiff P.T 2 η := hη.of_le (WithTop.coe_le_coe.mpr le_top)
  have hv2 : IsCylinderContDiff P.T 2 v := hv.of_le (WithTop.coe_le_coe.mpr le_top)
  have hv3 : IsCylinderContDiff P.T ((2 + 1 : ℕ) : WithTop ℕ∞) v :=
    hv.of_le (WithTop.coe_le_coe.mpr le_top)
  let F₁ : Euc d × ℝ → Euc d := cylGrad (fun p ↦ P.a p.1 * η p)
  let F₂ : Euc d × ℝ → Euc d := fun p ↦ η p • P.toStationary.gradP p.1 (cylGrad v p) (η p)
  let F : Euc d × ℝ → Euc d := fun p ↦ F₁ p + F₂ p
  have haη2 := isCylinderContDiff_mul_a_eta P hη2
  have hF1_cd : IsCylinderContDiff P.T 1 F₁ := haη2.grad (m := 1)
  have hF2_cd : IsCylinderContDiff P.T 1 F₂ := isCylinderContDiff_comp_mul_gradP P hη2 hη_mem hv3
  have hF_cd : IsCylinderContDiff P.T 1 F := hF1_cd.add hF2_cd
  have hdivF : ∀ q, cylSpatialDiv F q =
      cylLaplacian (fun p ↦ P.a p.1 * η p) q + cylSpatialDiv F₂ q := fun q ↦ by
    rw [cylSpatialDiv_add hF1_cd hF2_cd q, cylSpatialDiv_cylGrad haη2 q]
  let diff : Euc d × ℝ → ℝ := fun q ↦ v q - u_t q
  have hv_W1γ : MemCylinderSpaceW1p P.T (ENNReal.ofReal γ) v :=
    (hv.of_le (WithTop.coe_le_coe.mpr le_top)).memCylinderSpaceW1p (ENNReal.ofReal γ)
  have hdiff_W1γ : MemCylinderSpaceW1p P.T (ENNReal.ofReal γ) diff := hv_W1γ.sub hu_t_W1γ
  have hibp := memCylinderSpaceW1p_integral_inner_eq_neg_mul_cylSpatialDiv P.hT hγ hdiff_W1γ hF_cd
  have hwg_diff : cylWeakGrad P.T diff =ᵐ[cylinderMeasure d P.T]
      fun q ↦ cylGrad v q - cylWeakGrad P.T u_t q := by
    have hsub := cylWeakGrad_sub_ae_eq P.hT hv_W1γ hu_t_W1γ
    have hgv := isCylinderContDiff_cylWeakGrad_ae_eq P.hT (hv.of_le (WithTop.coe_le_coe.mpr le_top))
    filter_upwards [hsub, hgv] with q hq1 hq2
    rw [hq1, hq2]
  have hγ1 : 1 ≤ ENNReal.ofReal γ := ENNReal.one_le_ofReal.mpr hγ.le
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr _hr.le
  have hm_t_int : Integrable (fun q ↦ η q - m_t q) (cylinderMeasure d P.T) :=
    hη.integrable.sub (hm_t_Lr.integrable hr1)
  have hdiff_int : Integrable diff (cylinderMeasure d P.T) := hdiff_W1γ.1.integrable hγ1
  have hA_cd : IsCylinderContDiff P.T 0
      (fun q ↦ cylTimeDeriv v q + P.a q.1 * cylLaplacian v q - P.H q.1 (cylGrad v q) (η q)) := by
    have hvt : IsCylinderContDiff P.T 0 (cylTimeDeriv v) := hv.timeDeriv_of_top.of_le bot_le
    have hvlap : IsCylinderContDiff P.T 0 (cylLaplacian v) := hv.laplacian_of_top.of_le bot_le
    have ha0 : IsCylinderContDiff P.T 0 (fun q : Euc d × ℝ ↦ P.a q.1) :=
      ⟨(P.ha.1.of_le bot_le).comp contDiff_fst, fun x t k ↦ P.ha.2 x k⟩
    exact (hvt.add (ha0.mul hvlap)).sub (isCylinderContDiff_comp_H P hη1 hη_mem hv2)
  have hT1_int : Integrable (fun q ↦ (η q - m_t q) *
      (cylTimeDeriv v q + P.a q.1 * cylLaplacian v q - P.H q.1 (cylGrad v q) (η q)))
      (cylinderMeasure d P.T) := integrable_mul_contDiff0_cyl hm_t_int hA_cd
  have hT2_int : Integrable (fun q ↦ diff q * cylTimeDeriv η q) (cylinderMeasure d P.T) :=
    integrable_mul_contDiff0_cyl hdiff_int (hη.timeDeriv_of_top.of_le bot_le)
  have hT3_int : Integrable (fun q ↦ diff q * cylSpatialDiv F q) (cylinderMeasure d P.T) :=
    integrable_mul_contDiff0_cyl hdiff_int (isCylinderContDiff_spatialDiv hF_cd)
  have hT4_int : Integrable (fun q ↦ ⟪cylWeakGrad P.T diff q, F q⟫_ℝ) (cylinderMeasure d P.T) :=
    integrable_inner_contDiff0_cyl ((hdiff_W1γ.memLp_grad P.hT).integrable hγ1) (hF_cd.of_le bot_le)
  have hT12_int : Integrable (fun q ↦ (η q - m_t q) * (cylTimeDeriv v q +
      P.a q.1 * cylLaplacian v q - P.H q.1 (cylGrad v q) (η q)) +
      diff q * cylTimeDeriv η q) (cylinderMeasure d P.T) := hT1_int.add hT2_int
  have h_lhs_split : ∫ q in cylinderSet d P.T,
      ((η q - m_t q) * (cylTimeDeriv v q + P.a q.1 * cylLaplacian v q -
          P.H q.1 (cylGrad v q) (η q)) +
        diff q * (cylTimeDeriv η q - cylLaplacian (fun p ↦ P.a p.1 * η p) q -
          cylSpatialDiv F₂ q)) =
      ((∫ q in cylinderSet d P.T, (η q - m_t q) * (cylTimeDeriv v q +
          P.a q.1 * cylLaplacian v q - P.H q.1 (cylGrad v q) (η q))) +
        (∫ q in cylinderSet d P.T, diff q * cylTimeDeriv η q)) -
      (∫ q in cylinderSet d P.T, diff q * cylSpatialDiv F q) := by
    simp only [setIntegral_cylinderSet_eq_cylinder]
    rw [← integral_add hT1_int hT2_int, ← integral_sub hT12_int hT3_int]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only; rw [hdivF q]; ring
  have h_rhs_split : ∫ q in cylinderSet d P.T,
      ((η q - m_t q) * (cylTimeDeriv v q + P.a q.1 * cylLaplacian v q -
          P.H q.1 (cylGrad v q) (η q)) +
        diff q * cylTimeDeriv η q +
        ⟪cylGrad v q - cylWeakGrad P.T u_t q, F q⟫_ℝ) =
      ((∫ q in cylinderSet d P.T, (η q - m_t q) * (cylTimeDeriv v q +
          P.a q.1 * cylLaplacian v q - P.H q.1 (cylGrad v q) (η q))) +
        (∫ q in cylinderSet d P.T, diff q * cylTimeDeriv η q)) +
      (∫ q in cylinderSet d P.T, ⟪cylWeakGrad P.T diff q, F q⟫_ℝ) := by
    simp only [setIntegral_cylinderSet_eq_cylinder]
    have h4eq : ∫ q, ⟪cylWeakGrad P.T diff q, F q⟫_ℝ ∂cylinderMeasure d P.T =
        ∫ q, ⟪cylGrad v q - cylWeakGrad P.T u_t q, F q⟫_ℝ ∂cylinderMeasure d P.T :=
      integral_congr_ae (hwg_diff.mono fun q hq ↦ by dsimp only; rw [hq])
    have hT4'_int : Integrable (fun q ↦ ⟪cylGrad v q - cylWeakGrad P.T u_t q, F q⟫_ℝ)
        (cylinderMeasure d P.T) :=
      hT4_int.congr (hwg_diff.mono fun q hq ↦ by dsimp only; rw [hq])
    rw [h4eq, ← integral_add hT1_int hT2_int, ← integral_add hT12_int hT4'_int]
  have heq : ∫ q in cylinderSet d P.T,
        ((η q - m_t q) * (cylTimeDeriv v q + P.a q.1 * cylLaplacian v q -
            P.H q.1 (cylGrad v q) (η q)) +
          diff q * (cylTimeDeriv η q - cylLaplacian (fun p ↦ P.a p.1 * η p) q -
            cylSpatialDiv F₂ q)) =
      ∫ q in cylinderSet d P.T,
        ((η q - m_t q) * (cylTimeDeriv v q + P.a q.1 * cylLaplacian v q -
            P.H q.1 (cylGrad v q) (η q)) +
          diff q * cylTimeDeriv η q +
          ⟪cylGrad v q - cylWeakGrad P.T u_t q, F q⟫_ℝ) := by
    rw [h_lhs_split, h_rhs_split, hibp]; ring
  exact heq ▸ hwineq

private lemma cylGrad_comp_psi {d : ℕ} {T : ℝ} {ψ : Euc d × ℝ → ℝ}
    (hψ : IsCylinderCompactTest T ψ) :
    IsCylinderContDiff T 1 (cylGrad ψ) :=
  (hψ.1.of_le (WithTop.coe_le_coe.mpr le_top)).grad (m := 1)

private lemma cylSpatialDiv_cylGrad_eq {d : ℕ} {T : ℝ} {ψ : Euc d × ℝ → ℝ}
    (hψ : IsCylinderCompactTest T ψ) (q : Euc d × ℝ) :
    cylSpatialDiv (cylGrad ψ) q = cylLaplacian ψ q :=
  cylSpatialDiv_cylGrad (hψ.1.of_le (WithTop.coe_le_coe.mpr le_top)) q

/-- **Step 1 strong identity (`\eqref{E5t}`)**: the strong solution satisfies the integrated
adjoint identity when tested against Sobolev differences `(η - m_t, v - u_t)`. -/
theorem evol_strong_eq_extended {d : ℕ} {P : EvolutionaryProblem d} {r γ r₁ γ₁ : ℝ}
    {m u m_t u_t η v : Euc d × ℝ → ℝ}
    (h1 : Assump2_1 r γ r₁ γ₁) (h2 : EvolAssump2_2 P m)
    (h4 : EvolAssump24 P r γ r₁ γ₁ m u) (h12 : EvolAssump212 P r γ m u)
    (hstrong : IsEvolutionaryStrongSol P r₁ γ₁ m u) (hw : IsEvolutionaryWeakSol P r γ m_t u_t)
    (_hη : MemCylinderW1p P.T (ENNReal.ofReal r₁) η)
    (hv : MemCylinderW1p P.T (ENNReal.ofReal γ₁) v) :
    ∫ q in cylinderSet d P.T,
      ((η q - m_t q) * (cylWeakTimeDeriv P.T u q + P.a q.1 * cylWeakLaplacian P.T u q -
          P.H q.1 (cylWeakGrad P.T u q) (m q)) +
       (v q - u_t q) * cylWeakTimeDeriv P.T m q +
       ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
         cylWeakGrad P.T (fun p ↦ P.a p.1 * m p) q +
           m q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q)⟫_ℝ) = 0 := by
  have hγ' := one_lt_conjExponent h1.2.1
  have hγ_conj : γ.HolderConjugate (Real.conjExponent γ) := holderConjugate_conjExponent h1.2.1
  have hγ'_r : Real.conjExponent γ < r := stat_conj_gamma_lt_r h1.1.1 h1.2.1 h12.1.1
  have hγ'_r1 : ENNReal.ofReal (Real.conjExponent γ) ≤ ENNReal.ofReal r₁ :=
    ENNReal.ofReal_le_ofReal (hγ'_r.le.trans h1.1.2)
  have hr1 : 1 ≤ ENNReal.ofReal r₁ := ENNReal.one_le_ofReal.mpr (by linarith [h1.1.1, h1.1.2])
  have hγ_le_γ1 : ENNReal.ofReal γ ≤ ENNReal.ofReal γ₁ := ENNReal.ofReal_le_ofReal h1.2.2
  have ⟨_, hae0⟩ := evolutionary_strongSol_memParabolicW21p h1 h2 h4 h12 hstrong
  rcases hstrong with ⟨hm_w1p, hu_w1p, _, _, _, hm_init, hu_term, _, hfp⟩
  rcases hw with ⟨_, hu_t_W1γ, _, _⟩
  obtain ⟨ε₀, hε₀, h4spec⟩ := h4
  have hnorm0 : evolW1pNorm d P.T (ENNReal.ofReal r₁) (fun q ↦ m q - m q) +
      evolW1pNorm d P.T (ENNReal.ofReal γ₁) (fun q ↦ u q - u q) ≤ ε₀ := by
    rw [evolW1pNorm_sub_self_eq_zero P.hT, evolW1pNorm_sub_self_eq_zero P.hT, add_zero]
    exact hε₀.le
  obtain ⟨_, hmgp_mem, _⟩ := h4spec m u hm_w1p hu_w1p hnorm0 h2 hm_init hu_term
  have ham_w1p : MemCylinderSpaceW1p P.T (ENNReal.ofReal r₁) (fun q ↦ P.a q.1 * m q) :=
    memCylinderSpaceW1p_mul_periodic P.hT hr1 P.ha hm_w1p.memCylinderSpaceW1p
  let G₁ : Euc d × ℝ → ℝ := cylWeakTimeDeriv P.T m
  let G₂ : Euc d × ℝ → Euc d := fun q ↦
    cylWeakGrad P.T (fun p ↦ P.a p.1 * m p) q +
      m q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q)
  have hG1_mem : MemLp G₁ (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T) :=
    (hm_w1p.memLp_timeDeriv P.hT).mono_exponent hγ'_r1
  have hG2_mem : MemLp G₂ (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T) :=
    ((ham_w1p.memLp_grad P.hT).mono_exponent hγ'_r1).add hmgp_mem
  have h_test_zero : ∀ ψ : Euc d × ℝ → ℝ, IsCylinderCompactTest P.T ψ →
      ∫ q in cylinderSet d P.T, (ψ q * G₁ q + ⟪cylGrad ψ q, G₂ q⟫_ℝ) = 0 := by
    intro ψ hψ
    have hψ_grad_cd := cylGrad_comp_psi hψ
    have hψ_td_cd : IsCylinderContDiff P.T 0 (cylTimeDeriv ψ) :=
      hψ.1.timeDeriv_of_top.of_le bot_le
    have hψ0 : IsCylinderContDiff P.T 0 ψ := hψ.1.of_le bot_le
    have h_m_td := (hm_w1p.hasCylinderWeakTimeDeriv P.hT).2.2 ψ hψ
    have h_am_ibp := memCylinderSpaceW1p_integral_inner_eq_neg_mul_cylSpatialDiv P.hT
      (by linarith [h1.1.1, h1.1.2]) ham_w1p hψ_grad_cd
    have hint_mtd : Integrable (fun q ↦ m q * cylTimeDeriv ψ q) (cylinderMeasure d P.T) :=
      integrable_mul_contDiff0_cyl (hm_w1p.memLp.integrable hr1) hψ_td_cd
    have hint_ψG1 : Integrable (fun q ↦ ψ q * G₁ q) (cylinderMeasure d P.T) := by
      simpa only [mul_comm] using
        integrable_mul_contDiff0_cyl ((hm_w1p.memLp_timeDeriv P.hT).integrable hr1) hψ0
    have hint_am_lap : Integrable (fun q ↦ (P.a q.1 * m q) * cylLaplacian ψ q)
        (cylinderMeasure d P.T) :=
      integrable_mul_contDiff0_cyl (ham_w1p.1.integrable hr1)
        (hψ.1.laplacian_of_top.of_le bot_le)
    have hint_grad_ψ : Integrable
        (fun q ↦ ⟪cylWeakGrad P.T (fun p ↦ P.a p.1 * m p) q, cylGrad ψ q⟫_ℝ)
        (cylinderMeasure d P.T) :=
      integrable_inner_contDiff0_cyl ((ham_w1p.memLp_grad P.hT).integrable hr1)
        (hψ_grad_cd.of_le bot_le)
    have hγ'_1 : 1 ≤ ENNReal.ofReal (Real.conjExponent γ) := ENNReal.one_le_ofReal.mpr hγ'.le
    have hint_mgp_ψ : Integrable
        (fun q ↦ ⟪m q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q), cylGrad ψ q⟫_ℝ)
        (cylinderMeasure d P.T) :=
      integrable_inner_contDiff0_cyl (hmgp_mem.integrable hγ'_1) (hψ_grad_cd.of_le bot_le)
    have hfp_ψ := hfp ψ hψ
    simp only [setIntegral_cylinderSet_eq_cylinder] at h_m_td h_am_ibp hfp_ψ ⊢
    have htd_rewrite : ∫ q, -m q * cylTimeDeriv ψ q ∂cylinderMeasure d P.T =
        ∫ q, ψ q * G₁ q ∂cylinderMeasure d P.T := by
      have hint_ψG1' : Integrable (fun q ↦ G₁ q * ψ q) (cylinderMeasure d P.T) :=
        hint_ψG1.congr (ae_of_all _ fun q ↦ by dsimp only; ring)
      rw [integral_add hint_mtd hint_ψG1'] at h_m_td
      have hneg : (fun q ↦ -m q * cylTimeDeriv ψ q) = fun q ↦ -(m q * cylTimeDeriv ψ q) := by
        funext q; ring
      rw [hneg, integral_neg]
      have hcomm : ∫ q, G₁ q * ψ q ∂cylinderMeasure d P.T =
          ∫ q, ψ q * G₁ q ∂cylinderMeasure d P.T :=
        integral_congr_ae (ae_of_all _ fun q ↦ mul_comm _ _)
      linarith
    have hlap_rewrite : -∫ q, (P.a q.1 * m q) * cylLaplacian ψ q ∂cylinderMeasure d P.T =
        ∫ q, ⟪cylGrad ψ q, cylWeakGrad P.T (fun p ↦ P.a p.1 * m p) q⟫_ℝ
          ∂cylinderMeasure d P.T := by
      have hdiv : ∀ q, cylSpatialDiv (cylGrad ψ) q = cylLaplacian ψ q :=
        fun q ↦ cylSpatialDiv_cylGrad_eq hψ q
      have hl : ∫ q, (P.a q.1 * m q) * cylSpatialDiv (cylGrad ψ) q ∂cylinderMeasure d P.T =
          ∫ q, (P.a q.1 * m q) * cylLaplacian ψ q ∂cylinderMeasure d P.T :=
        integral_congr_ae (ae_of_all _ fun q ↦ by dsimp only; rw [hdiv q])
      have hr_comm : ∫ q, ⟪cylWeakGrad P.T (fun p ↦ P.a p.1 * m p) q, cylGrad ψ q⟫_ℝ
            ∂cylinderMeasure d P.T =
          ∫ q, ⟪cylGrad ψ q, cylWeakGrad P.T (fun p ↦ P.a p.1 * m p) q⟫_ℝ
            ∂cylinderMeasure d P.T :=
        integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _)
      linarith
    have h_mgp_comm : Integrable (fun q ↦
        ⟪cylGrad ψ q, m q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q)⟫_ℝ)
        (cylinderMeasure d P.T) :=
      hint_mgp_ψ.congr (ae_of_all _ fun _ ↦ real_inner_comm _ _)
    have h_fp_split : ∫ q, (-m q * cylTimeDeriv ψ q - (P.a q.1 * m q) * cylLaplacian ψ q +
        ⟪m q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q), cylGrad ψ q⟫_ℝ)
          ∂cylinderMeasure d P.T =
        (∫ q, -m q * cylTimeDeriv ψ q ∂cylinderMeasure d P.T) +
          (-∫ q, (P.a q.1 * m q) * cylLaplacian ψ q ∂cylinderMeasure d P.T) +
          (∫ q, ⟪cylGrad ψ q, m q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q)⟫_ℝ
            ∂cylinderMeasure d P.T) := by
      have h_neg_mtd : Integrable (fun q ↦ -m q * cylTimeDeriv ψ q) (cylinderMeasure d P.T) :=
        hint_mtd.neg.congr (ae_of_all _ fun q ↦ by simp only [Pi.neg_apply]; ring)
      have h_neg_am : Integrable (fun q ↦ -((P.a q.1 * m q) * cylLaplacian ψ q))
          (cylinderMeasure d P.T) := hint_am_lap.neg
      have h_neg_sum : Integrable (fun q ↦ -m q * cylTimeDeriv ψ q +
          -((P.a q.1 * m q) * cylLaplacian ψ q)) (cylinderMeasure d P.T) :=
        h_neg_mtd.add h_neg_am
      rw [← integral_neg, ← integral_add h_neg_mtd h_neg_am,
        ← integral_add h_neg_sum h_mgp_comm]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      dsimp only; rw [real_inner_comm]; ring
    rw [h_fp_split, htd_rewrite, hlap_rewrite] at hfp_ψ
    have h_am_comm : Integrable (fun q ↦
        ⟪cylGrad ψ q, cylWeakGrad P.T (fun p ↦ P.a p.1 * m p) q⟫_ℝ) (cylinderMeasure d P.T) :=
      hint_grad_ψ.congr (ae_of_all _ fun _ ↦ real_inner_comm _ _)
    have h_sum_int : ∫ q, (ψ q * G₁ q + ⟪cylGrad ψ q, G₂ q⟫_ℝ) ∂cylinderMeasure d P.T =
        (∫ q, ψ q * G₁ q ∂cylinderMeasure d P.T) +
          ((∫ q, ⟪cylGrad ψ q, cylWeakGrad P.T (fun p ↦ P.a p.1 * m p) q⟫_ℝ
              ∂cylinderMeasure d P.T) +
            (∫ q, ⟪cylGrad ψ q, m q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q)⟫_ℝ
              ∂cylinderMeasure d P.T)) := by
      have h_am_mgp : Integrable (fun q ↦
          ⟪cylGrad ψ q, cylWeakGrad P.T (fun p ↦ P.a p.1 * m p) q⟫_ℝ +
          ⟪cylGrad ψ q, m q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q)⟫_ℝ)
          (cylinderMeasure d P.T) := h_am_comm.add h_mgp_comm
      rw [← integral_add h_am_comm h_mgp_comm, ← integral_add hint_ψG1 h_am_mgp]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      simp only [G₂, inner_add_right]
    linarith
  let w : Euc d × ℝ → ℝ := fun q ↦ v q - u_t q
  have hv_W1γ : MemCylinderSpaceW1p P.T (ENNReal.ofReal γ) v :=
    hv.memCylinderSpaceW1p.mono_exponent hγ_le_γ1
  have hw_W1γ : MemCylinderSpaceW1p P.T (ENNReal.ofReal γ) w := hv_W1γ.sub hu_t_W1γ
  have hw_grad_eq : cylWeakGrad P.T w =ᵐ[cylinderMeasure d P.T]
      fun q ↦ cylWeakGrad P.T v q - cylWeakGrad P.T u_t q :=
    cylWeakGrad_sub_ae_eq P.hT hv_W1γ hu_t_W1γ
  have h_w_zero : ∫ q in cylinderSet d P.T, (w q * G₁ q + ⟪cylWeakGrad P.T w q, G₂ q⟫_ℝ) = 0 := by
    refine eq_zero_of_abs_le_evol fun α hα ↦ ?_
    let M : ℝ :=
      (eLpNorm G₁ (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T)).toReal +
      (eLpNorm G₂ (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T)).toReal + 1
    have hM_pos : 0 < M := by positivity
    let tol := α / (2 * M)
    have htol : 0 < tol := by positivity
    obtain ⟨ψ, hψ, hψ_close⟩ :=
      exists_isCylinderCompactTest_close_memCylinderSpaceW1p P.hT h1.2.1.le hw_W1γ htol
    have hψ_w1γ := isCylinderContDiff_one_memCylinderSpaceW1p P.hT (ENNReal.ofReal γ)
      (hψ.1.of_le (WithTop.coe_le_coe.mpr le_top))
    have h_val_tol : (eLpNorm (fun q ↦ w q - ψ q) (ENNReal.ofReal γ)
        (cylinderMeasure d P.T)).toReal ≤ tol := by
      have hneg : eLpNorm (fun q ↦ w q - ψ q) (ENNReal.ofReal γ) (cylinderMeasure d P.T) =
          eLpNorm (fun q ↦ ψ q - w q) (ENNReal.ofReal γ) (cylinderMeasure d P.T) := by
        have heq : (fun q ↦ w q - ψ q) = -(fun q ↦ ψ q - w q) := by
          funext q; simp only [Pi.neg_apply]; ring
        rw [heq, eLpNorm_neg]
      rw [hneg]
      have : (eLpNorm (fun q ↦ ψ q - w q) (ENNReal.ofReal γ) (cylinderMeasure d P.T)).toReal ≤
          evolSpaceW1pNorm d P.T (ENNReal.ofReal γ) (fun q ↦ ψ q - w q) :=
        le_add_of_nonneg_right ENNReal.toReal_nonneg
      exact this.trans hψ_close.le
    have h_grad_tol : (eLpNorm (fun q ↦ cylWeakGrad P.T w q - cylGrad ψ q) (ENNReal.ofReal γ)
        (cylinderMeasure d P.T)).toReal ≤ tol := by
      have h_ae : (fun q ↦ cylWeakGrad P.T w q - cylGrad ψ q) =ᵐ[cylinderMeasure d P.T]
          -(cylWeakGrad P.T (fun p ↦ ψ p - w p)) := by
        filter_upwards [cylWeakGrad_sub_ae_eq P.hT hψ_w1γ.1 hw_W1γ, hψ_w1γ.2] with q hq1 hq2
        rw [Pi.neg_apply, hq1, hq2]; simp [neg_sub]
      rw [eLpNorm_congr_ae h_ae, eLpNorm_neg]
      have : (eLpNorm (cylWeakGrad P.T (fun p ↦ ψ p - w p)) (ENNReal.ofReal γ)
            (cylinderMeasure d P.T)).toReal ≤
          evolSpaceW1pNorm d P.T (ENNReal.ofReal γ) (fun p ↦ ψ p - w p) :=
        le_add_of_nonneg_left ENNReal.toReal_nonneg
      exact this.trans hψ_close.le
    have hMG1 : (eLpNorm G₁ (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T)).toReal ≤
        M := by dsimp [M]; linarith [ENNReal.toReal_nonneg (a :=
          eLpNorm G₂ (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T))]
    have hMG2 : (eLpNorm G₂ (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T)).toReal ≤
        M := by dsimp [M]; linarith [ENNReal.toReal_nonneg (a :=
          eLpNorm G₁ (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T))]
    have h_t1 : |(∫ q in cylinderSet d P.T, w q * G₁ q) -
        (∫ q in cylinderSet d P.T, ψ q * G₁ q)| ≤ M * tol := by
      have h_diff := integral_diff_bilin_cyl_le (ContinuousLinearMap.mul ℝ ℝ) hγ_conj
        hw_W1γ.1 hψ_w1γ.1.1 hG1_mem hG1_mem
      have h_zero : (eLpNorm (fun z ↦ G₁ z - G₁ z) (ENNReal.ofReal (Real.conjExponent γ))
          (cylinderMeasure d P.T)).toReal = 0 := by simp [sub_self]
      rw [h_zero, mul_zero, add_zero] at h_diff
      refine h_diff.trans ?_
      calc ‖ContinuousLinearMap.mul ℝ ℝ‖ *
            (eLpNorm (fun z ↦ w z - ψ z) (ENNReal.ofReal γ) (cylinderMeasure d P.T)).toReal *
            (eLpNorm G₁ (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T)).toReal
          ≤ 1 * tol * M :=
            mul_le_mul (mul_le_mul (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) h_val_tol
              ENNReal.toReal_nonneg (by positivity)) hMG1 ENNReal.toReal_nonneg (by positivity)
        _ = M * tol := by ring
    have hψ_grad_mem : MemLp (cylGrad ψ) (ENNReal.ofReal γ) (cylinderMeasure d P.T) :=
      MemLp.ae_eq hψ_w1γ.2 (hψ_w1γ.1.memLp_grad P.hT)
    have h_t2 : |(∫ q in cylinderSet d P.T, ⟪cylWeakGrad P.T w q, G₂ q⟫_ℝ) -
        (∫ q in cylinderSet d P.T, ⟪cylGrad ψ q, G₂ q⟫_ℝ)| ≤ M * tol := by
      have h_diff := integral_diff_bilin_cyl_le (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) hγ_conj
        (hw_W1γ.memLp_grad P.hT) hψ_grad_mem hG2_mem hG2_mem
      have h_zero : (eLpNorm (fun z ↦ G₂ z - G₂ z) (ENNReal.ofReal (Real.conjExponent γ))
          (cylinderMeasure d P.T)).toReal = 0 := by simp [sub_self]
      rw [h_zero, mul_zero, add_zero] at h_diff
      refine h_diff.trans ?_
      calc ‖(innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ)‖ *
            (eLpNorm (fun z ↦ cylWeakGrad P.T w z - cylGrad ψ z) (ENNReal.ofReal γ)
              (cylinderMeasure d P.T)).toReal *
            (eLpNorm G₂ (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T)).toReal
          ≤ 1 * tol * M :=
            mul_le_mul (mul_le_mul (opNorm_innerSL_le_one d) h_grad_tol
              ENNReal.toReal_nonneg (by positivity)) hMG2 ENNReal.toReal_nonneg (by positivity)
        _ = M * tol := by ring
    have hi_w1 : Integrable (fun q ↦ w q * G₁ q) (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hγ_conj hw_W1γ.1 hG1_mem
    have hi_w2 : Integrable (fun q ↦ ⟪cylWeakGrad P.T w q, G₂ q⟫_ℝ) (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) hγ_conj
        (hw_W1γ.memLp_grad P.hT) hG2_mem
    have hi_ψ1 : Integrable (fun q ↦ ψ q * G₁ q) (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hγ_conj hψ_w1γ.1.1 hG1_mem
    have hi_ψ2 : Integrable (fun q ↦ ⟪cylGrad ψ q, G₂ q⟫_ℝ) (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) hγ_conj
        hψ_grad_mem hG2_mem
    have hψ0_eq := h_test_zero ψ hψ
    simp only [setIntegral_cylinderSet_eq_cylinder] at hψ0_eq h_t1 h_t2 ⊢
    rw [integral_add hi_w1 hi_w2]
    rw [integral_add hi_ψ1 hi_ψ2] at hψ0_eq
    have hsum : (∫ q, w q * G₁ q ∂cylinderMeasure d P.T) +
          (∫ q, ⟪cylWeakGrad P.T w q, G₂ q⟫_ℝ ∂cylinderMeasure d P.T) =
        ((∫ q, w q * G₁ q ∂cylinderMeasure d P.T) -
          (∫ q, ψ q * G₁ q ∂cylinderMeasure d P.T)) +
        ((∫ q, ⟪cylWeakGrad P.T w q, G₂ q⟫_ℝ ∂cylinderMeasure d P.T) -
          (∫ q, ⟪cylGrad ψ q, G₂ q⟫_ℝ ∂cylinderMeasure d P.T)) := by linarith [hψ0_eq]
    rw [hsum]
    calc |((∫ q, w q * G₁ q ∂cylinderMeasure d P.T) -
            (∫ q, ψ q * G₁ q ∂cylinderMeasure d P.T)) +
          ((∫ q, ⟪cylWeakGrad P.T w q, G₂ q⟫_ℝ ∂cylinderMeasure d P.T) -
            (∫ q, ⟪cylGrad ψ q, G₂ q⟫_ℝ ∂cylinderMeasure d P.T))|
        ≤ |(∫ q, w q * G₁ q ∂cylinderMeasure d P.T) -
            (∫ q, ψ q * G₁ q ∂cylinderMeasure d P.T)| +
          |(∫ q, ⟪cylWeakGrad P.T w q, G₂ q⟫_ℝ ∂cylinderMeasure d P.T) -
            (∫ q, ⟪cylGrad ψ q, G₂ q⟫_ℝ ∂cylinderMeasure d P.T)| := abs_add_le _ _
      _ ≤ M * tol + M * tol := add_le_add h_t1 h_t2
      _ = 2 * M * (α / (2 * M)) := by ring
      _ = α := mul_div_cancel₀ α (by positivity)
  simp only [setIntegral_cylinderSet_eq_cylinder] at h_w_zero ⊢
  refine (integral_congr_ae ?_).trans h_w_zero
  filter_upwards [hae0, hw_grad_eq] with q hq1 hq2
  dsimp only [Pi.zero_apply] at hq1
  dsimp only [w, G₁, G₂]
  rw [hq1, mul_zero, zero_add, hq2]

private lemma tendsto_cylWeakGrad_periodic_mul {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {a : Euc d → ℝ} (ha : IsPeriodicContDiff 2 a) {F : ℕ → Euc d × ℝ → ℝ}
    (hF : ∀ k, MemCylinderSpaceW1p T p (F k))
    (hconv : Tendsto (fun k ↦ evolW1pNorm d T p (F k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (eLpNorm (cylWeakGrad T (fun q ↦ a q.1 * F k q)) p
      (cylinderMeasure d T)).toReal) atTop (𝓝 0) := by
  have ha1 : IsPeriodicContDiff 1 a := ha.of_le (by simp)
  obtain ⟨Ma, hMa_nn, hMa⟩ := ha1.bounded
  have ha11 : IsPeriodicContDiff ((1 : WithTop ℕ∞) + 1) a := ha
  obtain ⟨Mda, hMda_nn, hMda⟩ := (ha11.gradient_periodic.of_le bot_le).bounded
  have hga_cont : Continuous (∇ a) := by
    have : ∇ a = fun x ↦ (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ a x) := by
      funext x; rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
      (ha1.1.continuous_fderiv (by simp))
  have hle : ∀ k, (eLpNorm (cylWeakGrad T (fun q ↦ a q.1 * F k q)) p
      (cylinderMeasure d T)).toReal ≤ (Ma + Mda) * evolW1pNorm d T p (F k) := fun k ↦ by
    have hwg := (hasCylinderWeakGrad_mul_periodic hT hp ha (hF k)).cylWeakGrad_ae_eq hT
    have hF_g := (hF k).memLp_grad hT
    have h_t1 : eLpNorm (fun q ↦ a q.1 • cylWeakGrad T (F k) q) p (cylinderMeasure d T) ≤
        ENNReal.ofReal Ma * eLpNorm (cylWeakGrad T (F k)) p (cylinderMeasure d T) := by
      calc eLpNorm (fun q ↦ a q.1 • cylWeakGrad T (F k) q) p (cylinderMeasure d T)
          ≤ eLpNorm (Ma • cylWeakGrad T (F k)) p (cylinderMeasure d T) := by
            refine eLpNorm_mono_ae ((ha1.1.continuous.comp continuous_fst).aestronglyMeasurable.smul
              hF_g.aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
            rw [norm_smul, Real.norm_eq_abs, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg hMa_nn]
            exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hMa q.1)
              (norm_nonneg _)
        _ = ENNReal.ofReal Ma * eLpNorm (cylWeakGrad T (F k)) p (cylinderMeasure d T) := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hMa_nn]
    have h_t2 : eLpNorm (fun q ↦ F k q • ∇ a q.1) p (cylinderMeasure d T) ≤
        ENNReal.ofReal Mda * eLpNorm (F k) p (cylinderMeasure d T) := by
      calc eLpNorm (fun q ↦ F k q • ∇ a q.1) p (cylinderMeasure d T)
          ≤ eLpNorm (fun q ↦ Mda * |F k q|) p (cylinderMeasure d T) := by
            refine eLpNorm_mono_ae ((hF k).1.aestronglyMeasurable.smul
              (hga_cont.comp continuous_fst).aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
            rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hMda_nn,
              abs_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right (hMda q.1) (abs_nonneg _)
        _ = ENNReal.ofReal Mda * eLpNorm (F k) p (cylinderMeasure d T) := by
            rw [show (fun q ↦ Mda * |F k q|) = Mda • fun q ↦ ‖F k q‖ by
                  funext q; simp [Real.norm_eq_abs],
                eLpNorm_const_smul, eLpNorm_norm _ (hF k).1.aestronglyMeasurable,
                Real.eNorm_eq_ofReal_abs, abs_of_nonneg hMda_nn]
    have h1_top : ENNReal.ofReal Ma * eLpNorm (cylWeakGrad T (F k)) p (cylinderMeasure d T) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF_g.eLpNorm_lt_top.ne
    have h2_top : ENNReal.ofReal Mda * eLpNorm (F k) p (cylinderMeasure d T) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hF k).1.eLpNorm_lt_top.ne
    have henn : eLpNorm (cylWeakGrad T (fun q ↦ a q.1 * F k q)) p (cylinderMeasure d T) ≤
        ENNReal.ofReal Ma * eLpNorm (cylWeakGrad T (F k)) p (cylinderMeasure d T) +
          ENNReal.ofReal Mda * eLpNorm (F k) p (cylinderMeasure d T) := by
      rw [eLpNorm_congr_ae hwg]
      exact (eLpNorm_add_le hp (f := fun q ↦ a q.1 • cylWeakGrad T (F k) q)
        (g := fun q ↦ F k q • ∇ a q.1)).trans (add_le_add h_t1 h_t2)
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1_top, h2_top⟩) henn
    rw [ENNReal.toReal_add h1_top h2_top, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hMa_nn, ENNReal.toReal_ofReal hMda_nn] at hto
    refine hto.trans ?_
    dsimp only [evolW1pNorm, evolSpaceW1pNorm]
    have hnt : 0 ≤ (eLpNorm (cylWeakTimeDeriv T (F k)) p (cylinderMeasure d T)).toReal :=
      ENNReal.toReal_nonneg
    have hnf : 0 ≤ (eLpNorm (F k) p (cylinderMeasure d T)).toReal := ENNReal.toReal_nonneg
    have hng : 0 ≤ (eLpNorm (cylWeakGrad T (F k)) p (cylinderMeasure d T)).toReal :=
      ENNReal.toReal_nonneg
    nlinarith
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hle ?_
  simpa only [mul_zero] using tendsto_const_nhds.mul hconv

private lemma tendsto_cylLaplacian_sub_toReal {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    {a : Euc d → ℝ} (ha : IsPeriodicContDiff 2 a) {v : Euc d × ℝ → ℝ}
    (hv : MemCylinderSpaceW2p T p v) {vk : ℕ → Euc d × ℝ → ℝ}
    (hvk : ∀ k, IsCylinderContDiff T 2 (vk k))
    (hconv : Tendsto (fun k ↦ evolParabolicW21pNorm d T p (fun q ↦ vk k q - v q)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (eLpNorm (fun q ↦ a q.1 * cylLaplacian (vk k) q -
      a q.1 * cylWeakLaplacian T v q) p (cylinderMeasure d T)).toReal) atTop (𝓝 0) := by
  have ha0 : IsPeriodicContDiff 0 a := ha.of_le bot_le
  obtain ⟨Ma, hMa_nn, hMa⟩ := ha0.bounded
  have hle : ∀ k, (eLpNorm (fun q ↦ a q.1 * cylLaplacian (vk k) q -
      a q.1 * cylWeakLaplacian T v q) p (cylinderMeasure d T)).toReal ≤
      (Ma * d) * evolParabolicW21pNorm d T p (fun q ↦ vk k q - v q) := fun k ↦ by
    have hvk_w2 : MemCylinderSpaceW2p T p (vk k) := (hvk k).memCylinderSpaceW2p p
    have h_ae : (fun q ↦ a q.1 * cylLaplacian (vk k) q - a q.1 * cylWeakLaplacian T v q) =ᵐ[
        cylinderMeasure d T]
        fun q ↦ a q.1 * cylWeakLaplacian T (fun z ↦ vk k z - v z) q := by
      filter_upwards [isCylinderContDiff_cylWeakLaplacian_ae_eq hT (hvk k),
        cylWeakLaplacian_sub_ae_eq hT hvk_w2 hv] with q hq1 hq2
      rw [hq2, hq1]; ring
    have hdiff_w2 : MemCylinderSpaceW2p T p (fun z ↦ vk k z - v z) := hvk_w2.sub hv
    have h_lap := hdiff_w2.memLp_laplacian hT
    have henn : eLpNorm (fun q ↦ a q.1 * cylWeakLaplacian T (fun z ↦ vk k z - v z) q) p
        (cylinderMeasure d T) ≤
        ENNReal.ofReal Ma * eLpNorm (cylWeakLaplacian T (fun z ↦ vk k z - v z)) p
          (cylinderMeasure d T) := by
      calc eLpNorm (fun q ↦ a q.1 * cylWeakLaplacian T (fun z ↦ vk k z - v z) q) p
            (cylinderMeasure d T)
          ≤ eLpNorm (Ma • cylWeakLaplacian T (fun z ↦ vk k z - v z)) p (cylinderMeasure d T) := by
            refine eLpNorm_mono_ae ((ha0.1.continuous.comp continuous_fst).aestronglyMeasurable.mul
              h_lap.aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg hMa_nn]
            exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hMa q.1)
              (abs_nonneg _)
        _ = ENNReal.ofReal Ma * eLpNorm (cylWeakLaplacian T (fun z ↦ vk k z - v z)) p
              (cylinderMeasure d T) := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hMa_nn]
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_lap.eLpNorm_lt_top.ne) henn
    rw [eLpNorm_congr_ae h_ae]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMa_nn] at hto
    have hdl := eLpNorm_cylWeakLaplacian_le_mul_hessian hT hdiff_w2
    have h_hess_le : (eLpNorm (cylWeakHessian T (fun z ↦ vk k z - v z)) p
        (cylinderMeasure d T)).toReal ≤ evolParabolicW21pNorm d T p (fun z ↦ vk k z - v z) := by
      dsimp only [evolParabolicW21pNorm]
      exact le_add_of_nonneg_left (evolW1pNorm_nonneg d T p _)
    calc (eLpNorm (fun q ↦ a q.1 * cylWeakLaplacian T (fun z ↦ vk k z - v z) q) p
          (cylinderMeasure d T)).toReal
        ≤ Ma * (eLpNorm (cylWeakLaplacian T (fun z ↦ vk k z - v z)) p
            (cylinderMeasure d T)).toReal := hto
      _ ≤ Ma * ((d : ℝ) * (eLpNorm (cylWeakHessian T (fun z ↦ vk k z - v z)) p
            (cylinderMeasure d T)).toReal) :=
          mul_le_mul_of_nonneg_left hdl hMa_nn
      _ ≤ Ma * ((d : ℝ) * evolParabolicW21pNorm d T p (fun z ↦ vk k z - v z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_hess_le (Nat.cast_nonneg d))
            hMa_nn
      _ = (Ma * d) * evolParabolicW21pNorm d T p (fun z ↦ vk k z - v z) := by ring
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hle ?_
  simpa only [mul_zero] using tendsto_const_nhds.mul hconv

/-- **Step 1 subtracted variational inequality (`\eqref{eq:weaktimes}`)**: combining
`\eqref{E4t}` on smooth approximants `(η_k, v_k)` from Assumption 2.4 with `\eqref{E5t}` gives
the parabolic subtracted variational inequality on the `W^{1,r₁} × (W^{1,γ₁} ∩ W^{2,1}_{r'})`
neighborhood of `(m, u)`. -/
theorem evol_subtracted_var_ineq {d : ℕ} {P : EvolutionaryProblem d} {r γ r₁ γ₁ : ℝ}
    {m u m_t u_t η v : Euc d × ℝ → ℝ}
    (h1 : Assump2_1 r γ r₁ γ₁) (h2 : EvolAssump2_2 P m)
    (h4 : EvolAssump24 P r γ r₁ γ₁ m u) (h12 : EvolAssump212 P r γ m u)
    (hstrong : IsEvolutionaryStrongSol P r₁ γ₁ m u) (hw : IsEvolutionaryWeakSol P r γ m_t u_t)
    (hη : MemCylinderW1p P.T (ENNReal.ofReal r₁) η)
    (hv : MemCylinderW1p P.T (ENNReal.ofReal γ₁) v)
    (hv2 : MemCylinderParabolicW21p P.T (ENNReal.ofReal (Real.conjExponent r)) v)
    (hcη : ∃ cη > 0, ∀ᵐ q ∂cylinderMeasure d P.T, cη ≤ η q)
    (hη0 : HasInitialTrace P.T η P.m₀) (hvT : HasTerminalTrace P.T v P.uT)
    (hnear : evolW1pNorm d P.T (ENNReal.ofReal r₁) (fun q ↦ m q - η q) +
        evolW1pNorm d P.T (ENNReal.ofReal γ₁) (fun q ↦ u q - v q) ≤ Classical.choose h4) :
    0 ≤ ∫ q in cylinderSet d P.T,
      ((η q - m_t q) * ((cylWeakTimeDeriv P.T v q - cylWeakTimeDeriv P.T u q) +
          P.a q.1 * (cylWeakLaplacian P.T v q - cylWeakLaplacian P.T u q) -
          (P.H q.1 (cylWeakGrad P.T v q) (η q) -
            P.H q.1 (cylWeakGrad P.T u q) (m q))) +
       (v q - u_t q) * (cylWeakTimeDeriv P.T η q - cylWeakTimeDeriv P.T m q) +
       ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
         cylWeakGrad P.T (fun p ↦ P.a p.1 * (η p - m p)) q +
           (η q • P.toStationary.gradP q.1 (cylWeakGrad P.T v q) (η q) -
             m q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q))⟫_ℝ) := by
  have hr_conj := holderConjugate_conjExponent h1.1.1
  have hγ_conj := holderConjugate_conjExponent h1.2.1
  have hr'1 : 1 < Real.conjExponent r := one_lt_conjExponent h1.1.1
  have hγ'1 : 1 < Real.conjExponent γ := one_lt_conjExponent h1.2.1
  have hγ'_r : Real.conjExponent γ < r := stat_conj_gamma_lt_r h1.1.1 h1.2.1 h12.1.1
  have hr_le_r1 : ENNReal.ofReal r ≤ ENNReal.ofReal r₁ := ENNReal.ofReal_le_ofReal h1.1.2
  have hγ_le_γ1 : ENNReal.ofReal γ ≤ ENNReal.ofReal γ₁ := ENNReal.ofReal_le_ofReal h1.2.2
  have hγ'_r1 : ENNReal.ofReal (Real.conjExponent γ) ≤ ENNReal.ofReal r₁ :=
    ENNReal.ofReal_le_ofReal (hγ'_r.le.trans h1.1.2)
  have hr1 : 1 ≤ ENNReal.ofReal r₁ := ENNReal.one_le_ofReal.mpr (by linarith [h1.1.1, h1.1.2])
  have hr'_1 : 1 ≤ ENNReal.ofReal (Real.conjExponent r) := ENNReal.one_le_ofReal.mpr hr'1.le
  obtain ⟨hH_mem, hηgp_mem, ηk, vk, hsmooth_k, hconv_η, hconv_v, hconv_v2, hconv_H, hconv_mgp⟩ :=
    (Classical.choose_spec h4).2 η v hη hv hnear hcη hη0 hvT
  have hconv_v2' := hconv_v2 hv2
  have hηk_memE : ∀ k q, ηk k q ∈ P.E.set := fun k q ↦ by
    cases hE : P.E with
    | pos => exact (hsmooth_k k).2.1 q
    | nonneg => exact ((hsmooth_k k).2.1 q).le
  have hη_r1_zero : Tendsto (fun k ↦ (eLpNorm (fun q ↦ ηk k q - η q)
      (ENNReal.ofReal r₁) (cylinderMeasure d P.T)).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ by
      dsimp only [evolW1pNorm, evolSpaceW1pNorm]
      linarith [ENNReal.toReal_nonneg (a := eLpNorm (cylWeakGrad P.T (fun q ↦ ηk k q - η q))
        (ENNReal.ofReal r₁) (cylinderMeasure d P.T)),
        ENNReal.toReal_nonneg (a := eLpNorm (cylWeakTimeDeriv P.T (fun q ↦ ηk k q - η q))
          (ENNReal.ofReal r₁) (cylinderMeasure d P.T))]) hconv_η
  have hηk_td_zero : Tendsto (fun k ↦ (eLpNorm (fun q ↦ cylTimeDeriv (ηk k) q -
      cylWeakTimeDeriv P.T η q) (ENNReal.ofReal r₁) (cylinderMeasure d P.T)).toReal) atTop
      (𝓝 0) := by
    have hcongr : ∀ k, eLpNorm (fun q ↦ cylTimeDeriv (ηk k) q - cylWeakTimeDeriv P.T η q)
        (ENNReal.ofReal r₁) (cylinderMeasure d P.T) =
        eLpNorm (cylWeakTimeDeriv P.T (fun q ↦ ηk k q - η q)) (ENNReal.ofReal r₁)
          (cylinderMeasure d P.T) := fun k ↦ by
      refine eLpNorm_congr_ae ?_
      have h1_cd : IsCylinderContDiff P.T 1 (ηk k) :=
        (hsmooth_k k).1.of_le (WithTop.coe_le_coe.mpr le_top)
      filter_upwards [cylWeakTimeDeriv_sub_ae_eq P.hT
          (h1_cd.memCylinderW1p P.hT (ENNReal.ofReal r₁)) hη,
        isCylinderContDiff_cylWeakTimeDeriv_ae_eq P.hT h1_cd] with q hq1 hq2
      rw [hq1, hq2]
    simp_rw [hcongr]
    exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ by
      dsimp only [evolW1pNorm]
      exact le_add_of_nonneg_left (evolSpaceW1pNorm_nonneg d P.T _ _)) hconv_η
  have hvk_r1_zero : Tendsto (fun k ↦ (eLpNorm (fun q ↦ vk k q - v q)
      (ENNReal.ofReal γ₁) (cylinderMeasure d P.T)).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ by
      dsimp only [evolW1pNorm, evolSpaceW1pNorm]
      linarith [ENNReal.toReal_nonneg (a := eLpNorm (cylWeakGrad P.T (fun q ↦ vk k q - v q))
        (ENNReal.ofReal γ₁) (cylinderMeasure d P.T)),
        ENNReal.toReal_nonneg (a := eLpNorm (cylWeakTimeDeriv P.T (fun q ↦ vk k q - v q))
          (ENNReal.ofReal γ₁) (cylinderMeasure d P.T))]) hconv_v
  have hvk_grad_zero : Tendsto (fun k ↦ (eLpNorm (fun q ↦ cylGrad (vk k) q -
      cylWeakGrad P.T v q) (ENNReal.ofReal γ₁) (cylinderMeasure d P.T)).toReal) atTop (𝓝 0) := by
    have hcongr : ∀ k, eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad P.T v q)
        (ENNReal.ofReal γ₁) (cylinderMeasure d P.T) =
        eLpNorm (cylWeakGrad P.T (fun q ↦ vk k q - v q)) (ENNReal.ofReal γ₁)
          (cylinderMeasure d P.T) := fun k ↦ by
      refine eLpNorm_congr_ae ?_
      have h1_cd : IsCylinderContDiff P.T 1 (vk k) :=
        (hsmooth_k k).2.2.1.of_le (WithTop.coe_le_coe.mpr le_top)
      filter_upwards [cylWeakGrad_sub_ae_eq P.hT (h1_cd.memCylinderSpaceW1p (ENNReal.ofReal γ₁))
        hv.memCylinderSpaceW1p, isCylinderContDiff_cylWeakGrad_ae_eq P.hT h1_cd] with q hq1 hq2
      rw [hq1, hq2]
    simp_rw [hcongr]
    exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ by
      dsimp only [evolW1pNorm, evolSpaceW1pNorm]
      linarith [ENNReal.toReal_nonneg (a := eLpNorm (fun q ↦ vk k q - v q)
          (ENNReal.ofReal γ₁) (cylinderMeasure d P.T)),
        ENNReal.toReal_nonneg (a := eLpNorm (cylWeakTimeDeriv P.T (fun q ↦ vk k q - v q))
          (ENNReal.ofReal γ₁) (cylinderMeasure d P.T))]) hconv_v
  have hvk_td_zero : Tendsto (fun k ↦ (eLpNorm (fun q ↦ cylTimeDeriv (vk k) q -
      cylWeakTimeDeriv P.T v q) (ENNReal.ofReal (Real.conjExponent r))
      (cylinderMeasure d P.T)).toReal) atTop (𝓝 0) := by
    have hcongr : ∀ k, eLpNorm (fun q ↦ cylTimeDeriv (vk k) q - cylWeakTimeDeriv P.T v q)
        (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T) =
        eLpNorm (cylWeakTimeDeriv P.T (fun q ↦ vk k q - v q))
          (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T) := fun k ↦ by
      refine eLpNorm_congr_ae ?_
      have h1_cd : IsCylinderContDiff P.T 1 (vk k) :=
        (hsmooth_k k).2.2.1.of_le (WithTop.coe_le_coe.mpr le_top)
      filter_upwards [cylWeakTimeDeriv_sub_ae_eq P.hT
          (h1_cd.memCylinderW1p P.hT (ENNReal.ofReal (Real.conjExponent r))) hv2.1,
        isCylinderContDiff_cylWeakTimeDeriv_ae_eq P.hT h1_cd] with q hq1 hq2
      rw [hq1, hq2]
    simp_rw [hcongr]
    exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ by
      dsimp only [evolParabolicW21pNorm, evolW1pNorm]
      linarith [evolSpaceW1pNorm_nonneg d P.T (ENNReal.ofReal (Real.conjExponent r))
          (fun q ↦ vk k q - v q),
        ENNReal.toReal_nonneg (a := eLpNorm (cylWeakHessian P.T (fun q ↦ vk k q - v q))
          (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T))]) hconv_v2'
  have h_aηk_zero : Tendsto (fun k ↦ (eLpNorm (fun q ↦
      cylGrad (fun p ↦ P.a p.1 * ηk k p) q - cylWeakGrad P.T (fun p ↦ P.a p.1 * η p) q)
      (ENNReal.ofReal r₁) (cylinderMeasure d P.T)).toReal) atTop (𝓝 0) := by
    have haη_w1p : ∀ k, MemCylinderSpaceW1p P.T (ENNReal.ofReal r₁)
        (fun q ↦ P.a q.1 * (ηk k q - η q)) := fun k ↦
      memCylinderSpaceW1p_mul_periodic P.hT hr1 P.ha
        ((((hsmooth_k k).1.of_le (WithTop.coe_le_coe.mpr le_top)).memCylinderSpaceW1p
          (ENNReal.ofReal r₁)).sub hη.memCylinderSpaceW1p)
    have hcongr : ∀ k, eLpNorm (fun q ↦ cylGrad (fun p ↦ P.a p.1 * ηk k p) q -
        cylWeakGrad P.T (fun p ↦ P.a p.1 * η p) q) (ENNReal.ofReal r₁) (cylinderMeasure d P.T) =
        eLpNorm (cylWeakGrad P.T (fun q ↦ P.a q.1 * (ηk k q - η q))) (ENNReal.ofReal r₁)
          (cylinderMeasure d P.T) := fun k ↦ by
      refine eLpNorm_congr_ae ?_
      have hηk2 : IsCylinderContDiff P.T 2 (ηk k) :=
        (hsmooth_k k).1.of_le (WithTop.coe_le_coe.mpr le_top)
      have haηk1 : IsCylinderContDiff P.T 1 (fun p ↦ P.a p.1 * ηk k p) :=
        (isCylinderContDiff_mul_a_eta P hηk2).of_le (by simp)
      have haηk_w := memCylinderSpaceW1p_mul_periodic P.hT hr1 P.ha
        (((hsmooth_k k).1.of_le (WithTop.coe_le_coe.mpr le_top)).memCylinderSpaceW1p
          (ENNReal.ofReal r₁))
      have haη_w := memCylinderSpaceW1p_mul_periodic P.hT hr1 P.ha hη.memCylinderSpaceW1p
      have hmul_sub : (fun q ↦ P.a q.1 * (ηk k q - η q)) =
          fun q ↦ P.a q.1 * ηk k q - P.a q.1 * η q := by funext q; ring
      filter_upwards [isCylinderContDiff_cylWeakGrad_ae_eq P.hT haηk1,
        cylWeakGrad_sub_ae_eq P.hT haηk_w haη_w] with q hq1 hq2
      rw [← hq1, ← hq2, ← hmul_sub]
    simp_rw [hcongr]
    exact tendsto_cylWeakGrad_periodic_mul P.hT hr1 P.ha (fun k ↦
      (((hsmooth_k k).1.of_le (WithTop.coe_le_coe.mpr le_top)).memCylinderSpaceW1p
        (ENNReal.ofReal r₁)).sub hη.memCylinderSpaceW1p) hconv_η
  have hm_t_Lr := hw.1
  have hu_t_W1γ := hw.2.1
  have hη_Lr : MemLp η (ENNReal.ofReal r) (cylinderMeasure d P.T) :=
    hη.memLp.mono_exponent hr_le_r1
  have hv_Lγ : MemLp v (ENNReal.ofReal γ) (cylinderMeasure d P.T) :=
    hv.memLp.mono_exponent hγ_le_γ1
  have hDv_Lγ : MemLp (cylWeakGrad P.T v) (ENNReal.ofReal γ) (cylinderMeasure d P.T) :=
    (hv.memCylinderSpaceW1p.memLp_grad P.hT).mono_exponent hγ_le_γ1
  have hf_ηmt_k : ∀ k, MemLp (fun q ↦ ηk k q - m_t q) (ENNReal.ofReal r) (cylinderMeasure d P.T) :=
    fun k ↦ ((hsmooth_k k).1.memLp _).sub hm_t_Lr
  have hf_ηmt_0 : MemLp (fun q ↦ η q - m_t q) (ENNReal.ofReal r) (cylinderMeasure d P.T) :=
    hη_Lr.sub hm_t_Lr
  have hdf_ηmt : Tendsto (fun k ↦ (eLpNorm (fun q ↦ (ηk k q - m_t q) - (η q - m_t q))
      (ENNReal.ofReal r) (cylinderMeasure d P.T)).toReal) atTop (𝓝 0) := by
    have heq : ∀ k, (fun q ↦ (ηk k q - m_t q) - (η q - m_t q)) = fun q ↦ ηk k q - η q :=
      fun k ↦ by funext q; ring
    simp_rw [heq]
    exact tendsto_eLpNorm_toReal_mono_cyl P.hT hr_le_r1 (fun k ↦
      ((hsmooth_k k).1.memLp _).sub hη.memLp) hη_r1_zero
  have hf_vut_k : ∀ k, MemLp (fun q ↦ vk k q - u_t q) (ENNReal.ofReal γ) (cylinderMeasure d P.T) :=
    fun k ↦ ((hsmooth_k k).2.2.1.memLp _).sub hu_t_W1γ.1
  have hf_vut_0 : MemLp (fun q ↦ v q - u_t q) (ENNReal.ofReal γ) (cylinderMeasure d P.T) :=
    hv_Lγ.sub hu_t_W1γ.1
  have hdf_vut : Tendsto (fun k ↦ (eLpNorm (fun q ↦ (vk k q - u_t q) - (v q - u_t q))
      (ENNReal.ofReal γ) (cylinderMeasure d P.T)).toReal) atTop (𝓝 0) := by
    have heq : ∀ k, (fun q ↦ (vk k q - u_t q) - (v q - u_t q)) = fun q ↦ vk k q - v q :=
      fun k ↦ by funext q; ring
    simp_rw [heq]
    exact tendsto_eLpNorm_toReal_mono_cyl P.hT hγ_le_γ1 (fun k ↦
      ((hsmooth_k k).2.2.1.memLp _).sub hv.memLp) hvk_r1_zero
  have hf_Dvut_k : ∀ k, MemLp (fun q ↦ cylGrad (vk k) q - cylWeakGrad P.T u_t q)
      (ENNReal.ofReal γ) (cylinderMeasure d P.T) := fun k ↦
    ((hsmooth_k k).2.2.1.grad_of_top.memLp _).sub (hu_t_W1γ.memLp_grad P.hT)
  have hf_Dvut_0 : MemLp (fun q ↦ cylWeakGrad P.T v q - cylWeakGrad P.T u_t q)
      (ENNReal.ofReal γ) (cylinderMeasure d P.T) :=
    hDv_Lγ.sub (hu_t_W1γ.memLp_grad P.hT)
  have hdf_Dvut : Tendsto (fun k ↦ (eLpNorm (fun q ↦
      (cylGrad (vk k) q - cylWeakGrad P.T u_t q) - (cylWeakGrad P.T v q - cylWeakGrad P.T u_t q))
      (ENNReal.ofReal γ) (cylinderMeasure d P.T)).toReal) atTop (𝓝 0) := by
    have heq : ∀ k, (fun q ↦ (cylGrad (vk k) q - cylWeakGrad P.T u_t q) -
        (cylWeakGrad P.T v q - cylWeakGrad P.T u_t q)) =
        fun q ↦ cylGrad (vk k) q - cylWeakGrad P.T v q := fun k ↦ by funext q; simp
    simp_rw [heq]
    exact tendsto_eLpNorm_toReal_mono_cyl P.hT hγ_le_γ1 (fun k ↦
      ((hsmooth_k k).2.2.1.grad_of_top.memLp _).sub (hv.memCylinderSpaceW1p.memLp_grad P.hT))
      hvk_grad_zero
  have hL1_ok : Tendsto (fun k ↦ ∫ q in cylinderSet d P.T,
      (ηk k q - m_t q) * cylTimeDeriv (vk k) q) atTop
      (𝓝 (∫ q in cylinderSet d P.T, (η q - m_t q) * cylWeakTimeDeriv P.T v q)) :=
    tendsto_integral_diff_bilin_cyl (ContinuousLinearMap.mul ℝ ℝ) hr_conj
      hf_ηmt_0 hf_ηmt_k (hv2.1.memLp_timeDeriv P.hT)
      (fun k ↦ (hsmooth_k k).2.2.1.timeDeriv_of_top.memLp _) hdf_ηmt hvk_td_zero
  have ha0 : IsPeriodicContDiff 0 P.a := P.ha.of_le bot_le
  have hL2_ok : Tendsto (fun k ↦ ∫ q in cylinderSet d P.T,
      (ηk k q - m_t q) * (P.a q.1 * cylLaplacian (vk k) q)) atTop
      (𝓝 (∫ q in cylinderSet d P.T, (η q - m_t q) * (P.a q.1 * cylWeakLaplacian P.T v q))) :=
    tendsto_integral_diff_bilin_cyl (ContinuousLinearMap.mul ℝ ℝ) hr_conj
      hf_ηmt_0 hf_ηmt_k (memLp_periodic_mul_cyl ha0 (hv2.2.memLp_laplacian P.hT))
      (fun k ↦ memLp_periodic_mul_cyl ha0 ((hsmooth_k k).2.2.1.laplacian_of_top.memLp _))
      hdf_ηmt (tendsto_cylLaplacian_sub_toReal P.hT P.ha hv2.2
        (fun k ↦ (hsmooth_k k).2.2.1.of_le (WithTop.coe_le_coe.mpr le_top)) hconv_v2')
  have hH_k_mem : ∀ k, MemLp (fun q ↦ P.H q.1 (cylGrad (vk k) q) (ηk k q))
      (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T) := fun k ↦
    (isCylinderContDiff_comp_H P ((hsmooth_k k).1.of_le (WithTop.coe_le_coe.mpr le_top))
      (hηk_memE k) ((hsmooth_k k).2.2.1.of_le (WithTop.coe_le_coe.mpr le_top))).memLp _
  have hH_zero : Tendsto (fun k ↦ (eLpNorm (fun q ↦ P.H q.1 (cylGrad (vk k) q) (ηk k q) -
      P.H q.1 (cylWeakGrad P.T v q) (η q)) (ENNReal.ofReal (Real.conjExponent r))
      (cylinderMeasure d P.T)).toReal) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv_H
    simpa only [Function.comp_def, ENNReal.toReal_zero] using ht
  have hL3_ok : Tendsto (fun k ↦ ∫ q in cylinderSet d P.T,
      (ηk k q - m_t q) * P.H q.1 (cylGrad (vk k) q) (ηk k q)) atTop
      (𝓝 (∫ q in cylinderSet d P.T, (η q - m_t q) * P.H q.1 (cylWeakGrad P.T v q) (η q))) :=
    tendsto_integral_diff_bilin_cyl (ContinuousLinearMap.mul ℝ ℝ) hr_conj
      hf_ηmt_0 hf_ηmt_k hH_mem hH_k_mem hdf_ηmt hH_zero
  have hL4_ok : Tendsto (fun k ↦ ∫ q in cylinderSet d P.T,
      (vk k q - u_t q) * cylTimeDeriv (ηk k) q) atTop
      (𝓝 (∫ q in cylinderSet d P.T, (v q - u_t q) * cylWeakTimeDeriv P.T η q)) :=
    tendsto_integral_diff_bilin_cyl (ContinuousLinearMap.mul ℝ ℝ) hγ_conj
      hf_vut_0 hf_vut_k ((hη.memLp_timeDeriv P.hT).mono_exponent hγ'_r1)
      (fun k ↦ ((hsmooth_k k).1.timeDeriv_of_top.memLp _).mono_exponent hγ'_r1) hdf_vut
      (tendsto_eLpNorm_toReal_mono_cyl P.hT hγ'_r1 (fun k ↦
        ((hsmooth_k k).1.timeDeriv_of_top.memLp _).sub (hη.memLp_timeDeriv P.hT)) hηk_td_zero)
  have haη_w1p := memCylinderSpaceW1p_mul_periodic P.hT hr1 P.ha hη.memCylinderSpaceW1p
  have haηk_grad_mem : ∀ k, MemLp (cylGrad (fun p ↦ P.a p.1 * ηk k p))
      (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T) := fun k ↦
    ((isCylinderContDiff_mul_a_eta P
      ((hsmooth_k k).1.of_le (WithTop.coe_le_coe.mpr le_top))).grad (m := 1)).memLp _
  have hL5_ok : Tendsto (fun k ↦ ∫ q in cylinderSet d P.T,
      ⟪cylGrad (vk k) q - cylWeakGrad P.T u_t q,
        cylGrad (fun p ↦ P.a p.1 * ηk k p) q⟫_ℝ) atTop
      (𝓝 (∫ q in cylinderSet d P.T, ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
        cylWeakGrad P.T (fun p ↦ P.a p.1 * η p) q⟫_ℝ)) :=
    tendsto_integral_diff_bilin_cyl (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) hγ_conj
      hf_Dvut_0 hf_Dvut_k ((haη_w1p.memLp_grad P.hT).mono_exponent hγ'_r1) haηk_grad_mem
      hdf_Dvut (tendsto_eLpNorm_toReal_mono_cyl P.hT hγ'_r1 (fun k ↦
        (((isCylinderContDiff_mul_a_eta P
          ((hsmooth_k k).1.of_le (WithTop.coe_le_coe.mpr le_top))).grad (m := 1)).memLp _).sub
          (haη_w1p.memLp_grad P.hT)) h_aηk_zero)
  have hmgp_k_mem : ∀ k, MemLp
      (fun q ↦ ηk k q • P.toStationary.gradP q.1 (cylGrad (vk k) q) (ηk k q))
      (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T) := fun k ↦
    (isCylinderContDiff_comp_mul_gradP P
      ((hsmooth_k k).1.of_le (WithTop.coe_le_coe.mpr le_top)) (hηk_memE k)
      ((hsmooth_k k).2.2.1.of_le (WithTop.coe_le_coe.mpr le_top))).memLp _
  have hmgp_zero : Tendsto (fun k ↦ (eLpNorm (fun q ↦
      ηk k q • P.toStationary.gradP q.1 (cylGrad (vk k) q) (ηk k q) -
        η q • P.toStationary.gradP q.1 (cylWeakGrad P.T v q) (η q))
      (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T)).toReal) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv_mgp
    simpa only [Function.comp_def, ENNReal.toReal_zero] using ht
  have hL6_ok : Tendsto (fun k ↦ ∫ q in cylinderSet d P.T,
      ⟪cylGrad (vk k) q - cylWeakGrad P.T u_t q,
        ηk k q • P.toStationary.gradP q.1 (cylGrad (vk k) q) (ηk k q)⟫_ℝ) atTop
      (𝓝 (∫ q in cylinderSet d P.T, ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
        η q • P.toStationary.gradP q.1 (cylWeakGrad P.T v q) (η q)⟫_ℝ)) :=
    tendsto_integral_diff_bilin_cyl (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) hγ_conj
      hf_Dvut_0 hf_Dvut_k hηgp_mem hmgp_k_mem hdf_Dvut hmgp_zero
  have h_sum_lim := ((((hL1_ok.add hL2_ok).sub hL3_ok).add hL4_ok).add hL5_ok).add hL6_ok
  have h_wk_k : ∀ k, (∫ q in cylinderSet d P.T, (ηk k q - m_t q) * cylTimeDeriv (vk k) q) +
      (∫ q in cylinderSet d P.T, (ηk k q - m_t q) * (P.a q.1 * cylLaplacian (vk k) q)) -
      (∫ q in cylinderSet d P.T, (ηk k q - m_t q) * P.H q.1 (cylGrad (vk k) q) (ηk k q)) +
      (∫ q in cylinderSet d P.T, (vk k q - u_t q) * cylTimeDeriv (ηk k) q) +
      (∫ q in cylinderSet d P.T, ⟪cylGrad (vk k) q - cylWeakGrad P.T u_t q,
        cylGrad (fun p ↦ P.a p.1 * ηk k p) q⟫_ℝ) +
      (∫ q in cylinderSet d P.T, ⟪cylGrad (vk k) q - cylWeakGrad P.T u_t q,
        ηk k q • P.toStationary.gradP q.1 (cylGrad (vk k) q) (ηk k q)⟫_ℝ) ≥ 0 := fun k ↦ by
    have hk_in := evol_weak_ineq_smooth h1.1.1 h1.2.1 hw (hsmooth_k k).1 (hηk_memE k)
      (hsmooth_k k).2.2.2.1 (hsmooth_k k).2.2.1 (hsmooth_k k).2.2.2.2
    have h1 : Integrable (fun q ↦ (ηk k q - m_t q) * cylTimeDeriv (vk k) q)
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hr_conj
        (hf_ηmt_k k) ((hsmooth_k k).2.2.1.timeDeriv_of_top.memLp _)
    have h2' : Integrable (fun q ↦ (ηk k q - m_t q) * (P.a q.1 * cylLaplacian (vk k) q))
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hr_conj
        (hf_ηmt_k k) (memLp_periodic_mul_cyl ha0 ((hsmooth_k k).2.2.1.laplacian_of_top.memLp _))
    have h3' : Integrable (fun q ↦ (ηk k q - m_t q) * P.H q.1 (cylGrad (vk k) q) (ηk k q))
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hr_conj (hf_ηmt_k k) (hH_k_mem k)
    have h4' : Integrable (fun q ↦ (vk k q - u_t q) * cylTimeDeriv (ηk k) q)
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hγ_conj
        (hf_vut_k k) (((hsmooth_k k).1.timeDeriv_of_top.memLp _).mono_exponent hγ'_r1)
    have h5' : Integrable (fun q ↦ ⟪cylGrad (vk k) q - cylWeakGrad P.T u_t q,
        cylGrad (fun p ↦ P.a p.1 * ηk k p) q⟫_ℝ) (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) hγ_conj
        (hf_Dvut_k k) (haηk_grad_mem k)
    have h6' : Integrable (fun q ↦ ⟪cylGrad (vk k) q - cylWeakGrad P.T u_t q,
        ηk k q • P.toStationary.gradP q.1 (cylGrad (vk k) q) (ηk k q)⟫_ℝ)
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) hγ_conj
        (hf_Dvut_k k) (hmgp_k_mem k)
    have h12 : Integrable (fun q ↦ (ηk k q - m_t q) * cylTimeDeriv (vk k) q +
        (ηk k q - m_t q) * (P.a q.1 * cylLaplacian (vk k) q)) (cylinderMeasure d P.T) :=
      h1.add h2'
    have h123 : Integrable (fun q ↦ ((ηk k q - m_t q) * cylTimeDeriv (vk k) q +
        (ηk k q - m_t q) * (P.a q.1 * cylLaplacian (vk k) q)) -
        (ηk k q - m_t q) * P.H q.1 (cylGrad (vk k) q) (ηk k q)) (cylinderMeasure d P.T) :=
      h12.sub h3'
    have h1234 : Integrable (fun q ↦ (((ηk k q - m_t q) * cylTimeDeriv (vk k) q +
        (ηk k q - m_t q) * (P.a q.1 * cylLaplacian (vk k) q)) -
        (ηk k q - m_t q) * P.H q.1 (cylGrad (vk k) q) (ηk k q)) +
        (vk k q - u_t q) * cylTimeDeriv (ηk k) q) (cylinderMeasure d P.T) :=
      h123.add h4'
    have h12345 : Integrable (fun q ↦ ((((ηk k q - m_t q) * cylTimeDeriv (vk k) q +
        (ηk k q - m_t q) * (P.a q.1 * cylLaplacian (vk k) q)) -
        (ηk k q - m_t q) * P.H q.1 (cylGrad (vk k) q) (ηk k q)) +
        (vk k q - u_t q) * cylTimeDeriv (ηk k) q) +
        ⟪cylGrad (vk k) q - cylWeakGrad P.T u_t q, cylGrad (fun p ↦ P.a p.1 * ηk k p) q⟫_ℝ)
        (cylinderMeasure d P.T) :=
      h1234.add h5'
    simp only [setIntegral_cylinderSet_eq_cylinder] at hk_in ⊢
    rw [← integral_add h1 h2', ← integral_sub h12 h3', ← integral_add h123 h4',
      ← integral_add h1234 h5', ← integral_add h12345 h6']
    refine hk_in.trans_eq (integral_congr_ae (ae_of_all _ fun q ↦ ?_))
    simp only [inner_add_right]; ring
  have hlim_ge : 0 ≤ (∫ q in cylinderSet d P.T, (η q - m_t q) * cylWeakTimeDeriv P.T v q) +
      (∫ q in cylinderSet d P.T, (η q - m_t q) * (P.a q.1 * cylWeakLaplacian P.T v q)) -
      (∫ q in cylinderSet d P.T, (η q - m_t q) * P.H q.1 (cylWeakGrad P.T v q) (η q)) +
      (∫ q in cylinderSet d P.T, (v q - u_t q) * cylWeakTimeDeriv P.T η q) +
      (∫ q in cylinderSet d P.T, ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
        cylWeakGrad P.T (fun p ↦ P.a p.1 * η p) q⟫_ℝ) +
      (∫ q in cylinderSet d P.T, ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
        η q • P.toStationary.gradP q.1 (cylWeakGrad P.T v q) (η q)⟫_ℝ) :=
    ge_of_tendsto h_sum_lim (Eventually.of_forall h_wk_k)
  have hst := evol_strong_eq_extended h1 h2 h4 h12 hstrong hw hη hv
  have h_lim_combine :
      (∫ q in cylinderSet d P.T, (η q - m_t q) * cylWeakTimeDeriv P.T v q) +
        (∫ q in cylinderSet d P.T, (η q - m_t q) * (P.a q.1 * cylWeakLaplacian P.T v q)) -
        (∫ q in cylinderSet d P.T, (η q - m_t q) * P.H q.1 (cylWeakGrad P.T v q) (η q)) +
        (∫ q in cylinderSet d P.T, (v q - u_t q) * cylWeakTimeDeriv P.T η q) +
        (∫ q in cylinderSet d P.T, ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
          cylWeakGrad P.T (fun p ↦ P.a p.1 * η p) q⟫_ℝ) +
        (∫ q in cylinderSet d P.T, ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
          η q • P.toStationary.gradP q.1 (cylWeakGrad P.T v q) (η q)⟫_ℝ) =
      ∫ q in cylinderSet d P.T,
        ((η q - m_t q) * (cylWeakTimeDeriv P.T v q + P.a q.1 * cylWeakLaplacian P.T v q -
            P.H q.1 (cylWeakGrad P.T v q) (η q)) +
         (v q - u_t q) * cylWeakTimeDeriv P.T η q +
         ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
           cylWeakGrad P.T (fun p ↦ P.a p.1 * η p) q +
             η q • P.toStationary.gradP q.1 (cylWeakGrad P.T v q) (η q)⟫_ℝ) := by
    have j1 : Integrable (fun q ↦ (η q - m_t q) * cylWeakTimeDeriv P.T v q)
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hr_conj hf_ηmt_0
        (hv2.1.memLp_timeDeriv P.hT)
    have j2 : Integrable (fun q ↦ (η q - m_t q) * (P.a q.1 * cylWeakLaplacian P.T v q))
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hr_conj hf_ηmt_0
        (memLp_periodic_mul_cyl ha0 (hv2.2.memLp_laplacian P.hT))
    have j3 : Integrable (fun q ↦ (η q - m_t q) * P.H q.1 (cylWeakGrad P.T v q) (η q))
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hr_conj hf_ηmt_0 hH_mem
    have j4 : Integrable (fun q ↦ (v q - u_t q) * cylWeakTimeDeriv P.T η q)
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hγ_conj hf_vut_0
        ((hη.memLp_timeDeriv P.hT).mono_exponent hγ'_r1)
    have j5 : Integrable (fun q ↦ ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
        cylWeakGrad P.T (fun p ↦ P.a p.1 * η p) q⟫_ℝ) (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) hγ_conj hf_Dvut_0
        ((haη_w1p.memLp_grad P.hT).mono_exponent hγ'_r1)
    have j6 : Integrable (fun q ↦ ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
        η q • P.toStationary.gradP q.1 (cylWeakGrad P.T v q) (η q)⟫_ℝ)
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) hγ_conj
        hf_Dvut_0 hηgp_mem
    have j12 : Integrable (fun q ↦ (η q - m_t q) * cylWeakTimeDeriv P.T v q +
        (η q - m_t q) * (P.a q.1 * cylWeakLaplacian P.T v q)) (cylinderMeasure d P.T) := j1.add j2
    have j123 : Integrable (fun q ↦ ((η q - m_t q) * cylWeakTimeDeriv P.T v q +
        (η q - m_t q) * (P.a q.1 * cylWeakLaplacian P.T v q)) -
        (η q - m_t q) * P.H q.1 (cylWeakGrad P.T v q) (η q)) (cylinderMeasure d P.T) :=
      j12.sub j3
    have j1234 : Integrable (fun q ↦ (((η q - m_t q) * cylWeakTimeDeriv P.T v q +
        (η q - m_t q) * (P.a q.1 * cylWeakLaplacian P.T v q)) -
        (η q - m_t q) * P.H q.1 (cylWeakGrad P.T v q) (η q)) +
        (v q - u_t q) * cylWeakTimeDeriv P.T η q) (cylinderMeasure d P.T) :=
      j123.add j4
    have j12345 : Integrable (fun q ↦ ((((η q - m_t q) * cylWeakTimeDeriv P.T v q +
        (η q - m_t q) * (P.a q.1 * cylWeakLaplacian P.T v q)) -
        (η q - m_t q) * P.H q.1 (cylWeakGrad P.T v q) (η q)) +
        (v q - u_t q) * cylWeakTimeDeriv P.T η q) +
        ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
          cylWeakGrad P.T (fun p ↦ P.a p.1 * η p) q⟫_ℝ) (cylinderMeasure d P.T) :=
      j1234.add j5
    simp only [setIntegral_cylinderSet_eq_cylinder]
    rw [← integral_add j1 j2, ← integral_sub j12 j3, ← integral_add j123 j4,
      ← integral_add j1234 j5, ← integral_add j12345 j6]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    simp only [inner_add_right]; ring
  rw [h_lim_combine] at hlim_ge
  obtain ⟨hpar_u, _⟩ := evolutionary_strongSol_memParabolicW21p h1 h2 h4 h12 hstrong
  obtain ⟨ε₀, hε₀, h4spec⟩ := h4
  have hnorm0 : evolW1pNorm d P.T (ENNReal.ofReal r₁) (fun q ↦ m q - m q) +
      evolW1pNorm d P.T (ENNReal.ofReal γ₁) (fun q ↦ u q - u q) ≤ ε₀ := by
    rw [evolW1pNorm_sub_self_eq_zero P.hT, evolW1pNorm_sub_self_eq_zero P.hT, add_zero]
    exact hε₀.le
  obtain ⟨hHu_mem, hmgp_u_mem, _⟩ := h4spec m u hstrong.1 hstrong.2.1 hnorm0 h2
    hstrong.2.2.2.2.2.1 hstrong.2.2.2.2.2.2.1
  have ham_u_w1p : MemCylinderSpaceW1p P.T (ENNReal.ofReal r₁) (fun q ↦ P.a q.1 * m q) :=
    memCylinderSpaceW1p_mul_periodic P.hT hr1 P.ha hstrong.1.memCylinderSpaceW1p
  have int_lim : Integrable (fun q ↦
      ((η q - m_t q) * (cylWeakTimeDeriv P.T v q + P.a q.1 * cylWeakLaplacian P.T v q -
          P.H q.1 (cylWeakGrad P.T v q) (η q)) +
        (v q - u_t q) * cylWeakTimeDeriv P.T η q +
        ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
          cylWeakGrad P.T (fun p ↦ P.a p.1 * η p) q +
            η q • P.toStationary.gradP q.1 (cylWeakGrad P.T v q) (η q)⟫_ℝ))
      (cylinderMeasure d P.T) := by
    have j1 : Integrable (fun q ↦ (η q - m_t q) * cylWeakTimeDeriv P.T v q)
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hr_conj hf_ηmt_0
        (hv2.1.memLp_timeDeriv P.hT)
    have j2 : Integrable (fun q ↦ (η q - m_t q) * (P.a q.1 * cylWeakLaplacian P.T v q))
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hr_conj hf_ηmt_0
        (memLp_periodic_mul_cyl ha0 (hv2.2.memLp_laplacian P.hT))
    have j3 : Integrable (fun q ↦ (η q - m_t q) * P.H q.1 (cylWeakGrad P.T v q) (η q))
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hr_conj hf_ηmt_0 hH_mem
    have j4 : Integrable (fun q ↦ (v q - u_t q) * cylWeakTimeDeriv P.T η q)
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hγ_conj hf_vut_0
        ((hη.memLp_timeDeriv P.hT).mono_exponent hγ'_r1)
    have j5 : Integrable (fun q ↦ ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
        cylWeakGrad P.T (fun p ↦ P.a p.1 * η p) q +
          η q • P.toStationary.gradP q.1 (cylWeakGrad P.T v q) (η q)⟫_ℝ)
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) hγ_conj
        hf_Dvut_0 (((haη_w1p.memLp_grad P.hT).mono_exponent hγ'_r1).add hηgp_mem)
    exact ((((j1.add j2).sub j3).add j4).add j5).congr (ae_of_all _ fun q ↦ by
      simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have int_str : Integrable (fun q ↦
      ((η q - m_t q) * (cylWeakTimeDeriv P.T u q + P.a q.1 * cylWeakLaplacian P.T u q -
          P.H q.1 (cylWeakGrad P.T u q) (m q)) +
        (v q - u_t q) * cylWeakTimeDeriv P.T m q +
        ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
          cylWeakGrad P.T (fun p ↦ P.a p.1 * m p) q +
            m q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q)⟫_ℝ))
      (cylinderMeasure d P.T) := by
    have k1 : Integrable (fun q ↦ (η q - m_t q) * cylWeakTimeDeriv P.T u q)
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hr_conj hf_ηmt_0
        (hpar_u.1.memLp_timeDeriv P.hT)
    have k2 : Integrable (fun q ↦ (η q - m_t q) * (P.a q.1 * cylWeakLaplacian P.T u q))
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hr_conj hf_ηmt_0
        (memLp_periodic_mul_cyl ha0 (hpar_u.2.memLp_laplacian P.hT))
    have k3 : Integrable (fun q ↦ (η q - m_t q) * P.H q.1 (cylWeakGrad P.T u q) (m q))
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hr_conj hf_ηmt_0 hHu_mem
    have k4 : Integrable (fun q ↦ (v q - u_t q) * cylWeakTimeDeriv P.T m q)
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hγ_conj hf_vut_0
        ((hstrong.1.memLp_timeDeriv P.hT).mono_exponent hγ'_r1)
    have k5 : Integrable (fun q ↦ ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
        cylWeakGrad P.T (fun p ↦ P.a p.1 * m p) q +
          m q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q)⟫_ℝ)
        (cylinderMeasure d P.T) :=
      integrable_bilin_of_holder (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) hγ_conj
        hf_Dvut_0 (((ham_u_w1p.memLp_grad P.hT).mono_exponent hγ'_r1).add hmgp_u_mem)
    exact ((((k1.add k2).sub k3).add k4).add k5).congr (ae_of_all _ fun q ↦ by
      simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hae_grad : cylWeakGrad P.T (fun p ↦ P.a p.1 * (η p - m p)) =ᵐ[cylinderMeasure d P.T]
      fun p ↦ cylWeakGrad P.T (fun z ↦ P.a z.1 * η z) p -
        cylWeakGrad P.T (fun z ↦ P.a z.1 * m z) p := by
    have heq : (fun p ↦ P.a p.1 * (η p - m p)) =
        fun p ↦ P.a p.1 * η p - P.a p.1 * m p := by funext p; ring
    rw [heq]
    exact cylWeakGrad_sub_ae_eq P.hT haη_w1p ham_u_w1p
  simp only [setIntegral_cylinderSet_eq_cylinder] at hlim_ge hst ⊢
  have h_sub_ge : 0 ≤ (∫ q,
      ((η q - m_t q) * (cylWeakTimeDeriv P.T v q + P.a q.1 * cylWeakLaplacian P.T v q -
          P.H q.1 (cylWeakGrad P.T v q) (η q)) +
        (v q - u_t q) * cylWeakTimeDeriv P.T η q +
        ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
          cylWeakGrad P.T (fun p ↦ P.a p.1 * η p) q +
            η q • P.toStationary.gradP q.1 (cylWeakGrad P.T v q) (η q)⟫_ℝ)
        ∂cylinderMeasure d P.T) - (∫ q,
      ((η q - m_t q) * (cylWeakTimeDeriv P.T u q + P.a q.1 * cylWeakLaplacian P.T u q -
          P.H q.1 (cylWeakGrad P.T u q) (m q)) +
        (v q - u_t q) * cylWeakTimeDeriv P.T m q +
        ⟪cylWeakGrad P.T v q - cylWeakGrad P.T u_t q,
          cylWeakGrad P.T (fun p ↦ P.a p.1 * m p) q +
            m q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q)⟫_ℝ)
        ∂cylinderMeasure d P.T) := sub_nonneg.mpr (hst.symm ▸ hlim_ge)
  rw [← integral_sub int_lim int_str] at h_sub_ge
  refine h_sub_ge.trans_eq (integral_congr_ae ?_)
  filter_upwards [hae_grad] with q hq
  simp only [hq, inner_add_right, inner_sub_right]
  ring

end Step1Comparison

end Papers.arxiv_2604_00681
