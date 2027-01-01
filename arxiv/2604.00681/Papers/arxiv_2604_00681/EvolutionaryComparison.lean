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

public import Papers.arxiv_2604_00681.EvolutionaryAssumptions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Evolutionary MFG Framework, Cylindrical Calculus, and Compact Test Density

This module formalizes Problem 2 (`\label{Tproblem}`, `\eqref{TMFG}`, `\eqref{TC}`), evolutionary
strong and weak solutions (`\label{def:strongsol-T}`, `\label{Tweak}`, `\eqref{weaksol2}`),
evolutionary standing assumptions (`2.2`, `2.4`, `2.10`, `2.12`, `2.13`), weak gradients of
periodic products (`hasCylinderWeakGrad_mul_periodic`, `memCylinderSpaceW1p_mul_periodic`), and
density of `IsCylinderCompactTest` functions in `L^p(0, T; W^{1,p}(𝕋^d))` together with spatial
integration by parts for `C^1` vector fields
(`memCylinderSpaceW1p_integral_inner_eq_neg_mul_cylSpatialDiv`) for:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

See `EvolutionaryStep1.lean` for parabolic `Remark 2.5` and Step 1 variational comparison.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 2. Cylindrical Bilinear Hölder, Multiplication Weak Gradients, and `C_c^∞` Density -/

section CylindricalCalculusAndDensity

lemma integral_diff_bilin_cyl_le {d : ℕ} {T : ℝ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) {p q : ℝ} (hpq : p.HolderConjugate q)
    {f₁ f₀ : Euc d × ℝ → E₁} {g₁ g₀ : Euc d × ℝ → E₂}
    (hf₁ : MemLp f₁ (ENNReal.ofReal p) (cylinderMeasure d T))
    (hf₀ : MemLp f₀ (ENNReal.ofReal p) (cylinderMeasure d T))
    (hg₁ : MemLp g₁ (ENNReal.ofReal q) (cylinderMeasure d T))
    (hg₀ : MemLp g₀ (ENNReal.ofReal q) (cylinderMeasure d T)) :
    |(∫ z in cylinderSet d T, B (f₁ z) (g₁ z)) -
        (∫ z in cylinderSet d T, B (f₀ z) (g₀ z))| ≤
      ‖B‖ * (eLpNorm (fun z ↦ f₁ z - f₀ z) (ENNReal.ofReal p) (cylinderMeasure d T)).toReal *
        (eLpNorm g₁ (ENNReal.ofReal q) (cylinderMeasure d T)).toReal +
      ‖B‖ * (eLpNorm f₀ (ENNReal.ofReal p) (cylinderMeasure d T)).toReal *
        (eLpNorm (fun z ↦ g₁ z - g₀ z) (ENNReal.ofReal q) (cylinderMeasure d T)).toReal := by
  have h1 : Integrable (fun z ↦ B (f₁ z) (g₁ z)) (cylinderMeasure d T) :=
    integrable_bilin_of_holder B hpq hf₁ hg₁
  have h0 : Integrable (fun z ↦ B (f₀ z) (g₀ z)) (cylinderMeasure d T) :=
    integrable_bilin_of_holder B hpq hf₀ hg₀
  have hdf : MemLp (fun z ↦ f₁ z - f₀ z) (ENNReal.ofReal p) (cylinderMeasure d T) := hf₁.sub hf₀
  have hdg : MemLp (fun z ↦ g₁ z - g₀ z) (ENNReal.ofReal q) (cylinderMeasure d T) := hg₁.sub hg₀
  have hA := eLpNorm_bilin_le_of_holder B hpq hdf hg₁
  have hB := eLpNorm_bilin_le_of_holder B hpq hf₀ hdg
  have hintA : Integrable (fun z ↦ B (f₁ z - f₀ z) (g₁ z)) (cylinderMeasure d T) :=
    integrable_bilin_of_holder B hpq hdf hg₁
  have hintB : Integrable (fun z ↦ B (f₀ z) (g₁ z - g₀ z)) (cylinderMeasure d T) :=
    integrable_bilin_of_holder B hpq hf₀ hdg
  have hsplit : (fun z ↦ B (f₁ z) (g₁ z) - B (f₀ z) (g₀ z)) =
      fun z ↦ B (f₁ z - f₀ z) (g₁ z) + B (f₀ z) (g₁ z - g₀ z) := by
    funext z
    have hsub1 : B (f₁ z) (g₁ z) - B (f₀ z) (g₁ z) = B (f₁ z - f₀ z) (g₁ z) := by
      rw [map_sub, sub_apply]
    have hsub2 : B (f₀ z) (g₁ z) - B (f₀ z) (g₀ z) = B (f₀ z) (g₁ z - g₀ z) :=
      (map_sub (B (f₀ z)) (g₁ z) (g₀ z)).symm
    linarith
  simp only [setIntegral_cylinderSet_eq_cylinder]
  rw [← integral_sub h1 h0, hsplit, integral_add hintA hintB]
  have h1_eq : ∫ z, ‖B (f₁ z - f₀ z) (g₁ z)‖ ∂cylinderMeasure d T =
      (eLpNorm (fun x ↦ B (f₁ x - f₀ x) (g₁ x)) (ENNReal.ofReal 1)
        (cylinderMeasure d T)).toReal := by
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hintA.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hintA,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have h2_eq : ∫ z, ‖B (f₀ z) (g₁ z - g₀ z)‖ ∂cylinderMeasure d T =
      (eLpNorm (fun x ↦ B (f₀ x) (g₁ x - g₀ x)) (ENNReal.ofReal 1)
        (cylinderMeasure d T)).toReal := by
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hintB.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hintB,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc |∫ z, B (f₁ z - f₀ z) (g₁ z) ∂cylinderMeasure d T +
        ∫ z, B (f₀ z) (g₁ z - g₀ z) ∂cylinderMeasure d T|
      ≤ |∫ z, B (f₁ z - f₀ z) (g₁ z) ∂cylinderMeasure d T| +
          |∫ z, B (f₀ z) (g₁ z - g₀ z) ∂cylinderMeasure d T| := abs_add_le _ _
    _ ≤ (∫ z, ‖B (f₁ z - f₀ z) (g₁ z)‖ ∂cylinderMeasure d T) +
          (∫ z, ‖B (f₀ z) (g₁ z - g₀ z)‖ ∂cylinderMeasure d T) :=
        add_le_add
          ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _))
          ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _))
    _ = (eLpNorm (fun x ↦ B (f₁ x - f₀ x) (g₁ x)) (ENNReal.ofReal 1)
          (cylinderMeasure d T)).toReal +
        (eLpNorm (fun x ↦ B (f₀ x) (g₁ x - g₀ x)) (ENNReal.ofReal 1)
          (cylinderMeasure d T)).toReal := by rw [h1_eq, h2_eq]
    _ ≤ _ := add_le_add hA hB

lemma integral_diff_bilin_cyl_le_two_mul {d : ℕ} {T : ℝ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) {p q : ℝ} (hpq : p.HolderConjugate q)
    {f₁ f₀ : Euc d × ℝ → E₁} {g₁ g₀ : Euc d × ℝ → E₂}
    (hf₁ : MemLp f₁ (ENNReal.ofReal p) (cylinderMeasure d T))
    (hf₀ : MemLp f₀ (ENNReal.ofReal p) (cylinderMeasure d T))
    (hg₁ : MemLp g₁ (ENNReal.ofReal q) (cylinderMeasure d T))
    (hg₀ : MemLp g₀ (ENNReal.ofReal q) (cylinderMeasure d T))
    {M eps : ℝ} (hB : ‖B‖ ≤ 1) (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (hdf : (eLpNorm (fun z ↦ f₁ z - f₀ z) (ENNReal.ofReal p) (cylinderMeasure d T)).toReal ≤ eps)
    (hdg : (eLpNorm (fun z ↦ g₁ z - g₀ z) (ENNReal.ofReal q) (cylinderMeasure d T)).toReal ≤ eps)
    (hbg : (eLpNorm g₁ (ENNReal.ofReal q) (cylinderMeasure d T)).toReal ≤ M)
    (hbf : (eLpNorm f₀ (ENNReal.ofReal p) (cylinderMeasure d T)).toReal ≤ M) :
    |(∫ z in cylinderSet d T, B (f₁ z) (g₁ z)) -
        (∫ z in cylinderSet d T, B (f₀ z) (g₀ z))| ≤
      2 * M * eps := by
  have h1 := integral_diff_bilin_cyl_le B hpq hf₁ hf₀ hg₁ hg₀
  calc |(∫ z in cylinderSet d T, B (f₁ z) (g₁ z)) - (∫ z in cylinderSet d T, B (f₀ z) (g₀ z))|
      ≤ 1 * eps * M + 1 * M * eps := by
          refine h1.trans (add_le_add ?_ ?_)
          · exact mul_le_mul (mul_le_mul hB hdf (ENNReal.toReal_nonneg) (by positivity))
              hbg ENNReal.toReal_nonneg (by positivity)
          · exact mul_le_mul (mul_le_mul hB hbf (ENNReal.toReal_nonneg) (by positivity))
              hdg ENNReal.toReal_nonneg (by positivity)
    _ = 2 * M * eps := by ring

lemma evolW1pNorm_sub_self_eq_zero {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞)
    (f : Euc d × ℝ → ℝ) :
    evolW1pNorm d T p (fun q ↦ f q - f q) = 0 := by
  have hf0 : (fun q : Euc d × ℝ ↦ f q - f q) = 0 := by funext q; simp
  have hg0 : cylWeakGrad T (0 : Euc d × ℝ → ℝ) =ᵐ[cylinderMeasure d T] 0 := by
    have hcd : IsCylinderContDiff T 1 (0 : Euc d × ℝ → ℝ) := ⟨contDiff_const, fun _ _ _ ↦ rfl⟩
    filter_upwards [hcd.hasCylinderWeakGrad.cylWeakGrad_ae_eq hT] with q hq
    rw [hq]; simp [cylGrad]
  have ht0 : cylWeakTimeDeriv T (0 : Euc d × ℝ → ℝ) =ᵐ[cylinderMeasure d T] 0 := by
    have hcd : IsCylinderContDiff T 1 (0 : Euc d × ℝ → ℝ) := ⟨contDiff_const, fun _ _ _ ↦ rfl⟩
    filter_upwards [(hcd.hasCylinderWeakTimeDeriv hT).cylWeakTimeDeriv_ae_eq hT] with q hq
    rw [hq]; simp [cylTimeDeriv]
  dsimp only [evolW1pNorm, evolSpaceW1pNorm]
  rw [hf0, eLpNorm_zero, ENNReal.toReal_zero,
    eLpNorm_congr_ae hg0, eLpNorm_zero, ENNReal.toReal_zero,
    eLpNorm_congr_ae ht0, eLpNorm_zero, ENNReal.toReal_zero]
  norm_num

lemma cylWeakGrad_sub_ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T) {p₁ p₂ : ℝ≥0∞}
    {u₁ u₂ : Euc d × ℝ → ℝ} (h₁ : MemCylinderSpaceW1p T p₁ u₁) (h₂ : MemCylinderSpaceW1p T p₂ u₂) :
    cylWeakGrad T (fun q ↦ u₁ q - u₂ q) =ᵐ[cylinderMeasure d T]
      fun q ↦ cylWeakGrad T u₁ q - cylWeakGrad T u₂ q :=
  ((h₁.hasCylinderWeakGrad hT).sub (h₂.hasCylinderWeakGrad hT)).cylWeakGrad_ae_eq hT

lemma cylWeakGrad_add_ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T) {p₁ p₂ : ℝ≥0∞}
    {u₁ u₂ : Euc d × ℝ → ℝ} (h₁ : MemCylinderSpaceW1p T p₁ u₁) (h₂ : MemCylinderSpaceW1p T p₂ u₂) :
    cylWeakGrad T (fun q ↦ u₁ q + u₂ q) =ᵐ[cylinderMeasure d T]
      fun q ↦ cylWeakGrad T u₁ q + cylWeakGrad T u₂ q :=
  ((h₁.hasCylinderWeakGrad hT).add (h₂.hasCylinderWeakGrad hT)).cylWeakGrad_ae_eq hT

lemma cylWeakGrad_smul_ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} (c : ℝ)
    {u : Euc d × ℝ → ℝ} (h : MemCylinderSpaceW1p T p u) :
    cylWeakGrad T (fun q ↦ c * u q) =ᵐ[cylinderMeasure d T] fun q ↦ c • cylWeakGrad T u q :=
  ((h.hasCylinderWeakGrad hT).smul c).cylWeakGrad_ae_eq hT

lemma cylWeakLaplacian_sub_ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T) {p₁ p₂ : ℝ≥0∞}
    {u₁ u₂ : Euc d × ℝ → ℝ} (h₁ : MemCylinderSpaceW2p T p₁ u₁) (h₂ : MemCylinderSpaceW2p T p₂ u₂) :
    cylWeakLaplacian T (fun q ↦ u₁ q - u₂ q) =ᵐ[cylinderMeasure d T]
      fun q ↦ cylWeakLaplacian T u₁ q - cylWeakLaplacian T u₂ q := by
  have hh1 := h₁.hasCylinderWeakHessian hT
  have hh2 := h₂.hasCylinderWeakHessian hT
  have hsub := (hh1.sub hh2).cylWeakHessian_ae_eq hT
  filter_upwards [hsub] with q hq
  simp [cylWeakLaplacian, hq, Finset.sum_sub_distrib]

lemma cylWeakTimeDeriv_add_ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T) {p₁ p₂ : ℝ≥0∞}
    {u₁ u₂ : Euc d × ℝ → ℝ} (h₁ : MemCylinderW1p T p₁ u₁) (h₂ : MemCylinderW1p T p₂ u₂) :
    cylWeakTimeDeriv T (fun q ↦ u₁ q + u₂ q) =ᵐ[cylinderMeasure d T]
      fun q ↦ cylWeakTimeDeriv T u₁ q + cylWeakTimeDeriv T u₂ q :=
  ((h₁.hasCylinderWeakTimeDeriv hT).add (h₂.hasCylinderWeakTimeDeriv hT)).cylWeakTimeDeriv_ae_eq hT

lemma cylWeakTimeDeriv_sub_ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T) {p₁ p₂ : ℝ≥0∞}
    {u₁ u₂ : Euc d × ℝ → ℝ} (h₁ : MemCylinderW1p T p₁ u₁) (h₂ : MemCylinderW1p T p₂ u₂) :
    cylWeakTimeDeriv T (fun q ↦ u₁ q - u₂ q) =ᵐ[cylinderMeasure d T]
      fun q ↦ cylWeakTimeDeriv T u₁ q - cylWeakTimeDeriv T u₂ q :=
  ((h₁.hasCylinderWeakTimeDeriv hT).sub (h₂.hasCylinderWeakTimeDeriv hT)).cylWeakTimeDeriv_ae_eq hT

lemma cylWeakTimeDeriv_smul_ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} (c : ℝ)
    {u : Euc d × ℝ → ℝ} (h : MemCylinderW1p T p u) :
    cylWeakTimeDeriv T (fun q ↦ c * u q) =ᵐ[cylinderMeasure d T]
      fun q ↦ c * cylWeakTimeDeriv T u q :=
  ((h.hasCylinderWeakTimeDeriv hT).smul c).cylWeakTimeDeriv_ae_eq hT

lemma isCylinderContDiff_cylWeakLaplacian_ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u : Euc d × ℝ → ℝ} (hu : IsCylinderContDiff T 2 u) :
    cylWeakLaplacian T u =ᵐ[cylinderMeasure d T] cylLaplacian u := by
  have hh := hu.hasCylinderWeakHessian.cylWeakHessian_ae_eq hT
  filter_upwards [hh] with ⟨x, t⟩ hq
  rw [cylWeakLaplacian, cylLaplacian]
  have hcd2 : ContDiff ℝ (2 : WithTop ℕ∞) (fun y ↦ u (y, t)) :=
    hu.1.comp (contDiff_id.prodMk contDiff_const)
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u (y, t))) x :=
    (hcd2.fderiv_right (m := (1 : ℕ∞)) le_rfl).differentiable (by simp) x
  rw [laplacian_eq_sum_partialDeriv hdiff2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [hq, cylPartialDeriv]

lemma isCylinderContDiff_cylWeakGrad_ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u : Euc d × ℝ → ℝ} (hu : IsCylinderContDiff T 1 u) :
    cylWeakGrad T u =ᵐ[cylinderMeasure d T] cylGrad u :=
  hu.hasCylinderWeakGrad.cylWeakGrad_ae_eq hT

lemma isCylinderContDiff_cylWeakTimeDeriv_ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u : Euc d × ℝ → ℝ} (hu : IsCylinderContDiff T 1 u) :
    cylWeakTimeDeriv T u =ᵐ[cylinderMeasure d T] cylTimeDeriv u :=
  (hu.hasCylinderWeakTimeDeriv hT).cylWeakTimeDeriv_ae_eq hT

private lemma cylPartialDeriv_fst_mul {d : ℕ} {T : ℝ} {b : Euc d → ℝ}
    (hb : IsPeriodicContDiff 1 b) {φ : Euc d × ℝ → ℝ} (hφ : IsCylinderContDiff T 1 φ)
    (i : Fin d) (q : Euc d × ℝ) :
    cylPartialDeriv i (fun p ↦ b p.1 * φ p) q =
      partialDeriv i b q.1 * φ q + b q.1 * cylPartialDeriv i φ q := by
  rcases q with ⟨x, t⟩
  have hdb : DifferentiableAt ℝ b x := (hb.1.differentiable (by simp)) x
  have hdφ : DifferentiableAt ℝ (fun y ↦ φ (y, t)) x :=
    ((hφ.1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) x
  have hmul : HasFDerivAt (fun y : Euc d ↦ b y * φ (y, t))
      (b x • fderiv ℝ (fun y ↦ φ (y, t)) x + φ (x, t) • fderiv ℝ b x) x :=
    hdb.hasFDerivAt.mul hdφ.hasFDerivAt
  rw [cylPartialDeriv, cylPartialDeriv, partialDeriv, partialDeriv, partialDeriv, hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma eq_zero_of_abs_le_eps {x : ℝ} (h : ∀ α > 0, |x| ≤ α) : x = 0 := by
  by_contra hx
  have hpos : 0 < |x| := abs_pos.mpr hx
  linarith [h (|x| / 2) (half_pos hpos)]

lemma hasCylinderWeakGrad_mul_periodic {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {a : Euc d → ℝ} (ha : IsPeriodicContDiff 2 a) {m : Euc d × ℝ → ℝ}
    (hm : MemCylinderSpaceW1p T p m) :
    HasCylinderWeakGrad T (fun q ↦ a q.1 * m q)
      (fun q ↦ a q.1 • cylWeakGrad T m q + m q • ∇ a q.1) := by
  have ha1 : IsPeriodicContDiff 1 a := ha.of_le (by simp)
  obtain ⟨Ma, _, hMa⟩ := ha1.bounded
  have hm_int : Integrable m (cylinderMeasure d T) := hm.1.integrable hp
  have hgm_int : Integrable (cylWeakGrad T m) (cylinderMeasure d T) :=
    (hm.memLp_grad hT).integrable hp
  have hga_cont : Continuous (∇ a) := by
    have : ∇ a = fun x ↦ (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ a x) := by
      funext x; rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
      (ha1.1.continuous_fderiv (by simp))
  have ha11 : IsPeriodicContDiff ((1 : WithTop ℕ∞) + 1) a := ha
  obtain ⟨Mda, _, hMda⟩ := (ha11.gradient_periodic.of_le bot_le).bounded
  have h_am_int : Integrable (fun q ↦ a q.1 * m q) (cylinderMeasure d T) := by
    refine (hm_int.norm.const_mul Ma).mono'
      ((ha1.1.continuous.comp continuous_fst).aestronglyMeasurable.mul
        hm_int.aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
    calc ‖a q.1 * m q‖ = |a q.1| * |m q| := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ Ma * |m q| :=
          mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hMa q.1) (abs_nonneg _)
      _ = Ma * ‖m q‖ := by rw [Real.norm_eq_abs]
  have h_grad_int :
      Integrable (fun q ↦ a q.1 • cylWeakGrad T m q + m q • ∇ a q.1) (cylinderMeasure d T) := by
    refine Integrable.add ?_ ?_
    · refine (hgm_int.norm.const_mul Ma).mono'
        ((ha1.1.continuous.comp continuous_fst).aestronglyMeasurable.smul
          hgm_int.aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
      calc ‖a q.1 • cylWeakGrad T m q‖ = |a q.1| * ‖cylWeakGrad T m q‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ Ma * ‖cylWeakGrad T m q‖ :=
            mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hMa q.1)
              (norm_nonneg _)
    · refine (hm_int.norm.const_mul Mda).mono'
        (hm_int.aestronglyMeasurable.smul (hga_cont.comp continuous_fst).aestronglyMeasurable)
        (ae_of_all _ fun q ↦ ?_)
      calc ‖m q • ∇ a q.1‖ = |m q| * ‖∇ a q.1‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |m q| * Mda := mul_le_mul_of_nonneg_left (hMda q.1) (abs_nonneg _)
        _ = Mda * |m q| := mul_comm _ _
        _ = Mda * ‖m q‖ := by rw [Real.norm_eq_abs]
  refine hasCylinderWeakGrad_of_forall_partialDeriv h_am_int h_grad_int fun φ hφ i ↦ ?_
  have hK : IsCompact (closure (unitCube d) ×ˢ Set.Icc 0 T) :=
    IsCompact.prod (isCompact_closure_unitCube d) isCompact_Icc
  have hφ1_cd : IsCylinderContDiff T 1 φ := hφ.1.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨Mφ, hMφ_mem⟩ := hK.exists_bound_of_continuousOn hφ1_cd.1.continuous.continuousOn
  have hφ_bd : ∀ q ∈ cylinderSet d T, |φ q| ≤ max Mφ 0 := fun q hq ↦
    (Real.norm_eq_abs _ ▸ hMφ_mem q ⟨subset_closure hq.1, ⟨hq.2.1.le, hq.2.2.le⟩⟩).trans
      (le_max_left _ _)
  have hdphi_cont : Continuous (cylPartialDeriv i φ) := by
    have h_eq : cylPartialDeriv i φ =
        fun q ↦ fderiv ℝ φ q (EuclideanSpace.single i (1 : ℝ), 0) := by
      funext ⟨x, t⟩
      have hsub : HasFDerivAt (fun y : Euc d ↦ (y, t))
          ((ContinuousLinearMap.id ℝ (Euc d)).prod 0) x :=
        (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
      have hfd := ((hφ1_cd.1.differentiable (by simp) (x, t)).hasFDerivAt.comp x hsub).fderiv
      change fderiv ℝ (fun y : Euc d ↦ φ (y, t)) x = _ at hfd
      simp [cylPartialDeriv, partialDeriv, hfd]
    rw [h_eq]
    exact (hφ1_cd.1.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨Mdphi, hMdphi_mem⟩ := hK.exists_bound_of_continuousOn hdphi_cont.continuousOn
  have hdphi_bd : ∀ q ∈ cylinderSet d T, |cylPartialDeriv i φ q| ≤ max Mdphi 0 := fun q hq ↦
    (Real.norm_eq_abs _ ▸ hMdphi_mem q ⟨subset_closure hq.1, ⟨hq.2.1.le, hq.2.2.le⟩⟩).trans
      (le_max_left _ _)
  have h_eq_eps : ∀ α > 0,
      |(∫ q in cylinderSet d T, (a q.1 * m q) * cylPartialDeriv i φ q) +
        (∫ q in cylinderSet d T, φ q * (a q.1 • cylWeakGrad T m q + m q • ∇ a q.1) i)| ≤ α :=
    fun α hα ↦ by
    have hcyl_mem : ∀ᵐ q ∂cylinderMeasure d T, q ∈ cylinderSet d T := by
      rw [cylinderMeasure_eq_restrict]
      exact ae_restrict_mem (measurableSet_cylinderSet d T)
    let C₁ := ∫ q, |m q| ∂cylinderMeasure d T
    let C₂ := ∫ q, |cylWeakGrad T m q i| ∂cylinderMeasure d T
    let Mtot := (max Mdphi 0) * C₁ + (max Mφ 0) * C₂ + (max Mφ 0) * C₁ + 1
    have hC₁ : 0 ≤ C₁ := integral_nonneg fun _ ↦ abs_nonneg _
    have hC₂ : 0 ≤ C₂ := integral_nonneg fun _ ↦ abs_nonneg _
    have hMtot : 0 < Mtot := by positivity
    let eps := α / Mtot
    have heps : 0 < eps := div_pos hα hMtot
    obtain ⟨δ₁, hδ₁, hconv₁⟩ := tendsto_periodicMollify_uniform
      ha1.1.continuous ha1.2 eps heps
    obtain ⟨δ₂, hδ₂, hconv₂⟩ := tendsto_periodicMollify_uniform
      (ha11.partialDeriv_periodic i).1.continuous (ha11.partialDeriv_periodic i).2 eps heps
    let δ := min δ₁ δ₂ / 2
    have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
    let b := periodicMollify δ hδ a
    have hb_top : IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) b :=
      isPeriodicContDiff_periodicMollify hδ (ha1.memLp 1 |>.integrable le_rfl)
    have hb2 : IsPeriodicContDiff ((1 : WithTop ℕ∞) + 1) b :=
      hb_top.of_le (WithTop.coe_le_coe.mpr le_top)
    have hb_close : ∀ x : Euc d, |b x - a x| ≤ eps := fun x ↦ by
      simpa [Real.norm_eq_abs] using
        hconv₁ δ hδ ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)) x
    have hdb_eq : partialDeriv i b = periodicMollify δ hδ (partialDeriv i a) :=
      partialDeriv_periodicMollify_of_contDiff hδ ha1 i
    have hdb_close : ∀ x : Euc d, |partialDeriv i b x - partialDeriv i a x| ≤ eps := fun x ↦ by
      rw [hdb_eq]
      simpa [Real.norm_eq_abs] using
        hconv₂ δ hδ ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)) x
    let ψ : Euc d × ℝ → ℝ := fun q ↦ b q.1 * φ q
    have hψ_test : IsCylinderCompactTest T ψ := by
      refine ⟨⟨(hb_top.1.comp contDiff_fst).mul hφ.1.1, fun x t k ↦ ?_⟩, ?_⟩
      · simp [ψ, hb_top.2 x k, hφ.1.2 x t k]
      · obtain ⟨ε, hε, hsupp⟩ := hφ.2
        exact ⟨ε, hε, fun x t ht ↦ by simp [ψ, hsupp x t ht]⟩
    have hibp := (hm.hasCylinderWeakGrad hT).integral_mul_cylPartialDeriv hψ_test i
    have h_lhs_m : ∫ q in cylinderSet d T, m q * cylPartialDeriv i ψ q =
        (∫ q in cylinderSet d T, m q * (partialDeriv i b q.1 * φ q)) +
          (∫ q in cylinderSet d T, (b q.1 * m q) * cylPartialDeriv i φ q) := by
      rw [← cylinderMeasure_eq_restrict]
      have ha_t1 : Integrable (fun q ↦ m q * (partialDeriv i b q.1 * φ q))
          (cylinderMeasure d T) := by
        obtain ⟨Mdb, _, hMdb⟩ := (hb2.partialDeriv_periodic i |>.of_le bot_le).bounded
        refine (hm_int.norm.const_mul (Mdb * max Mφ 0)).mono'
          (hm_int.aestronglyMeasurable.mul
            ((((hb2.partialDeriv_periodic i).1.continuous.comp
              continuous_fst).mul hφ1_cd.1.continuous).aestronglyMeasurable)) ?_
        filter_upwards [hcyl_mem] with q hq
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul (by simpa using hMdb q.1) (hφ_bd q hq)
          (abs_nonneg _) (by positivity)) (abs_nonneg _)).trans_eq (mul_comm _ _)
      have ha_t2 : Integrable (fun q ↦ (b q.1 * m q) * cylPartialDeriv i φ q)
          (cylinderMeasure d T) := by
        obtain ⟨Mb, _, hMb⟩ := (hb_top.of_le bot_le).bounded
        refine (hm_int.norm.const_mul (Mb * max Mdphi 0)).mono'
          (((hb_top.1.continuous.comp continuous_fst).aestronglyMeasurable.mul
            hm_int.aestronglyMeasurable).mul hdphi_cont.aestronglyMeasurable) ?_
        filter_upwards [hcyl_mem] with q hq
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
        calc |b q.1| * |m q| * |cylPartialDeriv i φ q|
            ≤ Mb * |m q| * max Mdphi 0 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by simpa using hMb q.1) (abs_nonneg _))
                (hdphi_bd q hq) (abs_nonneg _) (by positivity)
          _ = Mb * max Mdphi 0 * |m q| := by ring
      calc ∫ q, m q * cylPartialDeriv i ψ q ∂cylinderMeasure d T
          = ∫ q, (m q * (partialDeriv i b q.1 * φ q) + (b q.1 * m q) * cylPartialDeriv i φ q)
              ∂cylinderMeasure d T := by
              refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
              dsimp only [ψ]
              rw [cylPartialDeriv_fst_mul (hb2.of_le (by simp)) hφ1_cd i q]; ring
        _ = (∫ q, m q * (partialDeriv i b q.1 * φ q) ∂cylinderMeasure d T) +
              (∫ q, (b q.1 * m q) * cylPartialDeriv i φ q ∂cylinderMeasure d T) :=
            integral_add ha_t1 ha_t2
    have h_approx_id :
        (∫ q in cylinderSet d T, (b q.1 * m q) * cylPartialDeriv i φ q) +
          (∫ q in cylinderSet d T, φ q * (b q.1 * cylWeakGrad T m q i + m q * partialDeriv i b q.1))
          = 0 := by
      have ha_t3 : Integrable (fun q ↦ φ q * (b q.1 * cylWeakGrad T m q i))
          (cylinderMeasure d T) := by
        obtain ⟨Mb, _, hMb⟩ := (hb_top.of_le bot_le).bounded
        refine ((hgm_int.norm.const_mul (max Mφ 0 * Mb))).mono'
          (hφ1_cd.1.continuous.aestronglyMeasurable.mul
            ((hb_top.1.continuous.comp continuous_fst).aestronglyMeasurable.mul
              ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
                hgm_int.aestronglyMeasurable))) ?_
        filter_upwards [hcyl_mem] with q hq
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hgi : |cylWeakGrad T m q i| ≤ ‖cylWeakGrad T m q‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (cylWeakGrad T m q) i
        calc |φ q| * (|b q.1| * |cylWeakGrad T m q i|)
            ≤ max Mφ 0 * (Mb * ‖cylWeakGrad T m q‖) :=
              mul_le_mul (hφ_bd q hq) (mul_le_mul (by simpa using hMb q.1) hgi (abs_nonneg _)
                (by positivity)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
          _ = max Mφ 0 * Mb * ‖cylWeakGrad T m q‖ := by ring
      have ha_t4 : Integrable (fun q ↦ φ q * (m q * partialDeriv i b q.1))
          (cylinderMeasure d T) := by
        obtain ⟨Mdb, _, hMdb⟩ := (hb2.partialDeriv_periodic i |>.of_le bot_le).bounded
        refine (hm_int.norm.const_mul (max Mφ 0 * Mdb)).mono'
          (hφ1_cd.1.continuous.aestronglyMeasurable.mul
            (hm_int.aestronglyMeasurable.mul
              (((hb2.partialDeriv_periodic i).1.continuous.comp
                continuous_fst).aestronglyMeasurable))) ?_
        filter_upwards [hcyl_mem] with q hq
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
        calc |φ q| * (|m q| * |partialDeriv i b q.1|)
            ≤ max Mφ 0 * (|m q| * Mdb) :=
              mul_le_mul (hφ_bd q hq) (mul_le_mul_of_nonneg_left (by simpa using hMdb q.1)
                (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
          _ = max Mφ 0 * Mdb * |m q| := by ring
      have h_ibp_split : -∫ q in cylinderSet d T, ψ q * cylWeakGrad T m q i =
          -∫ q in cylinderSet d T, φ q * (b q.1 * cylWeakGrad T m q i) := by
        congr 1; simp only [setIntegral_cylinderSet_eq_cylinder]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        simp [ψ]; ring
      rw [← cylinderMeasure_eq_restrict] at h_lhs_m hibp h_ibp_split ⊢
      rw [h_lhs_m, h_ibp_split] at hibp
      have h_sum4 : (∫ q, φ q * (b q.1 * cylWeakGrad T m q i + m q * partialDeriv i b q.1)
            ∂cylinderMeasure d T) =
          (∫ q, φ q * (b q.1 * cylWeakGrad T m q i) ∂cylinderMeasure d T) +
            (∫ q, φ q * (m q * partialDeriv i b q.1) ∂cylinderMeasure d T) := by
        rw [← integral_add ha_t3 ha_t4]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); ring
      have h_eq13 : ∫ q, m q * (partialDeriv i b q.1 * φ q) ∂cylinderMeasure d T =
          ∫ q, φ q * (m q * partialDeriv i b q.1) ∂cylinderMeasure d T := by
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); ring
      linarith
    have hintL : Integrable (fun q ↦ (a q.1 * m q) * cylPartialDeriv i φ q)
        (cylinderMeasure d T) := by
      refine (h_am_int.norm.const_mul (max Mdphi 0)).mono'
        (h_am_int.aestronglyMeasurable.mul hdphi_cont.aestronglyMeasurable) ?_
      filter_upwards [hcyl_mem] with q hq
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hdphi_bd q hq) (abs_nonneg _)).trans_eq (mul_comm _ _)
    have hintR : Integrable (fun q ↦ φ q * (a q.1 • cylWeakGrad T m q + m q • ∇ a q.1) i)
        (cylinderMeasure d T) := by
      refine (h_grad_int.norm.const_mul (max Mφ 0)).mono'
        (hφ1_cd.1.continuous.aestronglyMeasurable.mul
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
            h_grad_int.aestronglyMeasurable)) ?_
      filter_upwards [hcyl_mem] with q hq
      rw [Real.norm_eq_abs, abs_mul]
      have hni : |(a q.1 • cylWeakGrad T m q + m q • ∇ a q.1) i| ≤
          ‖a q.1 • cylWeakGrad T m q + m q • ∇ a q.1‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (a q.1 • cylWeakGrad T m q + m q • ∇ a q.1) i
      exact mul_le_mul (hφ_bd q hq) hni (abs_nonneg _) (by positivity)
    have hgm_i_int : Integrable (fun q ↦ |cylWeakGrad T m q i|) (cylinderMeasure d T) :=
      hgm_int.norm.mono' (continuous_abs.comp_aestronglyMeasurable
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
          hgm_int.aestronglyMeasurable)) (ae_of_all _ fun q ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (cylWeakGrad T m q) i)
    have hb_d1 : Integrable (fun q ↦ ((a q.1 - b q.1) * m q) * cylPartialDeriv i φ q)
        (cylinderMeasure d T) := by
      refine (hm_int.norm.const_mul (eps * max Mdphi 0)).mono'
        ((((ha1.1.continuous.sub hb_top.1.continuous).comp continuous_fst).aestronglyMeasurable.mul
          hm_int.aestronglyMeasurable).mul hdphi_cont.aestronglyMeasurable) ?_
      filter_upwards [hcyl_mem] with q hq
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      have hba : |a q.1 - b q.1| ≤ eps := by rw [abs_sub_comm]; exact hb_close q.1
      calc |a q.1 - b q.1| * |m q| * |cylPartialDeriv i φ q|
          ≤ eps * |m q| * max Mdphi 0 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hba (abs_nonneg _)) (hdphi_bd q hq)
              (abs_nonneg _) (by positivity)
        _ = eps * max Mdphi 0 * |m q| := by ring
    have hb_d2 : Integrable (fun q ↦ φ q * ((a q.1 - b q.1) * cylWeakGrad T m q i +
        m q * (partialDeriv i a q.1 - partialDeriv i b q.1))) (cylinderMeasure d T) := by
      refine ((hm_int.norm.add hgm_i_int).const_mul (eps * max Mφ 0)).mono' ?_ ?_
      · have hc_da : Continuous (fun q : Euc d × ℝ ↦
            partialDeriv i a q.1 - partialDeriv i b q.1) :=
          ((ha11.partialDeriv_periodic i).1.continuous.sub
            (hb2.partialDeriv_periodic i).1.continuous).comp continuous_fst
        exact hφ1_cd.1.continuous.aestronglyMeasurable.mul
          ((((ha1.1.continuous.sub hb_top.1.continuous).comp
              continuous_fst).aestronglyMeasurable.mul
            ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
              hgm_int.aestronglyMeasurable)).add
            (hm_int.aestronglyMeasurable.mul hc_da.aestronglyMeasurable))
      · filter_upwards [hcyl_mem] with q hq
        rw [Real.norm_eq_abs, abs_mul]
        have hba : |a q.1 - b q.1| ≤ eps := by rw [abs_sub_comm]; exact hb_close q.1
        have hdba : |partialDeriv i a q.1 - partialDeriv i b q.1| ≤ eps := by
          rw [abs_sub_comm]; exact hdb_close q.1
        have hni : |(a q.1 - b q.1) * cylWeakGrad T m q i +
            m q * (partialDeriv i a q.1 - partialDeriv i b q.1)| ≤
            eps * (|m q| + |cylWeakGrad T m q i|) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          calc |a q.1 - b q.1| * |cylWeakGrad T m q i| +
                |m q| * |partialDeriv i a q.1 - partialDeriv i b q.1|
              ≤ eps * |cylWeakGrad T m q i| + |m q| * eps :=
                add_le_add (mul_le_mul_of_nonneg_right hba (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left hdba (abs_nonneg _))
            _ = eps * (|m q| + |cylWeakGrad T m q i|) := by ring
        calc |φ q| * |(a q.1 - b q.1) * cylWeakGrad T m q i +
              m q * (partialDeriv i a q.1 - partialDeriv i b q.1)|
            ≤ max Mφ 0 * (eps * (|m q| + |cylWeakGrad T m q i|)) :=
              mul_le_mul (hφ_bd q hq) hni (abs_nonneg _) (by positivity)
          _ = eps * max Mφ 0 * (‖m q‖ + |cylWeakGrad T m q i|) := by
              rw [Real.norm_eq_abs]; ring
    have h_approx_cyl :
        (∫ q, (b q.1 * m q) * cylPartialDeriv i φ q ∂cylinderMeasure d T) +
          (∫ q, φ q * (b q.1 * cylWeakGrad T m q i + m q * partialDeriv i b q.1)
            ∂cylinderMeasure d T) = 0 := by
      simpa only [setIntegral_cylinderSet_eq_cylinder] using h_approx_id
    have hb_L : Integrable (fun q ↦ (b q.1 * m q) * cylPartialDeriv i φ q)
        (cylinderMeasure d T) :=
      (hintL.sub hb_d1).congr (ae_of_all _ fun q ↦ by simp only [Pi.sub_apply]; ring)
    have hb_R : Integrable (fun q ↦
        φ q * (b q.1 * cylWeakGrad T m q i + m q * partialDeriv i b q.1))
        (cylinderMeasure d T) :=
      (hintR.sub hb_d2).congr (ae_of_all _ fun q ↦ by
        simp [Pi.sub_apply, gradient_apply_eq_partialDeriv]; ring)
    have h_diff_val :
        (∫ q in cylinderSet d T, (a q.1 * m q) * cylPartialDeriv i φ q) +
          (∫ q in cylinderSet d T, φ q * (a q.1 • cylWeakGrad T m q + m q • ∇ a q.1) i) =
        (∫ q, ((a q.1 - b q.1) * m q) * cylPartialDeriv i φ q ∂cylinderMeasure d T) +
        (∫ q, φ q * ((a q.1 - b q.1) * cylWeakGrad T m q i +
          m q * (partialDeriv i a q.1 - partialDeriv i b q.1)) ∂cylinderMeasure d T) := by
      calc (∫ q in cylinderSet d T, (a q.1 * m q) * cylPartialDeriv i φ q) +
              (∫ q in cylinderSet d T, φ q * (a q.1 • cylWeakGrad T m q + m q • ∇ a q.1) i)
          = ((∫ q, (a q.1 * m q) * cylPartialDeriv i φ q ∂cylinderMeasure d T) -
              (∫ q, (b q.1 * m q) * cylPartialDeriv i φ q ∂cylinderMeasure d T)) +
            ((∫ q, φ q * (a q.1 • cylWeakGrad T m q + m q • ∇ a q.1) i ∂cylinderMeasure d T) -
              (∫ q, φ q * (b q.1 * cylWeakGrad T m q i + m q * partialDeriv i b q.1)
                ∂cylinderMeasure d T)) := by
            simp only [setIntegral_cylinderSet_eq_cylinder]; linarith [h_approx_cyl]
        _ = (∫ q, ((a q.1 - b q.1) * m q) * cylPartialDeriv i φ q ∂cylinderMeasure d T) +
            (∫ q, φ q * ((a q.1 - b q.1) * cylWeakGrad T m q i +
              m q * (partialDeriv i a q.1 - partialDeriv i b q.1)) ∂cylinderMeasure d T) := by
            rw [← integral_sub hintL hb_L, ← integral_sub hintR hb_R]
            congr 1 <;> refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
            · ring
            · simp [gradient_apply_eq_partialDeriv]; ring
    rw [h_diff_val]
    have h_bd1 : |∫ q, ((a q.1 - b q.1) * m q) * cylPartialDeriv i φ q ∂cylinderMeasure d T| ≤
        eps * max Mdphi 0 * C₁ := by
      calc |∫ q, ((a q.1 - b q.1) * m q) * cylPartialDeriv i φ q ∂cylinderMeasure d T|
          ≤ ∫ q, ‖((a q.1 - b q.1) * m q) * cylPartialDeriv i φ q‖ ∂cylinderMeasure d T :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ q, eps * max Mdphi 0 * |m q| ∂cylinderMeasure d T := by
            refine integral_mono_ae hb_d1.norm (hm_int.norm.const_mul (eps * max Mdphi 0)) ?_
            filter_upwards [hcyl_mem] with q hq
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have hba : |a q.1 - b q.1| ≤ eps := by rw [abs_sub_comm]; exact hb_close q.1
            calc |a q.1 - b q.1| * |m q| * |cylPartialDeriv i φ q|
                ≤ eps * |m q| * max Mdphi 0 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hba (abs_nonneg _)) (hdphi_bd q hq)
                    (abs_nonneg _) (by positivity)
              _ = eps * max Mdphi 0 * |m q| := by ring
        _ = eps * max Mdphi 0 * C₁ := by rw [integral_const_mul]
    have h_bd2 : |∫ q, φ q * ((a q.1 - b q.1) * cylWeakGrad T m q i +
        m q * (partialDeriv i a q.1 - partialDeriv i b q.1)) ∂cylinderMeasure d T| ≤
        eps * max Mφ 0 * (C₁ + C₂) := by
      calc |∫ q, φ q * ((a q.1 - b q.1) * cylWeakGrad T m q i +
            m q * (partialDeriv i a q.1 - partialDeriv i b q.1)) ∂cylinderMeasure d T|
          ≤ ∫ q, ‖φ q * ((a q.1 - b q.1) * cylWeakGrad T m q i +
              m q * (partialDeriv i a q.1 - partialDeriv i b q.1))‖ ∂cylinderMeasure d T :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ q, eps * max Mφ 0 * (|m q| + |cylWeakGrad T m q i|) ∂cylinderMeasure d T := by
            refine integral_mono_ae hb_d2.norm
              ((hm_int.norm.add hgm_i_int).const_mul (eps * max Mφ 0)) ?_
            filter_upwards [hcyl_mem] with q hq
            rw [Real.norm_eq_abs, abs_mul]
            have hba : |a q.1 - b q.1| ≤ eps := by rw [abs_sub_comm]; exact hb_close q.1
            have hdba : |partialDeriv i a q.1 - partialDeriv i b q.1| ≤ eps := by
              rw [abs_sub_comm]; exact hdb_close q.1
            have hni : |(a q.1 - b q.1) * cylWeakGrad T m q i +
                m q * (partialDeriv i a q.1 - partialDeriv i b q.1)| ≤
                eps * (|m q| + |cylWeakGrad T m q i|) := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul]
              calc |a q.1 - b q.1| * |cylWeakGrad T m q i| +
                    |m q| * |partialDeriv i a q.1 - partialDeriv i b q.1|
                  ≤ eps * |cylWeakGrad T m q i| + |m q| * eps :=
                    add_le_add (mul_le_mul_of_nonneg_right hba (abs_nonneg _))
                      (mul_le_mul_of_nonneg_left hdba (abs_nonneg _))
                _ = eps * (|m q| + |cylWeakGrad T m q i|) := by ring
            calc |φ q| * |(a q.1 - b q.1) * cylWeakGrad T m q i +
                  m q * (partialDeriv i a q.1 - partialDeriv i b q.1)|
                ≤ max Mφ 0 * (eps * (|m q| + |cylWeakGrad T m q i|)) :=
                  mul_le_mul (hφ_bd q hq) hni (abs_nonneg _) (by positivity)
              _ = eps * max Mφ 0 * (|m q| + |cylWeakGrad T m q i|) := by ring
        _ = eps * max Mφ 0 * (C₁ + C₂) := by
            simp_rw [← Real.norm_eq_abs (m _)]
            rw [integral_const_mul, integral_add hm_int.norm hgm_i_int]
            simp only [C₁, C₂, Real.norm_eq_abs]
    calc |(∫ q, ((a q.1 - b q.1) * m q) * cylPartialDeriv i φ q ∂cylinderMeasure d T) +
          (∫ q, φ q * ((a q.1 - b q.1) * cylWeakGrad T m q i +
            m q * (partialDeriv i a q.1 - partialDeriv i b q.1)) ∂cylinderMeasure d T)|
        ≤ |∫ q, ((a q.1 - b q.1) * m q) * cylPartialDeriv i φ q ∂cylinderMeasure d T| +
          |∫ q, φ q * ((a q.1 - b q.1) * cylWeakGrad T m q i +
            m q * (partialDeriv i a q.1 - partialDeriv i b q.1)) ∂cylinderMeasure d T| :=
          abs_add_le _ _
      _ ≤ eps * max Mdphi 0 * C₁ + eps * max Mφ 0 * (C₁ + C₂) := add_le_add h_bd1 h_bd2
      _ = eps * ((max Mdphi 0) * C₁ + (max Mφ 0) * C₂ + (max Mφ 0) * C₁) := by ring
      _ ≤ eps * Mtot := mul_le_mul_of_nonneg_left (by dsimp only [Mtot]; linarith) heps.le
      _ ≤ α := (div_mul_cancel₀ α hMtot.ne').le
  linarith [eq_zero_of_abs_le_eps h_eq_eps]

lemma memCylinderSpaceW1p_mul_periodic {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {a : Euc d → ℝ} (ha : IsPeriodicContDiff 2 a) {m : Euc d × ℝ → ℝ}
    (hm : MemCylinderSpaceW1p T p m) :
    MemCylinderSpaceW1p T p (fun q ↦ a q.1 * m q) := by
  have ha1 : IsPeriodicContDiff 1 a := ha.of_le (by simp)
  obtain ⟨Ma, _, hMa⟩ := ha1.bounded
  have hga_cont : Continuous (∇ a) := by
    have : ∇ a = fun x ↦ (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ a x) := by
      funext x; rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
      (ha1.1.continuous_fderiv (by simp))
  have ha11 : IsPeriodicContDiff ((1 : WithTop ℕ∞) + 1) a := ha
  obtain ⟨Mda, _, hMda⟩ := (ha11.gradient_periodic.of_le bot_le).bounded
  have h_am_mem : MemLp (fun q ↦ a q.1 * m q) p (cylinderMeasure d T) := by
    calc eLpNorm (fun q ↦ a q.1 * m q) p (cylinderMeasure d T)
        ≤ eLpNorm (fun q ↦ Ma * |m q|) p (cylinderMeasure d T) := by
          refine eLpNorm_mono_ae ((ha1.1.continuous.comp continuous_fst).aestronglyMeasurable.mul
            hm.1.aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
          calc ‖a q.1 * m q‖ = |a q.1| * |m q| := by rw [Real.norm_eq_abs, abs_mul]
            _ ≤ Ma * |m q| := mul_le_mul_of_nonneg_right
                (by simpa [Real.norm_eq_abs] using hMa q.1) (abs_nonneg _)
            _ ≤ ‖Ma * |m q|‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ = ‖Ma‖ₑ * eLpNorm m p (cylinderMeasure d T) := by
          rw [show (fun q ↦ Ma * |m q|) = Ma • fun q ↦ ‖m q‖ by
                funext q; simp [Real.norm_eq_abs],
              eLpNorm_const_smul, eLpNorm_norm _ hm.1.aestronglyMeasurable]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hm.1.eLpNorm_lt_top
  have h_grad_mem : MemLp (fun q ↦ a q.1 • cylWeakGrad T m q + m q • ∇ a q.1) p
      (cylinderMeasure d T) := by
    have hgm := hm.memLp_grad hT
    refine MemLp.add ?_ ?_
    · calc eLpNorm (fun q ↦ a q.1 • cylWeakGrad T m q) p (cylinderMeasure d T)
          ≤ eLpNorm (fun q ↦ Ma * ‖cylWeakGrad T m q‖) p (cylinderMeasure d T) := by
            refine eLpNorm_mono_ae
              ((ha1.1.continuous.comp continuous_fst).aestronglyMeasurable.smul
                hgm.aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
            calc ‖a q.1 • cylWeakGrad T m q‖ = |a q.1| * ‖cylWeakGrad T m q‖ := by
                  rw [norm_smul, Real.norm_eq_abs]
              _ ≤ Ma * ‖cylWeakGrad T m q‖ := mul_le_mul_of_nonneg_right
                  (by simpa [Real.norm_eq_abs] using hMa q.1) (norm_nonneg _)
              _ ≤ ‖Ma * ‖cylWeakGrad T m q‖‖ := by
                  rw [Real.norm_eq_abs]; exact le_abs_self _
        _ = ‖Ma‖ₑ * eLpNorm (cylWeakGrad T m) p (cylinderMeasure d T) := by
            rw [show (fun q ↦ Ma * ‖cylWeakGrad T m q‖) = Ma • fun q ↦ ‖cylWeakGrad T m q‖ by
                  funext q; simp,
                eLpNorm_const_smul, eLpNorm_norm _ hgm.aestronglyMeasurable]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hgm.eLpNorm_lt_top
    · calc eLpNorm (fun q ↦ m q • ∇ a q.1) p (cylinderMeasure d T)
          ≤ eLpNorm (fun q ↦ Mda * |m q|) p (cylinderMeasure d T) := by
            refine eLpNorm_mono_ae
              (hm.1.aestronglyMeasurable.smul (hga_cont.comp continuous_fst).aestronglyMeasurable)
              (ae_of_all _ fun q ↦ ?_)
            calc ‖m q • ∇ a q.1‖ = |m q| * ‖∇ a q.1‖ := by rw [norm_smul, Real.norm_eq_abs]
              _ ≤ |m q| * Mda := mul_le_mul_of_nonneg_left (hMda q.1) (abs_nonneg _)
              _ = Mda * |m q| := mul_comm _ _
              _ ≤ ‖Mda * |m q|‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
        _ = ‖Mda‖ₑ * eLpNorm m p (cylinderMeasure d T) := by
            rw [show (fun q ↦ Mda * |m q|) = Mda • fun q ↦ ‖m q‖ by
                  funext q; simp [Real.norm_eq_abs],
                eLpNorm_const_smul, eLpNorm_norm _ hm.1.aestronglyMeasurable]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hm.1.eLpNorm_lt_top
  exact ⟨h_am_mem, _, h_grad_mem, hasCylinderWeakGrad_mul_periodic hT hp ha hm⟩

lemma tendsto_mul_timeCutOff_eLpNorm {d : ℕ} {T : ℝ} (hT : 0 < T) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ENNReal} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    {f : Euc d × ℝ → F} (hf : MemLp f p (cylinderMeasure d T)) {tol : ℝ} (htol : 0 < tol) :
    ∃ ε : ℝ, ∃ (hε : 0 < ε) (h2 : ε < T / 2),
      (eLpNorm (fun q ↦ timeCutOff T ε hε h2 q.2 • f q - f q) p
        (cylinderMeasure d T)).toReal ≤ tol := by
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  let seq : ℕ → ℝ := fun n ↦ min (T / 4) (1 / ((n : ℝ) + 1))
  have hseq_pos : ∀ n, 0 < seq n := fun n ↦ lt_min (by positivity) (by positivity)
  have hseq_lt : ∀ n, seq n < T / 2 := fun n ↦ (min_le_left _ _).trans_lt (by linarith)
  let χ : ℕ → ℝ → ℝ := fun n ↦ timeCutOff T (seq n) (hseq_pos n) (hseq_lt n)
  let f₀ : Euc d × ℝ → F := hf.aestronglyMeasurable.mk f
  have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf₀_ae : f =ᵐ[cylinderMeasure d T] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let Fn : ℕ → Euc d × ℝ → ℝ≥0∞ := fun n q ↦ ‖(χ n q.2 - 1) • f₀ q‖ₑ ^ p.toReal
  let bnd : Euc d × ℝ → ℝ≥0∞ := fun q ↦ ‖f₀ q‖ₑ ^ p.toReal
  have hFn_meas : ∀ n, Measurable (Fn n) := fun n ↦ by
    have hχ_cont : Continuous (fun q : Euc d × ℝ ↦ χ n q.2 - 1) :=
      ((contDiff_timeCutOff (hseq_pos n) (hseq_lt n)).continuous.comp continuous_snd).sub
        continuous_const
    exact ((hχ_cont.measurable.smul hf₀_sm.measurable).eNorm).pow_const p.toReal
  have hFn_le : ∀ n, Fn n ≤ᵐ[cylinderMeasure d T] bnd := fun n ↦ ae_of_all _ fun q ↦ by
    have hbd1 : |χ n q.2 - 1| ≤ 1 := abs_le.mpr
      ⟨by linarith [timeCutOff_nonneg (hseq_pos n) (hseq_lt n) q.2],
       by linarith [timeCutOff_le_one (hseq_pos n) (hseq_lt n) q.2]⟩
    refine ENNReal.rpow_le_rpow ?_ hp_pos.le
    rw [eNorm_smul, Real.eNorm_eq_ofReal_abs]
    calc ENNReal.ofReal |χ n q.2 - 1| * ‖f₀ q‖ₑ
        ≤ 1 * ‖f₀ q‖ₑ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_one.mpr hbd1) bot_le
      _ = ‖f₀ q‖ₑ := one_mul _
  have hbnd_top : ∫⁻ q, bnd q ∂cylinderMeasure d T ≠ ⊤ := by
    intro htop
    have hf₀_mem : MemLp f₀ p (cylinderMeasure d T) := MemLp.ae_eq hf₀_ae hf
    have h_eq : eLpNorm f₀ p (cylinderMeasure d T) =
        (∫⁻ q, bnd q ∂cylinderMeasure d T) ^ (1 / p.toReal) := by
      rw [eLpNorm_eq_eLpNorm' hp0 hp_top hf₀_sm.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm]
    have h_lt := hf₀_mem.eLpNorm_lt_top
    rw [h_eq, htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at h_lt
    exact lt_irrefl ⊤ h_lt
  have hcyl_mem : ∀ᵐ q ∂cylinderMeasure d T, q ∈ cylinderSet d T := by
    rw [cylinderMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_cylinderSet d T)
  have h_ae_lim : ∀ᵐ q ∂cylinderMeasure d T, Tendsto (fun n ↦ Fn n q) atTop (𝓝 0) := by
    filter_upwards [hcyl_mem] with q hq
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hq.2.1 (sub_pos.mpr hq.2.2))
    refine tendsto_const_nhds.congr' (Eventually.mono (eventually_ge_atTop N) fun n hn ↦ ?_)
    have h1n : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hle1 : seq n ≤ q.2 :=
      (min_le_right _ _).trans (h1n.trans (hN.le.trans (min_le_left _ _)))
    have hle2 : q.2 ≤ T - seq n := by
      have h2 : seq n ≤ T - q.2 :=
        (min_le_right _ _).trans (h1n.trans (hN.le.trans (min_le_right _ _)))
      linarith
    have hχ1 : χ n q.2 = 1 := timeCutOff_eq_one (hseq_pos n) (hseq_lt n) hle1 hle2
    simp [Fn, hχ1, ENNReal.zero_rpow_of_pos hp_pos]
  have h_tend := tendsto_lintegral_of_dominated_convergence bnd hFn_meas hFn_le hbnd_top h_ae_lim
  simp only [lintegral_zero] at h_tend
  have hη : (0 : ℝ≥0∞) < (ENNReal.ofReal tol) ^ p.toReal :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr htol) ENNReal.ofReal_ne_top
  obtain ⟨n, hn⟩ := (eventually_atTop.mp ((tendsto_order.1 h_tend).2 _ hη))
  refine ⟨seq n, hseq_pos n, hseq_lt n, ?_⟩
  have hle_p : ∫⁻ q, Fn n q ∂cylinderMeasure d T ≤ (ENNReal.ofReal tol) ^ p.toReal :=
    (hn n le_rfl).le
  have hFn_asm : AEStronglyMeasurable (fun q ↦ (χ n q.2 - 1) • f₀ q) (cylinderMeasure d T) :=
    (((contDiff_timeCutOff (hseq_pos n) (hseq_lt n)).continuous.comp continuous_snd).sub
      continuous_const).aestronglyMeasurable.smul hf₀_sm.aestronglyMeasurable
  have h_ae_eq : (fun q ↦ χ n q.2 • f q - f q) =ᵐ[cylinderMeasure d T]
      fun q ↦ (χ n q.2 - 1) • f₀ q := by
    filter_upwards [hf₀_ae] with q hq
    rw [hq, sub_smul, one_smul]
  rw [eLpNorm_congr_ae h_ae_eq, eLpNorm_eq_eLpNorm' hp0 hp_top hFn_asm,
    eLpNorm'_eq_lintegral_eNorm]
  refine ENNReal.toReal_le_of_le_ofReal htol.le ?_
  calc (∫⁻ q, Fn n q ∂cylinderMeasure d T) ^ (1 / p.toReal)
      ≤ ((ENNReal.ofReal tol) ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hle_p (one_div_nonneg.mpr hp_pos.le)
    _ = ENNReal.ofReal tol := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

lemma cylPartialDeriv_mul_timeCutOff {d : ℕ} {T ε : ℝ} (hε : 0 < ε) (h2 : ε < T / 2)
    {φ : Euc d × ℝ → ℝ} (hφ : IsCylinderContDiff T 1 φ) (i : Fin d) (q : Euc d × ℝ) :
    cylPartialDeriv i (fun p ↦ φ p * timeCutOff T ε hε h2 p.2) q =
      timeCutOff T ε hε h2 q.2 * cylPartialDeriv i φ q := by
  rcases q with ⟨x, t⟩
  dsimp only [cylPartialDeriv]
  have hdφ : DifferentiableAt ℝ (fun y ↦ φ (y, t)) x :=
    ((hφ.1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) x
  have hmul : HasFDerivAt (fun y : Euc d ↦ φ (y, t) * timeCutOff T ε hε h2 t)
      (timeCutOff T ε hε h2 t • fderiv ℝ (fun y ↦ φ (y, t)) x) x := by
    simpa [smul_comm] using hdφ.hasFDerivAt.mul_const (timeCutOff T ε hε h2 t)
  rw [partialDeriv, partialDeriv, hmul.fderiv]
  simp only [smul_apply, smul_eq_mul]

lemma cylGrad_mul_timeCutOff {d : ℕ} {T ε : ℝ} (hε : 0 < ε) (h2 : ε < T / 2)
    {φ : Euc d × ℝ → ℝ} (hφ : IsCylinderContDiff T 1 φ) (q : Euc d × ℝ) :
    cylGrad (fun p ↦ φ p * timeCutOff T ε hε h2 p.2) q =
      timeCutOff T ε hε h2 q.2 • cylGrad φ q := by
  ext i
  rw [cylGrad, PiLp.smul_apply, smul_eq_mul, cylGrad,
    gradient_apply_eq_partialDeriv, gradient_apply_eq_partialDeriv]
  exact cylPartialDeriv_mul_timeCutOff hε h2 hφ i q

private lemma continuous_cylGrad_of_one {d : ℕ} {T : ℝ} {g : Euc d × ℝ → ℝ}
    (hg : IsCylinderContDiff T 1 g) : Continuous (cylGrad g) := by
  have h_eq : cylGrad g = fun q ↦
      (InnerProductSpace.toDual ℝ (Euc d)).symm
        ((fderiv ℝ g q).comp ((ContinuousLinearMap.id ℝ (Euc d)).prod 0)) := by
    funext ⟨x, t⟩
    have hsub : HasFDerivAt (fun y : Euc d ↦ (y, t))
        ((ContinuousLinearMap.id ℝ (Euc d)).prod 0) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
    have hfd := ((hg.1.differentiable (by simp) (x, t)).hasFDerivAt.comp x hsub).fderiv
    change fderiv ℝ (fun y : Euc d ↦ g (y, t)) x = _ at hfd
    simp [cylGrad, gradient, hfd]
  rw [h_eq]
  exact (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
    ((hg.1.continuous_fderiv (by simp)).clm_comp continuous_const)

lemma isCylinderContDiff_one_memCylinderSpaceW1p {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞)
    {g : Euc d × ℝ → ℝ} (hg : IsCylinderContDiff T 1 g) :
    MemCylinderSpaceW1p T p g ∧ cylWeakGrad T g =ᵐ[cylinderMeasure d T] cylGrad g := by
  have hK : IsCompact (closure (unitCube d) ×ˢ Set.Icc 0 T) :=
    IsCompact.prod (isCompact_closure_unitCube d) isCompact_Icc
  obtain ⟨Mg, hMg_mem⟩ := hK.exists_bound_of_continuousOn hg.1.continuous.continuousOn
  have hgrad_cont : Continuous (cylGrad g) := continuous_cylGrad_of_one hg
  obtain ⟨Mdg, hMdg_mem⟩ := hK.exists_bound_of_continuousOn hgrad_cont.continuousOn
  have hcyl_mem : ∀ᵐ q ∂cylinderMeasure d T, q ∈ cylinderSet d T := by
    rw [cylinderMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_cylinderSet d T)
  have hg_mem : MemLp g p (cylinderMeasure d T) := by
    refine MemLp.of_bound hg.1.continuous.aestronglyMeasurable (max Mg 0) ?_
    filter_upwards [hcyl_mem] with q hq
    exact (hMg_mem q ⟨subset_closure hq.1, ⟨hq.2.1.le, hq.2.2.le⟩⟩).trans (le_max_left _ _)
  have hgrad_mem : MemLp (cylGrad g) p (cylinderMeasure d T) := by
    refine MemLp.of_bound hgrad_cont.aestronglyMeasurable (max Mdg 0) ?_
    filter_upwards [hcyl_mem] with q hq
    exact (hMdg_mem q ⟨subset_closure hq.1, ⟨hq.2.1.le, hq.2.2.le⟩⟩).trans (le_max_left _ _)
  have hwg : HasCylinderWeakGrad T g (cylGrad g) := by
    have hg_int : Integrable g (cylinderMeasure d T) := by
      refine (MemLp.of_bound hg.1.continuous.aestronglyMeasurable (max Mg 0) (p := 1) ?_).integrable
        le_rfl
      filter_upwards [hcyl_mem] with q hq
      exact (hMg_mem q ⟨subset_closure hq.1, ⟨hq.2.1.le, hq.2.2.le⟩⟩).trans (le_max_left _ _)
    have hgrad_int : Integrable (cylGrad g) (cylinderMeasure d T) := by
      refine (MemLp.of_bound hgrad_cont.aestronglyMeasurable (max Mdg 0) (p := 1) ?_).integrable
        le_rfl
      filter_upwards [hcyl_mem] with q hq
      exact (hMdg_mem q ⟨subset_closure hq.1, ⟨hq.2.1.le, hq.2.2.le⟩⟩).trans (le_max_left _ _)
    refine hasCylinderWeakGrad_of_forall_partialDeriv hg_int hgrad_int fun φ hφ i ↦ ?_
    have hφ1 : IsCylinderContDiff T 1 φ := hφ.1.of_le (WithTop.coe_le_coe.mpr le_top)
    have hdphi_cont : Continuous (cylPartialDeriv i φ) := by
      have h_eq : cylPartialDeriv i φ =
          fun q ↦ fderiv ℝ φ q (EuclideanSpace.single i (1 : ℝ), 0) := by
        funext ⟨x, t⟩
        have hsub : HasFDerivAt (fun y : Euc d ↦ (y, t))
            ((ContinuousLinearMap.id ℝ (Euc d)).prod 0) x :=
          (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
        have hfd := ((hφ1.1.differentiable (by simp) (x, t)).hasFDerivAt.comp x hsub).fderiv
        change fderiv ℝ (fun y : Euc d ↦ φ (y, t)) x = _ at hfd
        simp [cylPartialDeriv, partialDeriv, hfd]
      rw [h_eq]
      exact (hφ1.1.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨Mφ, hMφ_mem⟩ := hK.exists_bound_of_continuousOn hφ1.1.continuous.continuousOn
    obtain ⟨Mdphi, hMdphi_mem⟩ := hK.exists_bound_of_continuousOn hdphi_cont.continuousOn
    have hintL : Integrable (fun q ↦ g q * cylPartialDeriv i φ q) (cylinderMeasure d T) := by
      refine (MemLp.of_bound (hg.1.continuous.aestronglyMeasurable.mul
        hdphi_cont.aestronglyMeasurable) (max Mg 0 * max Mdphi 0) (p := 1) ?_).integrable le_rfl
      filter_upwards [hcyl_mem] with q hq
      change ‖g q * cylPartialDeriv i φ q‖ ≤ max Mg 0 * max Mdphi 0
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul
        ((Real.norm_eq_abs _ ▸ hMg_mem q ⟨subset_closure hq.1, ⟨hq.2.1.le, hq.2.2.le⟩⟩).trans
          (le_max_left _ _))
        ((Real.norm_eq_abs _ ▸ hMdphi_mem q ⟨subset_closure hq.1, ⟨hq.2.1.le, hq.2.2.le⟩⟩).trans
          (le_max_left _ _))
        (abs_nonneg _) (by positivity)
    have hintR : Integrable (fun q ↦ φ q * cylGrad g q i) (cylinderMeasure d T) := by
      refine (MemLp.of_bound (hφ1.1.continuous.aestronglyMeasurable.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
          hgrad_cont.aestronglyMeasurable)) (max Mφ 0 * max Mdg 0) (p := 1) ?_).integrable
        le_rfl
      filter_upwards [hcyl_mem] with q hq
      change ‖φ q * cylGrad g q i‖ ≤ max Mφ 0 * max Mdg 0
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul
        ((Real.norm_eq_abs _ ▸ hMφ_mem q ⟨subset_closure hq.1, ⟨hq.2.1.le, hq.2.2.le⟩⟩).trans
          (le_max_left _ _))
        (le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (cylGrad g q) i)
          ((hMdg_mem q ⟨subset_closure hq.1, ⟨hq.2.1.le, hq.2.2.le⟩⟩).trans
            (le_max_left _ _)))
        (abs_nonneg _) (by positivity)
    rw [integral_cylinderSet_eq hintL, integral_cylinderSet_eq hintR, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hgt : IsPeriodicContDiff 1 (fun x ↦ g (x, t)) :=
      ⟨hg.1.comp (contDiff_id.prodMk contDiff_const), fun x k ↦ hg.2 x t k⟩
    have hφt : IsPeriodicContDiff 1 (fun x ↦ φ (x, t)) :=
      ⟨hφ1.1.comp (contDiff_id.prodMk contDiff_const), fun x k ↦ hφ1.2 x t k⟩
    have h_slice := integral_mul_partialDeriv_eq_neg hgt hφt i
    simpa [cylPartialDeriv, cylGrad, gradient_apply_eq_partialDeriv, mul_comm] using h_slice
  exact ⟨⟨hg_mem, _, hgrad_mem, hwg⟩, hwg.cylWeakGrad_ae_eq hT⟩

private lemma integral_finset_sum_cyl {d : ℕ} {T : ℝ} {ι : Type*} (s : Finset ι)
    {F : ι → Euc d × ℝ → ℝ} (hF : ∀ i ∈ s, Integrable (F i) (cylinderMeasure d T)) :
    ∫ q in cylinderSet d T, ∑ i ∈ s, F i q =
      ∑ i ∈ s, ∫ q in cylinderSet d T, F i q := by
  classical
  have hsum_int : ∀ t : Finset ι, (∀ i ∈ t, Integrable (F i) (cylinderMeasure d T)) →
      Integrable (fun q ↦ ∑ i ∈ t, F i q) (cylinderMeasure d T) := fun t ht ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert b t hb ih =>
      have hb' := ht b (Finset.mem_insert_self b t)
      have ht' : ∀ i ∈ t, Integrable (F i) (cylinderMeasure d T) :=
        fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      have h_eq : (fun q ↦ ∑ i ∈ insert b t, F i q) = F b + fun q ↦ ∑ i ∈ t, F i q := by
        funext q; simp only [Finset.sum_insert hb, Pi.add_apply]
      rw [h_eq]
      exact hb'.add (ih ht')
  simp only [setIntegral_cylinderSet_eq_cylinder]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have has : a ∈ insert a s := Finset.mem_insert_self a s
    have hsub : ∀ i ∈ s, Integrable (F i) (cylinderMeasure d T) :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using
      (integral_add (hF a has) (hsum_int s hsub)).trans (by rw [ih hsub])

lemma exists_isCylinderCompactTest_close_memCylinderSpaceW1p {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ} (hp : 1 ≤ p) {u : Euc d × ℝ → ℝ}
    (hu : MemCylinderSpaceW1p T (ENNReal.ofReal p) u) {tol : ℝ} (htol : 0 < tol) :
    ∃ φ : Euc d × ℝ → ℝ, IsCylinderCompactTest T φ ∧
      evolSpaceW1pNorm d T (ENNReal.ofReal p) (fun q ↦ φ q - u q) < tol := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hu_int : Integrable u (cylinderMeasure d T) := hu.1.integrable hp1
  have hu_pair_asm : AEStronglyMeasurable (fun q ↦ (u q, cylWeakGrad T u q))
      (cylinderMeasure d T) :=
    hu.1.aestronglyMeasurable.prodMk (hu.memLp_grad hT).aestronglyMeasurable
  have hu_pair : MemLp (fun q ↦ (u q, cylWeakGrad T u q)) (ENNReal.ofReal p)
      (cylinderMeasure d T) := by
    refine (eLpNorm_mono_ae hu_pair_asm (g := fun q ↦ ‖u q‖ + ‖cylWeakGrad T u q‖)
      (ae_of_all _ fun q ↦ ?_)).trans_lt ?_
    · rw [Prod.norm_def, Real.norm_eq_abs]
      exact (max_le (le_add_of_nonneg_right (norm_nonneg (cylWeakGrad T u q)))
        (le_add_of_nonneg_left (norm_nonneg (u q)))).trans_eq
        (abs_of_nonneg (add_nonneg (norm_nonneg (u q)) (norm_nonneg (cylWeakGrad T u q)))).symm
    · refine (eLpNorm_add_le hp1 (f := fun q ↦ ‖u q‖)
        (g := fun q ↦ ‖cylWeakGrad T u q‖)).trans_lt ?_
      rw [eLpNorm_norm _ hu.1.aestronglyMeasurable,
        eLpNorm_norm _ (hu.memLp_grad hT).aestronglyMeasurable]
      exact ENNReal.add_lt_top.mpr ⟨hu.1.eLpNorm_lt_top, (hu.memLp_grad hT).eLpNorm_lt_top⟩
  have htol9 : 0 < tol / 9 := by positivity
  obtain ⟨εp, hεp, h2p, hcutp⟩ := tendsto_mul_timeCutOff_eLpNorm hT hp0 hp_top hu_pair htol9
  let χ : ℝ → ℝ := timeCutOff T εp hεp h2p
  have hχ_cont : Continuous (fun q : Euc d × ℝ ↦ χ q.2) :=
    (contDiff_timeCutOff hεp h2p).continuous.comp continuous_snd
  have hχ_bd : ∀ q : Euc d × ℝ, |χ q.2| ≤ 1 := fun q ↦
    abs_le.mpr ⟨by linarith [timeCutOff_nonneg hεp h2p q.2], timeCutOff_le_one hεp h2p q.2⟩
  have hpair_cut_mem : MemLp (fun q ↦ χ q.2 • (u q, cylWeakGrad T u q) - (u q, cylWeakGrad T u q))
      (ENNReal.ofReal p) (cylinderMeasure d T) := by
    refine (eLpNorm_mono_ae ((hχ_cont.aestronglyMeasurable.smul hu_pair_asm).sub hu_pair_asm)
      (g := fun q ↦ (u q, cylWeakGrad T u q)) (ae_of_all _ fun q ↦ ?_)).trans_lt
      hu_pair.eLpNorm_lt_top
    change ‖χ q.2 • (u q, cylWeakGrad T u q) - (u q, cylWeakGrad T u q)‖ ≤
      ‖(u q, cylWeakGrad T u q)‖
    have hsub : χ q.2 • (u q, cylWeakGrad T u q) - (u q, cylWeakGrad T u q) =
        (χ q.2 - 1) • (u q, cylWeakGrad T u q) := by rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have hbd1 : |χ q.2 - 1| ≤ 1 := abs_le.mpr
      ⟨by linarith [timeCutOff_nonneg hεp h2p q.2], by linarith [timeCutOff_le_one hεp h2p q.2]⟩
    exact mul_le_of_le_one_left (norm_nonneg _) hbd1
  have hcut_pair_enn :
      eLpNorm (fun q ↦ χ q.2 • (u q, cylWeakGrad T u q) - (u q, cylWeakGrad T u q))
        (ENNReal.ofReal p) (cylinderMeasure d T) ≤ ENNReal.ofReal (tol / 9) :=
    (ENNReal.ofReal_toReal hpair_cut_mem.eLpNorm_lt_top.ne).symm.trans_le
      (ENNReal.ofReal_le_ofReal hcutp)
  have hcut_u : eLpNorm (fun q ↦ χ q.2 * u q - u q) (ENNReal.ofReal p) (cylinderMeasure d T) ≤
      ENNReal.ofReal (tol / 9) := by
    refine (eLpNorm_mono_ae ((hχ_cont.aestronglyMeasurable.mul hu.1.aestronglyMeasurable).sub
      hu.1.aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)).trans hcut_pair_enn
    simp [Real.norm_eq_abs]
  have hcut_g : eLpNorm (fun q ↦ χ q.2 • cylWeakGrad T u q - cylWeakGrad T u q) (ENNReal.ofReal p)
      (cylinderMeasure d T) ≤ ENNReal.ofReal (tol / 9) := by
    refine (eLpNorm_mono_ae ((hχ_cont.aestronglyMeasurable.smul
      (hu.memLp_grad hT).aestronglyMeasurable).sub (hu.memLp_grad hT).aestronglyMeasurable)
      (ae_of_all _ fun q ↦ ?_)).trans hcut_pair_enn
    simp
  have htol9_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (tol / 9) := ENNReal.ofReal_pos.mpr htol9
  obtain ⟨ρ₁, hρ₁, hconv_vρ⟩ :=
    tendsto_cylVRho_eLpNorm hp1 hp_top hu.1.aestronglyMeasurable hu.1 (ENNReal.ofReal (tol / 9))
      htol9_pos
  obtain ⟨ρ₂, hρ₂, hconv_gρ⟩ :=
    tendsto_cylGradVRho_eLpNorm hT hp1 hp_top hu (ENNReal.ofReal (tol / 9)) htol9_pos
  let ρ := min ρ₁ ρ₂ / 2
  have hρ : 0 < ρ := half_pos (lt_min hρ₁ hρ₂)
  have hρ_v : eLpNorm (cylVRho T ρ u - u) (ENNReal.ofReal p) (cylinderMeasure d T) ≤
      ENNReal.ofReal (tol / 9) :=
    hconv_vρ ρ hρ ((half_lt_self (lt_min hρ₁ hρ₂)).trans_le (min_le_left _ _))
  have hρ_g : eLpNorm (cylGradVRho T ρ u - cylWeakGrad T u) (ENNReal.ofReal p)
      (cylinderMeasure d T) ≤ ENNReal.ofReal (tol / 9) :=
    hconv_gρ ρ hρ ((half_lt_self (lt_min hρ₁ hρ₂)).trans_le (min_le_right _ _))
  obtain ⟨δ₁, hδ₁, hconv_vδ⟩ :=
    tendsto_cylVRhoDelta_eLpNorm hρ hp1 hp_top hu.1 (ENNReal.ofReal (tol / 9)) htol9_pos
  obtain ⟨δ₂, hδ₂, hconv_gδ⟩ :=
    tendsto_cylGrad_cylVRhoDelta_eLpNorm hT hρ hp1 hp_top hu (ENNReal.ofReal (tol / 9)) htol9_pos
  let δ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
  have hδ_v : eLpNorm (cylVRhoDelta T ρ δ hδ u - cylVRho T ρ u) (ENNReal.ofReal p)
      (cylinderMeasure d T) ≤ ENNReal.ofReal (tol / 9) :=
    hconv_vδ δ hδ ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _))
  have hδ_g : eLpNorm (cylGrad (cylVRhoDelta T ρ δ hδ u) - cylGradVRho T ρ u) (ENNReal.ofReal p)
      (cylinderMeasure d T) ≤ ENNReal.ofReal (tol / 9) :=
    hconv_gδ δ hδ ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _))
  let φ₀ := cylVRhoDelta T ρ δ hδ u
  have hφ₀_cd : IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) φ₀ :=
    isCylinderContDiff_cylVRhoDelta hρ hδ hu_int
  let φ : Euc d × ℝ → ℝ := fun q ↦ φ₀ q * χ q.2
  have hφ_test : IsCylinderCompactTest T φ := isCylinderCompactTest_mul_timeCutOff hεp h2p hφ₀_cd
  have hφ_cd1 : IsCylinderContDiff T 1 φ := hφ_test.1.of_le (WithTop.coe_le_coe.mpr le_top)
  have hφ₀_cd1 : IsCylinderContDiff T 1 φ₀ := hφ₀_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨hφ_w1p, hφ_g_ae⟩ :=
    isCylinderContDiff_one_memCylinderSpaceW1p hT (ENNReal.ofReal p) hφ_cd1
  obtain ⟨hφ₀_w1p, _⟩ := isCylinderContDiff_one_memCylinderSpaceW1p hT (ENNReal.ofReal p) hφ₀_cd1
  have hφ₀_g_cont : Continuous (cylGrad φ₀) := continuous_cylGrad_of_one hφ₀_cd1
  obtain ⟨_, hρ_v_asm, _⟩ := memLp_cylVRho hρ hp1 hp_top hu.1.aestronglyMeasurable hu.1
  obtain ⟨_, hρ_g_asm, _⟩ := memLp_cylGradVRho hT hρ hp1 hp_top hu
  have hval_le : (eLpNorm (fun q ↦ φ q - u q) (ENNReal.ofReal p) (cylinderMeasure d T)).toReal ≤
      tol / 3 := by
    let A₁ : Euc d × ℝ → ℝ := fun q ↦ χ q.2 * (φ₀ q - cylVRho T ρ u q)
    let A₂ : Euc d × ℝ → ℝ := fun q ↦ χ q.2 * (cylVRho T ρ u q - u q)
    let A₃ : Euc d × ℝ → ℝ := fun q ↦ χ q.2 * u q - u q
    have ha1 : AEStronglyMeasurable A₁ (cylinderMeasure d T) :=
      hχ_cont.aestronglyMeasurable.mul (hφ₀_cd1.1.continuous.aestronglyMeasurable.sub hρ_v_asm)
    have ha2 : AEStronglyMeasurable A₂ (cylinderMeasure d T) :=
      hχ_cont.aestronglyMeasurable.mul (hρ_v_asm.sub hu.1.aestronglyMeasurable)
    have hsplit : (fun q ↦ φ q - u q) = (A₁ + A₂) + A₃ := by
      funext q; dsimp only [A₁, A₂, A₃, Pi.add_apply, φ]; ring
    have hle1 : eLpNorm A₁ (ENNReal.ofReal p) (cylinderMeasure d T) ≤ ENNReal.ofReal (tol / 9) := by
      refine (eLpNorm_mono_ae ha1 (g := cylVRhoDelta T ρ δ hδ u - cylVRho T ρ u)
        (ae_of_all _ fun q ↦ ?_)).trans hδ_v
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ_bd q)
    have hle2 : eLpNorm A₂ (ENNReal.ofReal p) (cylinderMeasure d T) ≤ ENNReal.ofReal (tol / 9) := by
      refine (eLpNorm_mono_ae ha2 (g := cylVRho T ρ u - u) (ae_of_all _ fun q ↦ ?_)).trans hρ_v
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ_bd q)
    have h_enn : eLpNorm (fun q ↦ φ q - u q) (ENNReal.ofReal p) (cylinderMeasure d T) ≤
        ENNReal.ofReal (tol / 3) := by
      rw [hsplit]
      refine (eLpNorm_add_le hp1 (f := A₁ + A₂) (g := A₃)).trans ?_
      refine (add_le_add (eLpNorm_add_le hp1 (f := A₁) (g := A₂)) le_rfl).trans ?_
      refine (add_le_add (add_le_add hle1 hle2) hcut_u).trans_eq ?_
      rw [← ENNReal.ofReal_add htol9.le htol9.le, ← ENNReal.ofReal_add (by positivity) htol9.le]
      congr 1; ring
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h_enn
  have hgrad_le : (eLpNorm (cylWeakGrad T (fun q ↦ φ q - u q)) (ENNReal.ofReal p)
      (cylinderMeasure d T)).toReal ≤ tol / 3 := by
    have hwg_eq : cylWeakGrad T (fun q ↦ φ q - u q) =ᵐ[cylinderMeasure d T]
        fun q ↦ χ q.2 • cylGrad φ₀ q - cylWeakGrad T u q := by
      filter_upwards [cylWeakGrad_sub_ae_eq hT hφ_w1p hu, hφ_g_ae] with q hq1 hq2
      rw [hq1, hq2, cylGrad_mul_timeCutOff hεp h2p hφ₀_cd1 q]
    rw [eLpNorm_congr_ae hwg_eq]
    let B₁ : Euc d × ℝ → Euc d := fun q ↦ χ q.2 • (cylGrad φ₀ q - cylGradVRho T ρ u q)
    let B₂ : Euc d × ℝ → Euc d := fun q ↦ χ q.2 • (cylGradVRho T ρ u q - cylWeakGrad T u q)
    let B₃ : Euc d × ℝ → Euc d := fun q ↦ χ q.2 • cylWeakGrad T u q - cylWeakGrad T u q
    have ha1 : AEStronglyMeasurable B₁ (cylinderMeasure d T) :=
      hχ_cont.aestronglyMeasurable.smul (hφ₀_g_cont.aestronglyMeasurable.sub hρ_g_asm)
    have ha2 : AEStronglyMeasurable B₂ (cylinderMeasure d T) :=
      hχ_cont.aestronglyMeasurable.smul (hρ_g_asm.sub (hu.memLp_grad hT).aestronglyMeasurable)
    have hsplit : (fun q ↦ χ q.2 • cylGrad φ₀ q - cylWeakGrad T u q) = (B₁ + B₂) + B₃ := by
      funext q; simp only [B₁, B₂, B₃, Pi.add_apply, smul_sub]; abel
    have hle1 : eLpNorm B₁ (ENNReal.ofReal p) (cylinderMeasure d T) ≤ ENNReal.ofReal (tol / 9) := by
      refine (eLpNorm_mono_ae ha1 (g := cylGrad (cylVRhoDelta T ρ δ hδ u) - cylGradVRho T ρ u)
        (ae_of_all _ fun q ↦ ?_)).trans hδ_g
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bd q)
    have hle2 : eLpNorm B₂ (ENNReal.ofReal p) (cylinderMeasure d T) ≤ ENNReal.ofReal (tol / 9) := by
      refine (eLpNorm_mono_ae ha2 (g := cylGradVRho T ρ u - cylWeakGrad T u)
        (ae_of_all _ fun q ↦ ?_)).trans hρ_g
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bd q)
    have h_enn : eLpNorm (fun q ↦ χ q.2 • cylGrad φ₀ q - cylWeakGrad T u q) (ENNReal.ofReal p)
        (cylinderMeasure d T) ≤ ENNReal.ofReal (tol / 3) := by
      rw [hsplit]
      refine (eLpNorm_add_le hp1 (f := B₁ + B₂) (g := B₃)).trans ?_
      refine (add_le_add (eLpNorm_add_le hp1 (f := B₁) (g := B₂)) le_rfl).trans ?_
      refine (add_le_add (add_le_add hle1 hle2) hcut_g).trans_eq ?_
      rw [← ENNReal.ofReal_add htol9.le htol9.le, ← ENNReal.ofReal_add (by positivity) htol9.le]
      congr 1; ring
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h_enn
  refine ⟨φ, hφ_test, ?_⟩
  dsimp only [evolSpaceW1pNorm]
  linarith

private lemma memLp_coord_cyl {d : ℕ} {T : ℝ} {p : ENNReal} (i : Fin d)
    {v : Euc d × ℝ → Euc d} (hv : MemLp v p (cylinderMeasure d T)) :
    MemLp (fun q ↦ v q i) p (cylinderMeasure d T) :=
  (eLpNorm_mono_ae
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
      hv.aestronglyMeasurable) (g := v)
    (ae_of_all _ fun q ↦ PiLp.norm_apply_le (v q) i)).trans_lt hv.eLpNorm_lt_top

private lemma opNorm_mul_real_le_one : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_mul_le ℝ ℝ

lemma memCylinderSpaceW1p_integral_inner_eq_neg_mul_cylSpatialDiv {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ} (hp : 1 < p) {u : Euc d × ℝ → ℝ}
    (hu : MemCylinderSpaceW1p T (ENNReal.ofReal p) u) {F : Euc d × ℝ → Euc d}
    (hF : IsCylinderContDiff T 1 F) :
    ∫ q in cylinderSet d T, ⟪cylWeakGrad T u q, F q⟫_ℝ =
      - ∫ q in cylinderSet d T, u q * cylSpatialDiv F q := by
  have hpq : p.HolderConjugate p.conjExponent := holderConjugate_conjExponent hp
  have hq1 : 1 ≤ p.conjExponent := (one_lt_conjExponent hp).le
  let g := cylWeakGrad T u
  have hg_mem : MemLp g (ENNReal.ofReal p) (cylinderMeasure d T) := hu.memLp_grad hT
  have hcomp_eq : ∀ i : Fin d,
      ∫ q in cylinderSet d T, F q i * g q i =
        - ∫ q in cylinderSet d T, u q * cylPartialDeriv i (fun p ↦ F p i) q := fun i ↦ by
    let Fi : Euc d × ℝ → ℝ := fun q ↦ F q i
    have hFi_cd : IsCylinderContDiff T 1 Fi := by
      refine ⟨?_, fun x t k ↦ by simp [Fi, hF.2 x t k]⟩
      have h_eq : Fi = fun q ↦ innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) (F q) := by
        funext q; simp [Fi, innerSL_apply_apply, PiLp.inner_apply, EuclideanSpace.single]
      rw [h_eq]
      exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp hF.1
    obtain ⟨hFi_w1p, hFi_g⟩ := isCylinderContDiff_one_memCylinderSpaceW1p hT
      (ENNReal.ofReal p.conjExponent) hFi_cd
    have hgi_mem : MemLp (fun q ↦ g q i) (ENNReal.ofReal p) (cylinderMeasure d T) :=
      memLp_coord_cyl i hg_mem
    have hdFi_eq : ∀ q, cylPartialDeriv i (fun p ↦ F p i) q = cylGrad Fi q i :=
      fun q ↦ (gradient_apply_eq_partialDeriv _ _ _).symm
    have hgradFi_mem : MemLp (fun q ↦ cylGrad Fi q i) (ENNReal.ofReal p.conjExponent)
        (cylinderMeasure d T) :=
      memLp_coord_cyl i (MemLp.ae_eq hFi_g (hFi_w1p.memLp_grad hT))
    suffices hsum : (∫ q in cylinderSet d T, F q i * g q i) +
        (∫ q in cylinderSet d T, u q * cylPartialDeriv i (fun p ↦ F p i) q) = 0 by linarith
    refine eq_zero_of_abs_le_eps fun α hα ↦ ?_
    let M : ℝ := (eLpNorm u (ENNReal.ofReal p) (cylinderMeasure d T)).toReal +
      (eLpNorm (fun q ↦ g q i) (ENNReal.ofReal p) (cylinderMeasure d T)).toReal + 1
    have hM_pos : 0 < M := by positivity
    have hMu : (eLpNorm u (ENNReal.ofReal p) (cylinderMeasure d T)).toReal ≤ M := by
      dsimp only [M]; linarith [ENNReal.toReal_nonneg (a := eLpNorm (fun q ↦ g q i)
        (ENNReal.ofReal p) (cylinderMeasure d T))]
    have hMg : (eLpNorm (fun q ↦ g q i) (ENNReal.ofReal p) (cylinderMeasure d T)).toReal ≤ M := by
      dsimp only [M]; linarith [ENNReal.toReal_nonneg (a := eLpNorm u (ENNReal.ofReal p)
        (cylinderMeasure d T))]
    let tol : ℝ := α / (2 * M)
    have htol : 0 < tol := div_pos hα (by positivity)
    obtain ⟨φ, hφ_test, hφ_close⟩ :=
      exists_isCylinderCompactTest_close_memCylinderSpaceW1p hT hq1 hFi_w1p htol
    have hφ1 : IsCylinderContDiff T 1 φ := hφ_test.1.of_le (WithTop.coe_le_coe.mpr le_top)
    obtain ⟨hφ_w1p, hφ_g⟩ := isCylinderContDiff_one_memCylinderSpaceW1p hT
      (ENNReal.ofReal p.conjExponent) hφ1
    have hdphi_eq : ∀ q, cylPartialDeriv i φ q = cylGrad φ q i :=
      fun q ↦ (gradient_apply_eq_partialDeriv _ _ _).symm
    have hgradφ_mem : MemLp (fun q ↦ cylGrad φ q i) (ENNReal.ofReal p.conjExponent)
        (cylinderMeasure d T) :=
      memLp_coord_cyl i (MemLp.ae_eq hφ_g (hφ_w1p.memLp_grad hT))
    have hibp : (∫ q in cylinderSet d T, φ q * g q i) +
        (∫ q in cylinderSet d T, u q * cylPartialDeriv i φ q) = 0 := by
      have h0 := (hu.hasCylinderWeakGrad hT).integral_mul_cylPartialDeriv hφ_test i
      linarith
    have h_diff1 : |(∫ q in cylinderSet d T, F q i * g q i) -
        (∫ q in cylinderSet d T, φ q * g q i)| ≤ M * tol := by
      have hle := integral_diff_bilin_cyl_le (ContinuousLinearMap.mul ℝ ℝ) hpq.symm
        hFi_w1p.1 hφ_w1p.1 hgi_mem hgi_mem
      have h_sub_g : (fun z ↦ g z i - g z i) = 0 := by funext z; simp
      have h_sub_f : (eLpNorm (fun z ↦ Fi z - φ z) (ENNReal.ofReal p.conjExponent)
          (cylinderMeasure d T)).toReal ≤ tol := by
        have h_ae : (fun z ↦ Fi z - φ z) = -(fun z ↦ φ z - Fi z) := by
          funext z; dsimp only [Pi.neg_apply]; ring
        rw [h_ae, eLpNorm_neg]
        have hnonneg : 0 ≤ (eLpNorm (cylWeakGrad T (fun q ↦ φ q - Fi q))
            (ENNReal.ofReal p.conjExponent) (cylinderMeasure d T)).toReal := ENNReal.toReal_nonneg
        have hspec : evolSpaceW1pNorm d T (ENNReal.ofReal p.conjExponent) (fun q ↦ φ q - Fi q) <
            tol := hφ_close
        dsimp only [evolSpaceW1pNorm] at hspec
        linarith
      rw [h_sub_g, eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero] at hle
      refine hle.trans ?_
      calc ‖ContinuousLinearMap.mul ℝ ℝ‖ *
            (eLpNorm (fun z ↦ Fi z - φ z) (ENNReal.ofReal p.conjExponent)
              (cylinderMeasure d T)).toReal *
            (eLpNorm (fun q ↦ g q i) (ENNReal.ofReal p) (cylinderMeasure d T)).toReal
          ≤ 1 * tol * M :=
            mul_le_mul (mul_le_mul opNorm_mul_real_le_one h_sub_f ENNReal.toReal_nonneg
              (by positivity)) hMg ENNReal.toReal_nonneg (by positivity)
        _ = M * tol := by ring
    have h_diff2 : |(∫ q in cylinderSet d T, u q * cylPartialDeriv i (fun p ↦ F p i) q) -
        (∫ q in cylinderSet d T, u q * cylPartialDeriv i φ q)| ≤ M * tol := by
      simp_rw [hdFi_eq, hdphi_eq]
      have hle := integral_diff_bilin_cyl_le (ContinuousLinearMap.mul ℝ ℝ) hpq
        hu.1 hu.1 hgradFi_mem hgradφ_mem
      have h_sub_u : (fun z ↦ u z - u z) = 0 := by funext z; simp
      have h_sub_df : (eLpNorm (fun z ↦ cylGrad Fi z i - cylGrad φ z i)
          (ENNReal.ofReal p.conjExponent) (cylinderMeasure d T)).toReal ≤ tol := by
        have h_ae : cylWeakGrad T (fun q ↦ φ q - Fi q) =ᵐ[cylinderMeasure d T]
            fun q ↦ cylGrad φ q - cylGrad Fi q := by
          filter_upwards [cylWeakGrad_sub_ae_eq hT hφ_w1p hFi_w1p, hφ_g, hFi_g] with q h1 h2 h3
          rw [h1, h2, h3]
        have h_lt : (eLpNorm (cylWeakGrad T (fun q ↦ φ q - Fi q))
            (ENNReal.ofReal p.conjExponent) (cylinderMeasure d T)).toReal < tol := by
          have hnonneg : 0 ≤ (eLpNorm (fun q ↦ φ q - Fi q)
              (ENNReal.ofReal p.conjExponent) (cylinderMeasure d T)).toReal := ENNReal.toReal_nonneg
          have hspec : evolSpaceW1pNorm d T (ENNReal.ofReal p.conjExponent) (fun q ↦ φ q - Fi q) <
              tol := hφ_close
          dsimp only [evolSpaceW1pNorm] at hspec
          linarith
        have hmem_wg : MemLp (cylWeakGrad T (fun q ↦ φ q - Fi q))
            (ENNReal.ofReal p.conjExponent) (cylinderMeasure d T) :=
          MemLp.ae_eq (cylWeakGrad_sub_ae_eq hT hφ_w1p hFi_w1p).symm
            ((hφ_w1p.memLp_grad hT).sub (hFi_w1p.memLp_grad hT))
        have hmono : eLpNorm (fun z ↦ cylGrad Fi z i - cylGrad φ z i)
            (ENNReal.ofReal p.conjExponent) (cylinderMeasure d T) ≤
            eLpNorm (cylWeakGrad T (fun q ↦ φ q - Fi q))
              (ENNReal.ofReal p.conjExponent) (cylinderMeasure d T) := by
          rw [eLpNorm_congr_ae h_ae]
          refine eLpNorm_mono_ae
            (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
                (continuous_cylGrad_of_one hFi_cd)).sub
              ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
                (continuous_cylGrad_of_one hφ1))).aestronglyMeasurable
            (g := fun q ↦ cylGrad φ q - cylGrad Fi q) (ae_of_all _ fun q ↦ ?_)
          rw [Real.norm_eq_abs, ← neg_sub, abs_neg]
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (cylGrad φ q - cylGrad Fi q) i
        exact (ENNReal.toReal_mono hmem_wg.eLpNorm_lt_top.ne hmono).trans h_lt.le
      rw [h_sub_u, eLpNorm_zero, ENNReal.toReal_zero, mul_zero, zero_mul, zero_add] at hle
      refine hle.trans ?_
      calc ‖ContinuousLinearMap.mul ℝ ℝ‖ *
            (eLpNorm u (ENNReal.ofReal p) (cylinderMeasure d T)).toReal *
            (eLpNorm (fun z ↦ cylGrad Fi z i - cylGrad φ z i)
              (ENNReal.ofReal p.conjExponent) (cylinderMeasure d T)).toReal
          ≤ 1 * M * tol :=
            mul_le_mul (mul_le_mul opNorm_mul_real_le_one hMu ENNReal.toReal_nonneg
              (by positivity)) h_sub_df ENNReal.toReal_nonneg (by positivity)
        _ = M * tol := by ring
    have hsplit : (∫ q in cylinderSet d T, F q i * g q i) +
        (∫ q in cylinderSet d T, u q * cylPartialDeriv i (fun p ↦ F p i) q) =
        ((∫ q in cylinderSet d T, F q i * g q i) - (∫ q in cylinderSet d T, φ q * g q i)) +
        ((∫ q in cylinderSet d T, u q * cylPartialDeriv i (fun p ↦ F p i) q) -
          (∫ q in cylinderSet d T, u q * cylPartialDeriv i φ q)) := by linarith [hibp]
    rw [hsplit]
    calc |(_ - _) + (_ - _)|
        ≤ |(∫ q in cylinderSet d T, F q i * g q i) - (∫ q in cylinderSet d T, φ q * g q i)| +
            |(∫ q in cylinderSet d T, u q * cylPartialDeriv i (fun p ↦ F p i) q) -
              (∫ q in cylinderSet d T, u q * cylPartialDeriv i φ q)| := abs_add_le _ _
      _ ≤ M * tol + M * tol := add_le_add h_diff1 h_diff2
      _ = 2 * M * (α / (2 * M)) := by ring
      _ = α := mul_div_cancel₀ α (by positivity)
  have hF_w1p : ∀ i : Fin d, MemLp (fun q ↦ F q i) (ENNReal.ofReal p.conjExponent)
      (cylinderMeasure d T) := fun i ↦ by
    have h_eq : (fun q ↦ F q i) = fun q ↦ innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) (F q) := by
      funext q; simp [innerSL_apply_apply, PiLp.inner_apply, EuclideanSpace.single]
    have hFi_cd : IsCylinderContDiff T 1 (fun q ↦ F q i) :=
      ⟨by rw [h_eq]; exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp hF.1,
        fun x t k ↦ by simp [hF.2 x t k]⟩
    exact (isCylinderContDiff_one_memCylinderSpaceW1p hT (ENNReal.ofReal p.conjExponent) hFi_cd).1.1
  have h_intL : ∀ i ∈ Finset.univ, Integrable (fun q ↦ F q i * g q i) (cylinderMeasure d T) :=
    fun i _ ↦ integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hpq.symm (hF_w1p i)
      (memLp_coord_cyl i hg_mem)
  have h_intR : ∀ i ∈ Finset.univ, Integrable (fun q ↦ u q * cylPartialDeriv i (fun p ↦ F p i) q)
      (cylinderMeasure d T) := fun i _ ↦ by
    have h_eq : (fun q ↦ F q i) = fun q ↦ innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) (F q) := by
      funext q; simp [innerSL_apply_apply, PiLp.inner_apply, EuclideanSpace.single]
    have hFi_cd : IsCylinderContDiff T 1 (fun q ↦ F q i) :=
      ⟨by rw [h_eq]; exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp hF.1,
        fun x t k ↦ by simp [hF.2 x t k]⟩
    obtain ⟨hFi_w1p, hFi_g⟩ :=
      isCylinderContDiff_one_memCylinderSpaceW1p hT (ENNReal.ofReal p.conjExponent) hFi_cd
    have hdFi_eq : ∀ q, cylPartialDeriv i (fun p ↦ F p i) q =
        cylGrad (fun p ↦ F p i) q i := fun q ↦ (gradient_apply_eq_partialDeriv _ _ _).symm
    simp_rw [hdFi_eq]
    exact integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hpq hu.1
      (memLp_coord_cyl i (MemLp.ae_eq hFi_g (hFi_w1p.memLp_grad hT)))
  have h_lhs_sum : ∫ q in cylinderSet d T, ⟪g q, F q⟫_ℝ =
      ∑ i : Fin d, ∫ q in cylinderSet d T, F q i * g q i := by
    have hfun : (fun q ↦ ⟪g q, F q⟫_ℝ) = fun q ↦ ∑ i : Fin d, F q i * g q i := by
      funext q; simp [PiLp.inner_apply]
    rw [hfun, integral_finset_sum_cyl Finset.univ h_intL]
  have h_rhs_sum : ∫ q in cylinderSet d T, u q * cylSpatialDiv F q =
      ∑ i : Fin d, ∫ q in cylinderSet d T, u q * cylPartialDeriv i (fun p ↦ F p i) q := by
    have hfun : (fun q ↦ u q * cylSpatialDiv F q) =
        fun q ↦ ∑ i : Fin d, u q * cylPartialDeriv i (fun p ↦ F p i) q := by
      funext q; simp [cylSpatialDiv, spatialDiv_apply, cylPartialDeriv, Finset.mul_sum]
    rw [hfun, integral_finset_sum_cyl Finset.univ h_intR]
  rw [h_lhs_sum, h_rhs_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hcomp_eq i

end CylindricalCalculusAndDensity

end Papers.arxiv_2604_00681
