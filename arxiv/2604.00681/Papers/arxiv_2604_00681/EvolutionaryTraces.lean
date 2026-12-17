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

public import Papers.arxiv_2604_00681.EvolutionarySpaces

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Weak Temporal Traces and Smooth Cylinder Mollification

Formalizes weak temporal boundary traces at `t = 0` and `t = T` for parabolic spaces on
`𝕋^d × (0, T)`, used in Section 4 (`Theorem 1.10`) of
*Weak-Strong Uniqueness for Second-Order Mean-Field Games*:

1. `HasInitialTrace` (`t = 0`) and `HasTerminalTrace` (`t = T`) with `torusMeasure`-a.e.
   uniqueness, classical traces for `C^1` cylindrical functions, `ae_eq` congruence, and
   linearity (`add`, `sub`, `neg`, `smul`).
2. Compact-time-cutoff space-time bump mollification (`cylSpaceTimeMoll_prop`) extending both
   `HasInitialTrace` and `HasTerminalTrace` from `C^∞` test functions to all
   `IsCylinderContDiff T 1` test functions.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE
open scoped ContDiff Convolution ENNReal NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Weak Initial and Terminal Traces -/

section WeakTraces

/-- Weak initial trace `f(·, 0) = f₀` on `𝕋^d` tested against `C^∞` cylindrical functions
vanishing at `t = T`. -/
def HasInitialTrace {d : ℕ} (T : ℝ) (f : Euc d × ℝ → ℝ) (f₀ : Euc d → ℝ) : Prop :=
  Integrable f (cylinderMeasure d T) ∧
  Integrable f₀ (torusMeasure d) ∧
  ∃ gt : Euc d × ℝ → ℝ, HasCylinderWeakTimeDeriv T f gt ∧
    ∀ φ : Euc d × ℝ → ℝ, IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      (∀ x : Euc d, φ (x, T) = 0) →
      ∫ p in cylinderSet d T, (f p * cylTimeDeriv φ p + gt p * φ p) =
        - ∫ x in unitCube d, f₀ x * φ (x, 0)

/-- Weak terminal trace `f(·, T) = fT` on `𝕋^d` tested against `C^∞` cylindrical functions
vanishing at `t = 0`. -/
def HasTerminalTrace {d : ℕ} (T : ℝ) (f : Euc d × ℝ → ℝ) (fT : Euc d → ℝ) : Prop :=
  Integrable f (cylinderMeasure d T) ∧
  Integrable fT (torusMeasure d) ∧
  ∃ gt : Euc d × ℝ → ℝ, HasCylinderWeakTimeDeriv T f gt ∧
    ∀ φ : Euc d × ℝ → ℝ, IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      (∀ x : Euc d, φ (x, 0) = 0) →
      ∫ p in cylinderSet d T, (f p * cylTimeDeriv φ p + gt p * φ p) =
        ∫ x in unitCube d, fT x * φ (x, T)

private def traceInitBump (T : ℝ) (hT : 0 < T) : ContDiffBump (0 : ℝ) :=
  ⟨T / 3, 2 * T / 3, by linarith, by linarith⟩

private lemma traceInitBump_at_zero {T : ℝ} (hT : 0 < T) : traceInitBump T hT 0 = 1 := by
  refine (traceInitBump T hT).one_of_mem_closedBall ?_
  simp [traceInitBump]
  linarith

private lemma traceInitBump_at_T {T : ℝ} (hT : 0 < T) : traceInitBump T hT T = 0 := by
  refine Function.notMem_support.mp ?_
  rw [(traceInitBump T hT).support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hT,
    not_lt]
  dsimp [traceInitBump]
  linarith

private def traceTermBump (T : ℝ) (hT : 0 < T) : ContDiffBump T :=
  ⟨T / 3, 2 * T / 3, by linarith, by linarith⟩

private lemma traceTermBump_at_T {T : ℝ} (hT : 0 < T) : traceTermBump T hT T = 1 := by
  refine (traceTermBump T hT).one_of_mem_closedBall ?_
  simp [traceTermBump]
  linarith

private lemma traceTermBump_at_zero {T : ℝ} (hT : 0 < T) : traceTermBump T hT 0 = 0 := by
  refine Function.notMem_support.mp ?_
  rw [(traceTermBump T hT).support_eq, Metric.mem_ball, Real.dist_eq, zero_sub, abs_neg,
    abs_of_pos hT, not_lt]
  dsimp [traceTermBump]
  linarith

private lemma isCylinderContDiff_prod {d : ℕ} {T : ℝ} {ψ : Euc d → ℝ} {θ : ℝ → ℝ}
    (hψ : IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ) :
    IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ ψ p.1 * θ p.2) :=
  ⟨(hψ.1.comp contDiff_fst).mul (hθ.comp contDiff_snd), fun x t k ↦ by simp [hψ.2 x k]⟩

theorem HasInitialTrace.ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T) {f : Euc d × ℝ → ℝ}
    {f₀₁ f₀₂ : Euc d → ℝ} (h₁ : HasInitialTrace T f f₀₁) (h₂ : HasInitialTrace T f f₀₂) :
    f₀₁ =ᵐ[torusMeasure d] f₀₂ := by
  obtain ⟨gt₁, hgt₁, hid₁⟩ := h₁.2.2
  obtain ⟨gt₂, hgt₂, hid₂⟩ := h₂.2.2
  have hgt_eq : gt₁ =ᵐ[cylinderMeasure d T] gt₂ := hgt₁.ae_eq hT hgt₂
  have hint : Integrable (fun x ↦ f₀₁ x - f₀₂ x) (torusMeasure d) := h₁.2.1.sub h₂.2.1
  have hzero : (fun x ↦ f₀₁ x - f₀₂ x) =ᵐ[torusMeasure d] 0 := by
    refine ae_eq_zero_of_integral_periodic_contDiff_mul_eq_zero hint fun ψ hψ ↦ ?_
    let θ := traceInitBump T hT
    let φ : Euc d × ℝ → ℝ := fun p ↦ ψ p.1 * θ p.2
    have hφ : IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) φ :=
      isCylinderContDiff_prod hψ (θ.contDiff (n := (⊤ : ℕ∞)))
    have hφT : ∀ x : Euc d, φ (x, T) = 0 := fun x ↦ by simp [φ, θ, traceInitBump_at_T hT]
    have hφ0 : ∀ x : Euc d, φ (x, 0) = ψ x := fun x ↦ by simp [φ, θ, traceInitBump_at_zero hT]
    have hid_eq : ∫ p in cylinderSet d T, (f p * cylTimeDeriv φ p + gt₁ p * φ p) =
        ∫ p in cylinderSet d T, (f p * cylTimeDeriv φ p + gt₂ p * φ p) := by
      simp_rw [setIntegral_cylinderSet_eq_cylinder]
      refine integral_congr_ae (hgt_eq.mono fun p hp ↦ ?_)
      dsimp only; rw [hp]
    have h1 := hid₁ φ hφ hφT
    have h2 := hid₂ φ hφ hφT
    simp_rw [hφ0] at h1 h2
    have hψ0 : IsPeriodicContDiff 0 ψ := hψ.of_le bot_le
    have hi1 : Integrable (fun x ↦ ψ x * f₀₁ x) (torusMeasure d) := by
      simpa only [smul_eq_mul] using integrable_periodicContDiff_smul hψ0 h₁.2.1
    have hi2 : Integrable (fun x ↦ ψ x * f₀₂ x) (torusMeasure d) := by
      simpa only [smul_eq_mul] using integrable_periodicContDiff_smul hψ0 h₂.2.1
    have hsub_eq : (fun x ↦ ψ x * (f₀₁ x - f₀₂ x)) = fun x ↦ ψ x * f₀₁ x - ψ x * f₀₂ x := by
      funext x; ring
    rw [← torusMeasure_eq, hsub_eq, integral_sub hi1 hi2]
    have hl : (∫ x, ψ x * f₀₁ x ∂torusMeasure d) = ∫ x in unitCube d, f₀₁ x * ψ x := by
      rw [torusMeasure_eq]; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    have hr : (∫ x, ψ x * f₀₂ x ∂torusMeasure d) = ∫ x in unitCube d, f₀₂ x * ψ x := by
      rw [torusMeasure_eq]; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    linarith
  exact hzero.mono fun _ h ↦ sub_eq_zero.mp h

theorem HasTerminalTrace.ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T) {f : Euc d × ℝ → ℝ}
    {fT₁ fT₂ : Euc d → ℝ} (h₁ : HasTerminalTrace T f fT₁) (h₂ : HasTerminalTrace T f fT₂) :
    fT₁ =ᵐ[torusMeasure d] fT₂ := by
  obtain ⟨gt₁, hgt₁, hid₁⟩ := h₁.2.2
  obtain ⟨gt₂, hgt₂, hid₂⟩ := h₂.2.2
  have hgt_eq : gt₁ =ᵐ[cylinderMeasure d T] gt₂ := hgt₁.ae_eq hT hgt₂
  have hint : Integrable (fun x ↦ fT₁ x - fT₂ x) (torusMeasure d) := h₁.2.1.sub h₂.2.1
  have hzero : (fun x ↦ fT₁ x - fT₂ x) =ᵐ[torusMeasure d] 0 := by
    refine ae_eq_zero_of_integral_periodic_contDiff_mul_eq_zero hint fun ψ hψ ↦ ?_
    let θ := traceTermBump T hT
    let φ : Euc d × ℝ → ℝ := fun p ↦ ψ p.1 * θ p.2
    have hφ : IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) φ :=
      isCylinderContDiff_prod hψ (θ.contDiff (n := (⊤ : ℕ∞)))
    have hφ0 : ∀ x : Euc d, φ (x, 0) = 0 := fun x ↦ by simp [φ, θ, traceTermBump_at_zero hT]
    have hφT : ∀ x : Euc d, φ (x, T) = ψ x := fun x ↦ by simp [φ, θ, traceTermBump_at_T hT]
    have hid_eq : ∫ p in cylinderSet d T, (f p * cylTimeDeriv φ p + gt₁ p * φ p) =
        ∫ p in cylinderSet d T, (f p * cylTimeDeriv φ p + gt₂ p * φ p) := by
      simp_rw [setIntegral_cylinderSet_eq_cylinder]
      refine integral_congr_ae (hgt_eq.mono fun p hp ↦ ?_)
      dsimp only; rw [hp]
    have h1 := hid₁ φ hφ hφ0
    have h2 := hid₂ φ hφ hφ0
    simp_rw [hφT] at h1 h2
    have hψ0 : IsPeriodicContDiff 0 ψ := hψ.of_le bot_le
    have hi1 : Integrable (fun x ↦ ψ x * fT₁ x) (torusMeasure d) := by
      simpa only [smul_eq_mul] using integrable_periodicContDiff_smul hψ0 h₁.2.1
    have hi2 : Integrable (fun x ↦ ψ x * fT₂ x) (torusMeasure d) := by
      simpa only [smul_eq_mul] using integrable_periodicContDiff_smul hψ0 h₂.2.1
    have hsub_eq : (fun x ↦ ψ x * (fT₁ x - fT₂ x)) = fun x ↦ ψ x * fT₁ x - ψ x * fT₂ x := by
      funext x; ring
    rw [← torusMeasure_eq, hsub_eq, integral_sub hi1 hi2]
    have hl : (∫ x, ψ x * fT₁ x ∂torusMeasure d) = ∫ x in unitCube d, fT₁ x * ψ x := by
      rw [torusMeasure_eq]; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    have hr : (∫ x, ψ x * fT₂ x ∂torusMeasure d) = ∫ x in unitCube d, fT₂ x * ψ x := by
      rw [torusMeasure_eq]; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    linarith
  exact hzero.mono fun _ h ↦ sub_eq_zero.mp h

theorem HasInitialTrace.hasCylinderWeakTimeDeriv {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : Euc d × ℝ → ℝ} {f₀ : Euc d → ℝ} (h : HasInitialTrace T f f₀) :
    HasCylinderWeakTimeDeriv T f (cylWeakTimeDeriv T f) := by
  obtain ⟨gt, hgt, _⟩ := h.2.2
  exact hgt.congr_ae Filter.EventuallyEq.rfl (hgt.cylWeakTimeDeriv_ae_eq hT).symm

theorem HasTerminalTrace.hasCylinderWeakTimeDeriv {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : Euc d × ℝ → ℝ} {fT : Euc d → ℝ} (h : HasTerminalTrace T f fT) :
    HasCylinderWeakTimeDeriv T f (cylWeakTimeDeriv T f) := by
  obtain ⟨gt, hgt, _⟩ := h.2.2
  exact hgt.congr_ae Filter.EventuallyEq.rfl (hgt.cylWeakTimeDeriv_ae_eq hT).symm

theorem HasInitialTrace.integral_cylWeakTimeDeriv_eq {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : Euc d × ℝ → ℝ} {f₀ : Euc d → ℝ} (h : HasInitialTrace T f f₀) {φ : Euc d × ℝ → ℝ}
    (hφ : IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφT : ∀ x : Euc d, φ (x, T) = 0) :
    ∫ p in cylinderSet d T, (f p * cylTimeDeriv φ p + cylWeakTimeDeriv T f p * φ p) =
      - ∫ x in unitCube d, f₀ x * φ (x, 0) := by
  obtain ⟨gt, hgt, hid⟩ := h.2.2
  have hae : gt =ᵐ[cylinderMeasure d T] cylWeakTimeDeriv T f := (hgt.cylWeakTimeDeriv_ae_eq hT).symm
  rw [← hid φ hφ hφT]
  simp_rw [setIntegral_cylinderSet_eq_cylinder]
  refine integral_congr_ae (hae.mono fun p hp ↦ ?_)
  dsimp only; rw [hp]

theorem HasTerminalTrace.integral_cylWeakTimeDeriv_eq {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : Euc d × ℝ → ℝ} {fT : Euc d → ℝ} (h : HasTerminalTrace T f fT) {φ : Euc d × ℝ → ℝ}
    (hφ : IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφ0 : ∀ x : Euc d, φ (x, 0) = 0) :
    ∫ p in cylinderSet d T, (f p * cylTimeDeriv φ p + cylWeakTimeDeriv T f p * φ p) =
      ∫ x in unitCube d, fT x * φ (x, T) := by
  obtain ⟨gt, hgt, hid⟩ := h.2.2
  have hae : gt =ᵐ[cylinderMeasure d T] cylWeakTimeDeriv T f := (hgt.cylWeakTimeDeriv_ae_eq hT).symm
  rw [← hid φ hφ hφ0]
  simp_rw [setIntegral_cylinderSet_eq_cylinder]
  refine integral_congr_ae (hae.mono fun p hp ↦ ?_)
  dsimp only; rw [hp]

theorem IsCylinderContDiff.hasInitialTrace {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : Euc d × ℝ → ℝ} (hf : IsCylinderContDiff T 1 f) :
    HasInitialTrace T f (fun x ↦ f (x, 0)) := by
  refine ⟨hf.integrable, ((hf.slice 0).of_le bot_le).integrable,
    cylTimeDeriv f, hf.hasCylinderWeakTimeDeriv hT, fun φ hφ hφT ↦ ?_⟩
  have hφ1 : IsCylinderContDiff T 1 φ :=
    hφ.of_le (WithTop.coe_le_coe.mpr (le_top : ((1 : ℕ) : ℕ∞) ≤ ⊤))
  have heq := integral_cylinderSet_mul_cylTimeDeriv_eq hT.le hf hφ1
  simp_rw [hφT, mul_zero, integral_zero, zero_sub] at heq
  exact heq

theorem IsCylinderContDiff.hasTerminalTrace {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : Euc d × ℝ → ℝ} (hf : IsCylinderContDiff T 1 f) :
    HasTerminalTrace T f (fun x ↦ f (x, T)) := by
  refine ⟨hf.integrable, ((hf.slice T).of_le bot_le).integrable,
    cylTimeDeriv f, hf.hasCylinderWeakTimeDeriv hT, fun φ hφ hφ0 ↦ ?_⟩
  have hφ1 : IsCylinderContDiff T 1 φ :=
    hφ.of_le (WithTop.coe_le_coe.mpr (le_top : ((1 : ℕ) : ℕ∞) ≤ ⊤))
  have heq := integral_cylinderSet_mul_cylTimeDeriv_eq hT.le hf hφ1
  simp_rw [hφ0, mul_zero, integral_zero, sub_zero] at heq
  exact heq

theorem HasInitialTrace.congr_ae {d : ℕ} {T : ℝ} {f₁ f₂ : Euc d × ℝ → ℝ} {f₀₁ f₀₂ : Euc d → ℝ}
    (h : HasInitialTrace T f₁ f₀₁) (hf : f₁ =ᵐ[cylinderMeasure d T] f₂)
    (hf₀ : f₀₁ =ᵐ[torusMeasure d] f₀₂) : HasInitialTrace T f₂ f₀₂ := by
  obtain ⟨gt, hgt, hid⟩ := h.2.2
  refine ⟨h.1.congr hf, h.2.1.congr hf₀, gt, hgt.congr_ae hf Filter.EventuallyEq.rfl,
    fun φ hφ hφT ↦ ?_⟩
  have hl : ∫ p in cylinderSet d T, (f₂ p * cylTimeDeriv φ p + gt p * φ p) =
      ∫ p in cylinderSet d T, (f₁ p * cylTimeDeriv φ p + gt p * φ p) := by
    simp_rw [setIntegral_cylinderSet_eq_cylinder]
    exact integral_congr_ae (hf.mono fun p hp ↦ by dsimp only; rw [hp])
  have hr : ∫ x in unitCube d, f₀₂ x * φ (x, 0) = ∫ x in unitCube d, f₀₁ x * φ (x, 0) := by
    simp_rw [← torusMeasure_eq]
    exact integral_congr_ae (hf₀.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hl, hr, hid φ hφ hφT]

theorem HasTerminalTrace.congr_ae {d : ℕ} {T : ℝ} {f₁ f₂ : Euc d × ℝ → ℝ} {fT₁ fT₂ : Euc d → ℝ}
    (h : HasTerminalTrace T f₁ fT₁) (hf : f₁ =ᵐ[cylinderMeasure d T] f₂)
    (hfT : fT₁ =ᵐ[torusMeasure d] fT₂) : HasTerminalTrace T f₂ fT₂ := by
  obtain ⟨gt, hgt, hid⟩ := h.2.2
  refine ⟨h.1.congr hf, h.2.1.congr hfT, gt, hgt.congr_ae hf Filter.EventuallyEq.rfl,
    fun φ hφ hφ0 ↦ ?_⟩
  have hl : ∫ p in cylinderSet d T, (f₂ p * cylTimeDeriv φ p + gt p * φ p) =
      ∫ p in cylinderSet d T, (f₁ p * cylTimeDeriv φ p + gt p * φ p) := by
    simp_rw [setIntegral_cylinderSet_eq_cylinder]
    exact integral_congr_ae (hf.mono fun p hp ↦ by dsimp only; rw [hp])
  have hr : ∫ x in unitCube d, fT₂ x * φ (x, T) = ∫ x in unitCube d, fT₁ x * φ (x, T) := by
    simp_rw [← torusMeasure_eq]
    exact integral_congr_ae (hfT.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hl, hr, hid φ hφ hφ0]

theorem HasInitialTrace.add {d : ℕ} {T : ℝ} {f₁ f₂ : Euc d × ℝ → ℝ} {g₀₁ g₀₂ : Euc d → ℝ}
    (h₁ : HasInitialTrace T f₁ g₀₁) (h₂ : HasInitialTrace T f₂ g₀₂) :
    HasInitialTrace T (fun p ↦ f₁ p + f₂ p) (fun x ↦ g₀₁ x + g₀₂ x) := by
  obtain ⟨gt₁, hgt₁, hid₁⟩ := h₁.2.2
  obtain ⟨gt₂, hgt₂, hid₂⟩ := h₂.2.2
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun p ↦ gt₁ p + gt₂ p, hgt₁.add hgt₂,
    fun φ hφ hφT ↦ ?_⟩
  have hφ0 := hφ.of_le bot_le
  have hφt := hφ.timeDeriv_of_top.of_le bot_le
  have ha : Integrable (fun p ↦ f₁ p * cylTimeDeriv φ p + gt₁ p * φ p) (cylinderMeasure d T) :=
    Integrable.add (by simpa [mul_comm] using integrable_smul_cylinderContDiff h₁.1 hφt)
      (by simpa [mul_comm] using integrable_smul_cylinderContDiff hgt₁.2.1 hφ0)
  have hb : Integrable (fun p ↦ f₂ p * cylTimeDeriv φ p + gt₂ p * φ p) (cylinderMeasure d T) :=
    Integrable.add (by simpa [mul_comm] using integrable_smul_cylinderContDiff h₂.1 hφt)
      (by simpa [mul_comm] using integrable_smul_cylinderContDiff hgt₂.2.1 hφ0)
  have hb1 : Integrable (fun x ↦ g₀₁ x * φ (x, 0)) (torusMeasure d) := by
    simpa [mul_comm] using integrable_periodicContDiff_smul ((hφ.slice 0).of_le bot_le) h₁.2.1
  have hb2 : Integrable (fun x ↦ g₀₂ x * φ (x, 0)) (torusMeasure d) := by
    simpa [mul_comm] using integrable_periodicContDiff_smul ((hφ.slice 0).of_le bot_le) h₂.2.1
  have hl : (fun p ↦ (f₁ p + f₂ p) * cylTimeDeriv φ p + (gt₁ p + gt₂ p) * φ p) =
      fun p ↦ (f₁ p * cylTimeDeriv φ p + gt₁ p * φ p) +
        (f₂ p * cylTimeDeriv φ p + gt₂ p * φ p) := by funext p; ring
  have hr : (fun x ↦ (g₀₁ x + g₀₂ x) * φ (x, 0)) =
      fun x ↦ g₀₁ x * φ (x, 0) + g₀₂ x * φ (x, 0) := by funext x; ring
  simp_rw [setIntegral_cylinderSet_eq_cylinder, ← torusMeasure_eq]
  rw [hl, hr, integral_add ha hb, integral_add hb1 hb2]
  have e1 := hid₁ φ hφ hφT; have e2 := hid₂ φ hφ hφT
  simp_rw [setIntegral_cylinderSet_eq_cylinder, ← torusMeasure_eq] at e1 e2
  linarith

theorem HasInitialTrace.neg {d : ℕ} {T : ℝ} {f : Euc d × ℝ → ℝ} {f₀ : Euc d → ℝ}
    (h : HasInitialTrace T f f₀) :
    HasInitialTrace T (fun p ↦ -f p) (fun x ↦ -f₀ x) := by
  obtain ⟨gt, hgt, hid⟩ := h.2.2
  refine ⟨h.1.neg, h.2.1.neg, fun p ↦ -gt p, hgt.neg, fun φ hφ hφT ↦ ?_⟩
  have hl : (fun p ↦ -f p * cylTimeDeriv φ p + -gt p * φ p) =
      fun p ↦ -(f p * cylTimeDeriv φ p + gt p * φ p) := by funext p; ring
  have hr : (fun x ↦ -f₀ x * φ (x, 0)) = fun x ↦ -(f₀ x * φ (x, 0)) := by funext x; ring
  rw [hl, hr, integral_neg, integral_neg, hid φ hφ hφT, neg_neg]

theorem HasInitialTrace.sub {d : ℕ} {T : ℝ} {f₁ f₂ : Euc d × ℝ → ℝ} {g₀₁ g₀₂ : Euc d → ℝ}
    (h₁ : HasInitialTrace T f₁ g₀₁) (h₂ : HasInitialTrace T f₂ g₀₂) :
    HasInitialTrace T (fun p ↦ f₁ p - f₂ p) (fun x ↦ g₀₁ x - g₀₂ x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem HasInitialTrace.smul {d : ℕ} {T : ℝ} (c : ℝ) {f : Euc d × ℝ → ℝ} {f₀ : Euc d → ℝ}
    (h : HasInitialTrace T f f₀) :
    HasInitialTrace T (fun p ↦ c * f p) (fun x ↦ c * f₀ x) := by
  obtain ⟨gt, hgt, hid⟩ := h.2.2
  refine ⟨h.1.const_mul c, h.2.1.const_mul c, fun p ↦ c * gt p, hgt.smul c, fun φ hφ hφT ↦ ?_⟩
  have hl : (fun p ↦ c * f p * cylTimeDeriv φ p + c * gt p * φ p) =
      fun p ↦ c * (f p * cylTimeDeriv φ p + gt p * φ p) := by funext p; ring
  have hr : (fun x ↦ c * f₀ x * φ (x, 0)) = fun x ↦ c * (f₀ x * φ (x, 0)) := by funext x; ring
  rw [hl, hr, integral_const_mul, integral_const_mul, hid φ hφ hφT, mul_neg]

theorem HasTerminalTrace.add {d : ℕ} {T : ℝ} {f₁ f₂ : Euc d × ℝ → ℝ} {gT₁ gT₂ : Euc d → ℝ}
    (h₁ : HasTerminalTrace T f₁ gT₁) (h₂ : HasTerminalTrace T f₂ gT₂) :
    HasTerminalTrace T (fun p ↦ f₁ p + f₂ p) (fun x ↦ gT₁ x + gT₂ x) := by
  obtain ⟨gt₁, hgt₁, hid₁⟩ := h₁.2.2
  obtain ⟨gt₂, hgt₂, hid₂⟩ := h₂.2.2
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun p ↦ gt₁ p + gt₂ p, hgt₁.add hgt₂,
    fun φ hφ hφ0 ↦ ?_⟩
  have hφ_cd := hφ.of_le bot_le
  have hφt := hφ.timeDeriv_of_top.of_le bot_le
  have ha : Integrable (fun p ↦ f₁ p * cylTimeDeriv φ p + gt₁ p * φ p) (cylinderMeasure d T) :=
    Integrable.add (by simpa [mul_comm] using integrable_smul_cylinderContDiff h₁.1 hφt)
      (by simpa [mul_comm] using integrable_smul_cylinderContDiff hgt₁.2.1 hφ_cd)
  have hb : Integrable (fun p ↦ f₂ p * cylTimeDeriv φ p + gt₂ p * φ p) (cylinderMeasure d T) :=
    Integrable.add (by simpa [mul_comm] using integrable_smul_cylinderContDiff h₂.1 hφt)
      (by simpa [mul_comm] using integrable_smul_cylinderContDiff hgt₂.2.1 hφ_cd)
  have hb1 : Integrable (fun x ↦ gT₁ x * φ (x, T)) (torusMeasure d) := by
    simpa [mul_comm] using integrable_periodicContDiff_smul ((hφ.slice T).of_le bot_le) h₁.2.1
  have hb2 : Integrable (fun x ↦ gT₂ x * φ (x, T)) (torusMeasure d) := by
    simpa [mul_comm] using integrable_periodicContDiff_smul ((hφ.slice T).of_le bot_le) h₂.2.1
  have hl : (fun p ↦ (f₁ p + f₂ p) * cylTimeDeriv φ p + (gt₁ p + gt₂ p) * φ p) =
      fun p ↦ (f₁ p * cylTimeDeriv φ p + gt₁ p * φ p) +
        (f₂ p * cylTimeDeriv φ p + gt₂ p * φ p) := by funext p; ring
  have hr : (fun x ↦ (gT₁ x + gT₂ x) * φ (x, T)) =
      fun x ↦ gT₁ x * φ (x, T) + gT₂ x * φ (x, T) := by funext x; ring
  simp_rw [setIntegral_cylinderSet_eq_cylinder, ← torusMeasure_eq]
  rw [hl, hr, integral_add ha hb, integral_add hb1 hb2]
  have e1 := hid₁ φ hφ hφ0; have e2 := hid₂ φ hφ hφ0
  simp_rw [setIntegral_cylinderSet_eq_cylinder, ← torusMeasure_eq] at e1 e2
  linarith

theorem HasTerminalTrace.neg {d : ℕ} {T : ℝ} {f : Euc d × ℝ → ℝ} {fT : Euc d → ℝ}
    (h : HasTerminalTrace T f fT) :
    HasTerminalTrace T (fun p ↦ -f p) (fun x ↦ -fT x) := by
  obtain ⟨gt, hgt, hid⟩ := h.2.2
  refine ⟨h.1.neg, h.2.1.neg, fun p ↦ -gt p, hgt.neg, fun φ hφ hφ0 ↦ ?_⟩
  have hl : (fun p ↦ -f p * cylTimeDeriv φ p + -gt p * φ p) =
      fun p ↦ -(f p * cylTimeDeriv φ p + gt p * φ p) := by funext p; ring
  have hr : (fun x ↦ -fT x * φ (x, T)) = fun x ↦ -(fT x * φ (x, T)) := by funext x; ring
  rw [hl, hr, integral_neg, integral_neg, hid φ hφ hφ0]

theorem HasTerminalTrace.sub {d : ℕ} {T : ℝ} {f₁ f₂ : Euc d × ℝ → ℝ} {gT₁ gT₂ : Euc d → ℝ}
    (h₁ : HasTerminalTrace T f₁ gT₁) (h₂ : HasTerminalTrace T f₂ gT₂) :
    HasTerminalTrace T (fun p ↦ f₁ p - f₂ p) (fun x ↦ gT₁ x - gT₂ x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem HasTerminalTrace.smul {d : ℕ} {T : ℝ} (c : ℝ) {f : Euc d × ℝ → ℝ} {fT : Euc d → ℝ}
    (h : HasTerminalTrace T f fT) :
    HasTerminalTrace T (fun p ↦ c * f p) (fun x ↦ c * fT x) := by
  obtain ⟨gt, hgt, hid⟩ := h.2.2
  refine ⟨h.1.const_mul c, h.2.1.const_mul c, fun p ↦ c * gt p, hgt.smul c, fun φ hφ hφ0 ↦ ?_⟩
  have hl : (fun p ↦ c * f p * cylTimeDeriv φ p + c * gt p * φ p) =
      fun p ↦ c * (f p * cylTimeDeriv φ p + gt p * φ p) := by funext p; ring
  have hr : (fun x ↦ c * fT x * φ (x, T)) = fun x ↦ c * (fT x * φ (x, T)) := by funext x; ring
  rw [hl, hr, integral_const_mul, integral_const_mul, hid φ hφ hφ0]

end WeakTraces

/-! ### 2. Space-Time Bump Mollification and `C^1` Trace Extension -/

section SpaceTimeMollification

private def cylCutoffBump (T : ℝ) : ContDiffBump (T / 2 : ℝ) :=
  ⟨max T 1 + 1, max T 1 + 2, by positivity, by linarith⟩

private def cylSpaceTimeCutoff {d : ℕ} (T : ℝ) (φ : Euc d × ℝ → ℝ) (p : Euc d × ℝ) : ℝ :=
  cylCutoffBump T p.2 * φ p

private lemma cylSpaceTimeCutoff_contDiff {d : ℕ} {T : ℝ} {n : ℕ∞} {φ : Euc d × ℝ → ℝ}
    (hφ : ContDiff ℝ (n : WithTop ℕ∞) φ) :
    ContDiff ℝ (n : WithTop ℕ∞) (cylSpaceTimeCutoff T φ) :=
  (((cylCutoffBump T).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp contDiff_snd).mul hφ

private lemma cylSpaceTimeCutoff_eq_self {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {φ : Euc d × ℝ → ℝ}
    {x : Euc d} {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ T + 1) :
    cylSpaceTimeCutoff T φ (x, t) = φ (x, t) := by
  have hb : cylCutoffBump T t = 1 := by
    refine (cylCutoffBump T).one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    dsimp [cylCutoffBump]
    constructor <;> linarith [le_max_left T 1, le_max_right T 1]
  change cylCutoffBump T t * φ (x, t) = φ (x, t)
  rw [hb, one_mul]

private def cylSpaceTimeBump (d : ℕ) (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : Euc d × ℝ) :=
  ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩

private def cylSpaceTimeKernel (d : ℕ) (δ : ℝ) (hδ : 0 < δ) : Euc d × ℝ → ℝ :=
  (cylSpaceTimeBump d δ hδ).normed volume

private lemma mem_support_cylSpaceTimeKernel {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {q : Euc d × ℝ}
    (hq : q ∈ Function.support (cylSpaceTimeKernel d δ hδ)) : dist q 0 < δ := by
  have hq' : q ∈ Function.support (cylSpaceTimeBump d δ hδ) := fun h0 ↦
    hq (by simp [cylSpaceTimeKernel, ContDiffBump.normed_def, h0])
  rw [(cylSpaceTimeBump d δ hδ).support_eq, Metric.mem_ball] at hq'
  exact hq'

private lemma cylSpaceTimeCutoff_global_bound {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {φ : Euc d × ℝ → ℝ} (hφ : IsCylinderContDiff T 1 φ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      (∀ p : Euc d × ℝ, |cylSpaceTimeCutoff T φ p| ≤ M₀) ∧
      (∀ p : Euc d × ℝ, |cylTimeDeriv (cylSpaceTimeCutoff T φ) p| ≤ M₀) := by
  let φCut := cylSpaceTimeCutoff T φ
  have hφCut_cd : IsCylinderContDiff T 1 φCut :=
    ⟨cylSpaceTimeCutoff_contDiff hφ.1, fun x t k ↦ by
      simp [φCut, cylSpaceTimeCutoff, hφ.2 x t k]⟩
  have hφCut_t_cd : IsCylinderContDiff T 0 (cylTimeDeriv φCut) :=
    (hφCut_cd.of_le (by exact_mod_cast (by omega : (0 : ℕ) + 1 ≤ 1))).timeDeriv
  let R : ℝ := max T 1 + 3 + T / 2
  have hR : 0 ≤ R := by positivity
  let φ_shift : Euc d × ℝ → ℝ := fun p ↦ φCut (p.1, p.2 - R)
  let φt_shift : Euc d × ℝ → ℝ := fun p ↦ cylTimeDeriv φCut (p.1, p.2 - R)
  have hs1 : IsCylinderContDiff (T + 2 * R) 1 φ_shift :=
    ⟨hφCut_cd.1.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)),
      fun x t k ↦ hφCut_cd.2 x (t - R) k⟩
  have hs2 : IsCylinderContDiff (T + 2 * R) 0 φt_shift :=
    ⟨hφCut_t_cd.1.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)),
      fun x t k ↦ hφCut_t_cd.2 x (t - R) k⟩
  obtain ⟨M₁, hM₁, hbd₁⟩ := hs1.bounded_on_Icc
  obtain ⟨M₂, hM₂, hbd₂⟩ := hs2.bounded_on_Icc
  refine ⟨max M₁ M₂, le_max_of_le_left hM₁, ?_, ?_⟩
  · intro ⟨x, t⟩
    by_cases ht : t ∈ Set.Icc (-R) (T + R)
    · have hmem : t + R ∈ Set.Icc 0 (T + 2 * R) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa [φ_shift] using (hbd₁ x (t + R) hmem).trans (le_max_left M₁ M₂)
    · have hzero : cylCutoffBump T t = 0 := by
        refine Function.notMem_support.mp ?_
        rw [(cylCutoffBump T).support_eq, Metric.mem_ball, Real.dist_eq, not_lt]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        dsimp [cylCutoffBump, R] at ht ⊢
        rcases ht with hlt | hlt
        · exact (neg_le_abs _).trans' (by linarith)
        · exact (le_abs_self _).trans' (by linarith)
      have hz : φCut (x, t) = 0 := by simp [φCut, cylSpaceTimeCutoff, hzero]
      dsimp [φCut] at hz
      rw [hz, abs_zero]
      exact le_max_of_le_left hM₁
  · intro ⟨x, t⟩
    by_cases ht : t ∈ Set.Icc (-R) (T + R)
    · have hmem : t + R ∈ Set.Icc 0 (T + 2 * R) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa [φt_shift] using (hbd₂ x (t + R) hmem).trans (le_max_right M₁ M₂)
    · have hnbhd : cylCutoffBump T =ᶠ[𝓝 t] 0 := by
        have hopen2 : IsOpen (Metric.closedBall (T / 2 : ℝ) (max T 1 + 2 + 1 / 2))ᶜ :=
          isClosed_closedBall.isOpen_compl
        refine Filter.eventually_of_mem (hopen2.mem_nhds ?_) ?_
        · rw [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, not_le]
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
          dsimp [R] at ht
          rcases ht with hlt | hlt
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
          · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
        · intro s hs
          refine Function.notMem_support.mp ?_
          rw [(cylCutoffBump T).support_eq]
          rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hs
          rw [Metric.mem_ball, not_lt]
          dsimp [cylCutoffBump]
          linarith
      have hloc0 : (fun s ↦ φCut (x, s)) =ᶠ[𝓝 t] 0 :=
        hnbhd.mono fun s hs ↦ by simp [φCut, cylSpaceTimeCutoff, hs]
      have hz : cylTimeDeriv φCut (x, t) = 0 := by
        dsimp [cylTimeDeriv]; rw [hloc0.deriv_eq]; simp
      dsimp [φCut] at hz
      rw [hz, abs_zero]
      exact le_max_of_le_right hM₂

/-- Smooth space-time bump approximation preserving spatial `1`-periodicity and converging
pointwise (with bounded `|ψ n|` and `|∂_t ψ n|` globally) to any `C^1` cylindrical test
function `φ` on `closure Q × [0, T]`. -/
theorem cylSpaceTimeMoll_prop {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {φ : Euc d × ℝ → ℝ}
    (hφ : IsCylinderContDiff T 1 φ) :
    ∃ ψ : ℕ → Euc d × ℝ → ℝ,
      (∀ n, IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ n)) ∧
      (∀ p ∈ closure (unitCube d) ×ˢ Set.Icc 0 T,
        Tendsto (fun n ↦ ψ n p) atTop (𝓝 (φ p))) ∧
      (∀ p ∈ closure (unitCube d) ×ˢ Set.Icc 0 T,
        Tendsto (fun n ↦ cylTimeDeriv (ψ n) p) atTop (𝓝 (cylTimeDeriv φ p))) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ p : Euc d × ℝ, |ψ n p| ≤ M ∧ |cylTimeDeriv (ψ n) p| ≤ M) := by
  have : (volume : Measure (Euc d × ℝ)).IsAddLeftInvariant :=
    ⟨fun p ↦ by
      rw [Measure.volume_eq_prod]
      exact ((measurePreserving_add_left volume p.1).prod
        (measurePreserving_add_left volume p.2)).map_eq⟩
  have : (volume : Measure (Euc d × ℝ)).IsNegInvariant := by
    rw [Measure.volume_eq_prod]
    exact ⟨((⟨measurable_neg, Measure.map_neg_eq_self _⟩ : MeasurePreserving Neg.neg
      (volume : Measure (Euc d)) volume).prod
      ⟨measurable_neg, Measure.map_neg_eq_self _⟩).map_eq⟩
  let φCut : Euc d × ℝ → ℝ := cylSpaceTimeCutoff T φ
  have hφCut_cd : IsCylinderContDiff T 1 φCut :=
    ⟨cylSpaceTimeCutoff_contDiff hφ.1, fun x t k ↦ by
      simp [φCut, cylSpaceTimeCutoff, hφ.2 x t k]⟩
  have hφCut_loc : LocallyIntegrable φCut volume := hφCut_cd.1.continuous.locallyIntegrable
  let χ : ℕ → Euc d × ℝ → ℝ := fun n ↦
    cylSpaceTimeKernel d (1 / (2 * ((n : ℝ) + 1))) (by positivity)
  let ψ : ℕ → Euc d × ℝ → ℝ := fun n ↦ χ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φCut
  have hψ_cd : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ n) := fun n ↦ by
    have hK_supp : HasCompactSupport (χ n) :=
      (cylSpaceTimeBump d (1 / (2 * ((n : ℝ) + 1))) (by positivity)).hasCompactSupport_normed
    have hK_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ n) :=
      (cylSpaceTimeBump d (1 / (2 * ((n : ℝ) + 1))) (by positivity)).contDiff_normed
    exact hK_supp.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hK_cd hφCut_loc
  have hψ_per : ∀ n x t k, ψ n (x + intVec k, t) = ψ n (x, t) := fun n x t k ↦ by
    change ∫ q : Euc d × ℝ, χ n q * φCut ((x + intVec k, t) - q) =
      ∫ q : Euc d × ℝ, χ n q * φCut ((x, t) - q)
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    have heq : (x + intVec k, t) - q = ((x, t).1 - q.1 + intVec k, (x, t).2 - q.2) := by
      ext <;> simp [sub_eq_add_neg]; ring
    dsimp only
    rw [heq, hφCut_cd.2 ((x, t).1 - q.1) ((x, t).2 - q.2) k]
    rfl
  obtain ⟨M₀, hM₀, hbd1, hbd2⟩ := cylSpaceTimeCutoff_global_bound hT hφ
  have hφCut_td : ∀ p : Euc d × ℝ, HasDerivAt (fun s ↦ φCut (p.1, s)) (cylTimeDeriv φCut p) p.2 :=
    fun p ↦ ((hφCut_cd.1.comp (contDiff_const.prodMk contDiff_id)).differentiable
      one_ne_zero p.2).hasDerivAt
  have hφCut_t_cd : IsCylinderContDiff T 0 (cylTimeDeriv φCut) :=
    (hφCut_cd.of_le (by exact_mod_cast (by omega : (0 : ℕ) + 1 ≤ 1))).timeDeriv
  have htd_ψ : ∀ n x t, cylTimeDeriv (ψ n) (x, t) =
      ∫ q : Euc d × ℝ, χ n q * cylTimeDeriv φCut (x - q.1, t - q.2) := fun n x t ↦ by
    let δₙ := 1 / (2 * ((n : ℝ) + 1))
    let F : ℝ → Euc d × ℝ → ℝ := fun s q ↦ χ n q * φCut (x - q.1, s - q.2)
    let F' : ℝ → Euc d × ℝ → ℝ := fun s q ↦ χ n q * cylTimeDeriv φCut (x - q.1, s - q.2)
    let bound : Euc d × ℝ → ℝ := fun q ↦ M₀ * χ n q
    have hK_nn : ∀ q, 0 ≤ χ n q := (cylSpaceTimeBump d δₙ (by positivity)).nonneg_normed
    have hK_int : Integrable (χ n) volume :=
      (cylSpaceTimeBump d δₙ (by positivity)).integrable_normed
    have hbound_int : Integrable bound volume := hK_int.const_mul M₀
    have hF_asm : ∀ s, AEStronglyMeasurable (F s) volume := fun s ↦
      ((cylSpaceTimeBump d δₙ (by positivity)).continuous_normed.mul
        (hφCut_cd.1.continuous.comp ((continuous_const.sub continuous_fst).prodMk
          (continuous_const.sub continuous_snd)))).aestronglyMeasurable
    have hF_int : Integrable (F t) volume := by
      refine Integrable.mono' hbound_int (hF_asm t) (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn q), mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd1 _) (hK_nn q)
    have hF'_asm : AEStronglyMeasurable (F' t) volume :=
      ((cylSpaceTimeBump d δₙ (by positivity)).continuous_normed.mul
        (hφCut_t_cd.1.continuous.comp ((continuous_const.sub continuous_fst).prodMk
          (continuous_const.sub continuous_snd)))).aestronglyMeasurable
    have hhas := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (x₀ := t) (s := Set.univ) Filter.univ_mem (Filter.Eventually.of_forall hF_asm)
      hF_int hF'_asm (ae_of_all _ fun q s _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn q), mul_comm]
        exact mul_le_mul_of_nonneg_right (hbd2 _) (hK_nn q))
      hbound_int (ae_of_all _ fun q s _ ↦ by
        have hd1 : HasDerivAt (fun r ↦ φCut (x - q.1, r))
            (cylTimeDeriv φCut (x - q.1, s - q.2)) (s - q.2) :=
          hφCut_td (x - q.1, s - q.2)
        have hd2 := hd1.comp s ((hasDerivAt_id s).sub_const q.2)
        simpa [F, F'] using hd2.const_mul (χ n q))
    change deriv (fun s ↦ ψ n (x, s)) t = ∫ a : Euc d × ℝ, F' t a
    have hfn : (fun s ↦ ψ n (x, s)) = fun s ↦ ∫ a : Euc d × ℝ, F s a := funext fun s ↦ rfl
    rw [hfn]
    exact hhas.2.deriv
  refine ⟨ψ, fun n ↦ ⟨hψ_cd n, hψ_per n⟩, fun p hp ↦ ?_, fun p hp ↦ ?_, M₀, hM₀, ?_⟩
  · have hlim : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |ψ n p - φ p| ≤ ε := fun ε hε ↦ by
      have hct : ContinuousAt φCut p := hφCut_cd.1.continuous.continuousAt
      obtain ⟨η, hη, hη_bd⟩ := Metric.continuousAt_iff.mp hct ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun n hn ↦ ?_⟩
      let δₙ := 1 / (2 * ((n : ℝ) + 1))
      have hδ_lt : δₙ < η := by
        have h1 : (1 / ((n : ℝ) + 1) : ℝ) < η :=
          lt_of_le_of_lt
            (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)) hN
        exact lt_of_le_of_lt (by
          dsimp [δₙ]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)) h1
      have hK_int_one : ∫ q : Euc d × ℝ, χ n q = 1 :=
        (cylSpaceTimeBump d δₙ (by positivity)).integral_normed
      have hK_nn : ∀ q, 0 ≤ χ n q := (cylSpaceTimeBump d δₙ (by positivity)).nonneg_normed
      have hK_int : Integrable (χ n) volume :=
        (cylSpaceTimeBump d δₙ (by positivity)).integrable_normed
      have hφ_eq : φCut p = φ p := cylSpaceTimeCutoff_eq_self hT (by linarith [hp.2.1])
        (by linarith [hp.2.2])
      rw [← hφ_eq, ← mul_one (φCut p), ← hK_int_one]
      have hid : ψ n p - φCut p * ∫ q, χ n q = ∫ q, χ n q * (φCut (p - q) - φCut p) := by
        have hint_a : Integrable (fun q ↦ χ n q * φCut (p - q)) volume :=
          Integrable.mono' (hK_int.const_mul M₀)
            ((cylSpaceTimeBump d δₙ (by positivity)).continuous_normed.mul
              (hφCut_cd.1.continuous.comp
                (continuous_const.sub continuous_id))).aestronglyMeasurable
            (ae_of_all _ fun q ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn q), mul_comm]
              exact mul_le_mul_of_nonneg_right (hbd1 _) (hK_nn q))
        rw [← integral_const_mul]
        dsimp [ψ, convolution_def]
        rw [← integral_sub hint_a (hK_int.const_mul _)]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        simp [mul_sub, mul_comm]
      rw [hid]
      have hnorm : ‖∫ q, χ n q * (φCut (p - q) - φCut p)‖ ≤ ∫ q, χ n q * ε := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (ae_of_all _ fun q ↦ norm_nonneg _) (hK_int.mul_const ε) (ae_of_all _ fun q ↦ ?_))
        dsimp only
        by_cases hq : q ∈ Function.support (χ n)
        · have hdist : dist (p - q) p < η := by
            simpa [dist_eq_norm, sub_sub_cancel_left, norm_neg] using
              (mem_support_cylSpaceTimeKernel (by positivity) hq).trans hδ_lt
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn q)]
          exact mul_le_mul_of_nonneg_left (hη_bd hdist).le (hK_nn q)
        · have hq0 : χ n q = 0 := Function.notMem_support.mp hq
          simp [hq0]
      rw [integral_mul_const, hK_int_one, one_mul] at hnorm
      exact hnorm
    exact Metric.tendsto_atTop.mpr fun ε hε ↦ (hlim (ε / 2) (half_pos hε)).imp fun N hN n hn ↦
      lt_of_le_of_lt (hN n hn) (half_lt_self hε)
  · have hlim : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |cylTimeDeriv (ψ n) p - cylTimeDeriv φ p| ≤ ε :=
      fun ε hε ↦ by
      have hct : ContinuousAt (cylTimeDeriv φCut) p := hφCut_t_cd.1.continuous.continuousAt
      obtain ⟨η, hη, hη_bd⟩ := Metric.continuousAt_iff.mp hct ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun n hn ↦ ?_⟩
      let δₙ := 1 / (2 * ((n : ℝ) + 1))
      have hδ_lt : δₙ < η := by
        have h1 : (1 / ((n : ℝ) + 1) : ℝ) < η :=
          lt_of_le_of_lt
            (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)) hN
        exact lt_of_le_of_lt (by
          dsimp [δₙ]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)) h1
      have hK_int_one : ∫ q : Euc d × ℝ, χ n q = 1 :=
        (cylSpaceTimeBump d δₙ (by positivity)).integral_normed
      have hK_nn : ∀ q, 0 ≤ χ n q := (cylSpaceTimeBump d δₙ (by positivity)).nonneg_normed
      have hK_int : Integrable (χ n) volume :=
        (cylSpaceTimeBump d δₙ (by positivity)).integrable_normed
      have htd_eq : cylTimeDeriv φCut p = cylTimeDeriv φ p := by
        have hnbhd : (fun s ↦ φCut (p.1, s)) =ᶠ[𝓝 p.2] fun s ↦ φ (p.1, s) :=
          Filter.eventually_of_mem
            (Icc_mem_nhds (by linarith [hp.2.1]) (by linarith [hp.2.2]))
            fun s hs ↦ cylSpaceTimeCutoff_eq_self hT hs.1 hs.2
        dsimp [cylTimeDeriv]; rw [hnbhd.deriv_eq]
      rw [← htd_eq, ← mul_one (cylTimeDeriv φCut p), ← hK_int_one]
      have hid : cylTimeDeriv (ψ n) p - cylTimeDeriv φCut p * ∫ q, χ n q =
          ∫ q, χ n q * (cylTimeDeriv φCut (p.1 - q.1, p.2 - q.2) - cylTimeDeriv φCut p) := by
        have hint_a :
            Integrable (fun q ↦ χ n q * cylTimeDeriv φCut (p.1 - q.1, p.2 - q.2)) volume :=
          Integrable.mono' (hK_int.const_mul M₀)
            ((cylSpaceTimeBump d δₙ (by positivity)).continuous_normed.mul
              (hφCut_t_cd.1.continuous.comp ((continuous_const.sub continuous_fst).prodMk
                (continuous_const.sub continuous_snd)))).aestronglyMeasurable
            (ae_of_all _ fun q ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn q), mul_comm]
              exact mul_le_mul_of_nonneg_right (hbd2 _) (hK_nn q))
        rw [htd_ψ n p.1 p.2, ← integral_const_mul, ← integral_sub hint_a (hK_int.const_mul _)]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        simp [mul_sub, mul_comm]
      rw [hid]
      have hnorm : ‖∫ q, χ n q * (cylTimeDeriv φCut (p.1 - q.1, p.2 - q.2) - cylTimeDeriv φCut p)‖ ≤
          ∫ q, χ n q * ε := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (ae_of_all _ fun q ↦ norm_nonneg _) (hK_int.mul_const ε) (ae_of_all _ fun q ↦ ?_))
        dsimp only
        by_cases hq : q ∈ Function.support (χ n)
        · have hdist : dist (p.1 - q.1, p.2 - q.2) p < η := by
            simpa [dist_eq_norm, Prod.norm_def, sub_sub_cancel_left, norm_neg] using
              (mem_support_cylSpaceTimeKernel (by positivity) hq).trans hδ_lt
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn q)]
          exact mul_le_mul_of_nonneg_left (hη_bd hdist).le (hK_nn q)
        · have hq0 : χ n q = 0 := Function.notMem_support.mp hq
          simp [hq0]
      rw [integral_mul_const, hK_int_one, one_mul] at hnorm
      exact hnorm
    exact Metric.tendsto_atTop.mpr fun ε hε ↦ (hlim (ε / 2) (half_pos hε)).imp fun N hN n hn ↦
      lt_of_le_of_lt (hN n hn) (half_lt_self hε)
  · intro n p
    let δₙ := 1 / (2 * ((n : ℝ) + 1))
    have hK_nn : ∀ q, 0 ≤ χ n q := (cylSpaceTimeBump d δₙ (by positivity)).nonneg_normed
    have hK_int : Integrable (χ n) volume :=
      (cylSpaceTimeBump d δₙ (by positivity)).integrable_normed
    have hK_one : ∫ q : Euc d × ℝ, χ n q = 1 :=
      (cylSpaceTimeBump d δₙ (by positivity)).integral_normed
    constructor
    · have h1 : ‖ψ n p‖ ≤ ∫ q, χ n q * M₀ := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (ae_of_all _ fun q ↦ norm_nonneg _) (hK_int.mul_const M₀) (ae_of_all _ fun q ↦ ?_))
        dsimp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn q)]
        exact mul_le_mul_of_nonneg_left (hbd1 _) (hK_nn q)
      rw [integral_mul_const, hK_one, one_mul] at h1
      exact h1
    · have h2 : ‖cylTimeDeriv (ψ n) p‖ ≤ ∫ q, χ n q * M₀ := by
        rw [htd_ψ n p.1 p.2]
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (ae_of_all _ fun q ↦ norm_nonneg _) (hK_int.mul_const M₀) (ae_of_all _ fun q ↦ ?_))
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn q)]
        exact mul_le_mul_of_nonneg_left (hbd2 _) (hK_nn q)
      rw [integral_mul_const, hK_one, one_mul] at h2
      exact h2

private lemma tendsto_integral_trace_shift {d : ℕ} {T : ℝ} (_hT : 0 < T)
    {f gt : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T))
    (hgt : Integrable gt (cylinderMeasure d T)) {φ : Euc d × ℝ → ℝ}
    {ψ : ℕ → Euc d × ℝ → ℝ}
    (hψ_cd : ∀ n, IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ n))
    (hψ_pt : ∀ p ∈ closure (unitCube d) ×ˢ Set.Icc 0 T, Tendsto (fun n ↦ ψ n p) atTop (𝓝 (φ p)))
    (hψ_td : ∀ p ∈ closure (unitCube d) ×ˢ Set.Icc 0 T,
      Tendsto (fun n ↦ cylTimeDeriv (ψ n) p) atTop (𝓝 (cylTimeDeriv φ p)))
    {M : ℝ} (_hM : 0 ≤ M) (hψ_bd : ∀ n, ∀ p : Euc d × ℝ, |ψ n p| ≤ M ∧ |cylTimeDeriv (ψ n) p| ≤ M)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc 0 T) :
    Tendsto (fun n ↦ ∫ p in cylinderSet d T,
      (f p * cylTimeDeriv (fun q ↦ ψ n q - ψ n (q.1, t₀)) p +
        gt p * (ψ n p - ψ n (p.1, t₀)))) atTop
      (𝓝 (∫ p in cylinderSet d T, (f p * cylTimeDeriv φ p + gt p * (φ p - φ (p.1, t₀))))) := by
  let ψS : ℕ → Euc d × ℝ → ℝ := fun n q ↦ ψ n q - ψ n (q.1, t₀)
  have hψS_cd : ∀ n, IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) (ψS n) := fun n ↦
    ⟨(hψ_cd n).1.sub ((hψ_cd n).1.comp (contDiff_fst.prodMk contDiff_const)), fun x t k ↦ by
      simp [ψS, (hψ_cd n).2 x t k, (hψ_cd n).2 x t₀ k]⟩
  have hψS_td : ∀ n p, cylTimeDeriv (ψS n) p = cylTimeDeriv (ψ n) p := fun n ⟨x, t⟩ ↦ by
    have h1 : HasDerivAt (fun s ↦ ψ n (x, s)) (cylTimeDeriv (ψ n) (x, t)) t :=
      (((hψ_cd n).1.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) t).hasDerivAt
    exact (h1.sub_const (ψ n (x, t₀))).deriv
  simp_rw [setIntegral_cylinderSet_eq_cylinder]
  refine tendsto_integral_of_dominated_convergence (fun p ↦ M * |f p| + (2 * M) * |gt p|)
    (fun n ↦ ?_) ((hf.abs.const_mul M).add (hgt.abs.const_mul (2 * M))) (fun n ↦ ?_) ?_
  · have h0 := (hψS_cd n).of_le bot_le
    have ht := (hψS_cd n).timeDeriv_of_top.of_le bot_le
    exact ((hf.aestronglyMeasurable.mul ht.1.continuous.aestronglyMeasurable).add
      (hgt.aestronglyMeasurable.mul h0.1.continuous.aestronglyMeasurable))
  · refine ae_of_all _ fun p ↦ ?_
    have hb1 := hψ_bd n p
    have hb2 := hψ_bd n (p.1, t₀)
    have hsub : |ψS n p| ≤ 2 * M := by
      calc |ψ n p - ψ n (p.1, t₀)| ≤ |ψ n p| + |ψ n (p.1, t₀)| := abs_sub _ _
        _ ≤ M + M := add_le_add hb1.1 hb2.1
        _ = 2 * M := by ring
    calc ‖f p * cylTimeDeriv (ψS n) p + gt p * ψS n p‖
        = |f p * cylTimeDeriv (ψ n) p + gt p * ψS n p| := by rw [Real.norm_eq_abs, hψS_td]
      _ ≤ |f p * cylTimeDeriv (ψ n) p| + |gt p * ψS n p| := abs_add_le _ _
      _ = |f p| * |cylTimeDeriv (ψ n) p| + |gt p| * |ψS n p| := by rw [abs_mul, abs_mul]
      _ ≤ |f p| * M + |gt p| * (2 * M) :=
        add_le_add (mul_le_mul_of_nonneg_left hb1.2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hsub (abs_nonneg _))
      _ = M * |f p| + (2 * M) * |gt p| := by ring
  · rw [cylinderMeasure_eq_restrict, ae_restrict_iff' (measurableSet_cylinderSet d T)]
    refine ae_of_all _ fun p hp ↦ ?_
    have hp_cl : p ∈ closure (unitCube d) ×ˢ Set.Icc 0 T :=
      ⟨subset_closure hp.1, Set.Ioo_subset_Icc_self hp.2⟩
    have hp0_cl : (p.1, t₀) ∈ closure (unitCube d) ×ˢ Set.Icc 0 T := ⟨subset_closure hp.1, ht₀⟩
    have h1 : Tendsto (fun n ↦ cylTimeDeriv (ψS n) p) atTop (𝓝 (cylTimeDeriv φ p)) := by
      simpa only [hψS_td] using hψ_td p hp_cl
    have h2 : Tendsto (fun n ↦ ψS n p) atTop (𝓝 (φ p - φ (p.1, t₀))) :=
      (hψ_pt p hp_cl).sub (hψ_pt (p.1, t₀) hp0_cl)
    exact ((tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2))

private lemma tendsto_boundary_trace_shift {d : ℕ} {T : ℝ} {bdy : Euc d → ℝ}
    (hbdy : Integrable bdy (torusMeasure d)) {φ : Euc d × ℝ → ℝ} {ψ : ℕ → Euc d × ℝ → ℝ}
    (hψ_cd : ∀ n, IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ n))
    (hψ_pt : ∀ p ∈ closure (unitCube d) ×ˢ Set.Icc 0 T, Tendsto (fun n ↦ ψ n p) atTop (𝓝 (φ p)))
    {M : ℝ} (_hM : 0 ≤ M) (hψ_bd : ∀ n, ∀ p : Euc d × ℝ, |ψ n p| ≤ M ∧ |cylTimeDeriv (ψ n) p| ≤ M)
    (t₁ t₀ : ℝ) (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₀ : t₀ ∈ Set.Icc 0 T) :
    Tendsto (fun n ↦ ∫ x in unitCube d, bdy x * (ψ n (x, t₁) - ψ n (x, t₀))) atTop
      (𝓝 (∫ x in unitCube d, bdy x * (φ (x, t₁) - φ (x, t₀)))) := by
  simp_rw [← torusMeasure_eq]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * M) * |bdy x|)
    (fun n ↦ ?_) (hbdy.abs.const_mul (2 * M)) (fun n ↦ ?_) ?_
  · have hc : IsPeriodicContDiff 0 (fun x ↦ ψ n (x, t₁) - ψ n (x, t₀)) :=
      ((hψ_cd n).slice t₁).of_le bot_le |>.sub (((hψ_cd n).slice t₀).of_le bot_le)
    exact hbdy.aestronglyMeasurable.mul hc.1.continuous.aestronglyMeasurable
  · refine ae_of_all _ fun x ↦ ?_
    have hsub : |ψ n (x, t₁) - ψ n (x, t₀)| ≤ 2 * M := by
      calc |ψ n (x, t₁) - ψ n (x, t₀)| ≤ |ψ n (x, t₁)| + |ψ n (x, t₀)| := abs_sub _ _
        _ ≤ M + M := add_le_add (hψ_bd n (x, t₁)).1 (hψ_bd n (x, t₀)).1
        _ = 2 * M := by ring
    calc ‖bdy x * (ψ n (x, t₁) - ψ n (x, t₀))‖
        = |bdy x| * |ψ n (x, t₁) - ψ n (x, t₀)| := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ |bdy x| * (2 * M) := mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
      _ = (2 * M) * |bdy x| := mul_comm _ _
  · rw [torusMeasure_eq, ae_restrict_iff' (measurableSet_unitCube d)]
    refine ae_of_all _ fun x hx ↦ ?_
    exact tendsto_const_nhds.mul
      ((hψ_pt (x, t₁) ⟨subset_closure hx, ht₁⟩).sub (hψ_pt (x, t₀) ⟨subset_closure hx, ht₀⟩))

theorem HasInitialTrace.integral_eq_of_contDiff_one {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : Euc d × ℝ → ℝ} {f₀ : Euc d → ℝ} (h : HasInitialTrace T f f₀) {φ : Euc d × ℝ → ℝ}
    (hφ : IsCylinderContDiff T 1 φ) (hφT : ∀ x : Euc d, φ (x, T) = 0) :
    ∫ p in cylinderSet d T, (f p * cylTimeDeriv φ p + cylWeakTimeDeriv T f p * φ p) =
      - ∫ x in unitCube d, f₀ x * φ (x, 0) := by
  obtain ⟨ψ, hψ_cd, hψ_pt, hψ_td, M, hM, hψ_bd⟩ := cylSpaceTimeMoll_prop hT.le hφ
  let ψT : ℕ → Euc d × ℝ → ℝ := fun n p ↦ ψ n p - ψ n (p.1, T)
  have hψT_cd : ∀ n, IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) (ψT n) := fun n ↦
    ⟨(hψ_cd n).1.sub ((hψ_cd n).1.comp (contDiff_fst.prodMk contDiff_const)), fun x t k ↦ by
      simp [ψT, (hψ_cd n).2 x t k, (hψ_cd n).2 x T k]⟩
  have hid : ∀ n, ∫ p in cylinderSet d T, (f p * cylTimeDeriv (ψT n) p +
      cylWeakTimeDeriv T f p * ψT n p) = - ∫ x in unitCube d, f₀ x * ψT n (x, 0) :=
    fun n ↦ h.integral_cylWeakTimeDeriv_eq hT (hψT_cd n) fun x ↦ by simp [ψT]
  have hgt := h.hasCylinderWeakTimeDeriv hT
  have hL := tendsto_integral_trace_shift hT h.1 hgt.2.1 hψ_cd hψ_pt hψ_td hM hψ_bd
    T (Set.right_mem_Icc.mpr hT.le)
  have hR := (tendsto_boundary_trace_shift h.2.1 hψ_cd hψ_pt hM hψ_bd
    0 T (Set.left_mem_Icc.mpr hT.le) (Set.right_mem_Icc.mpr hT.le)).neg
  have heq :
      (fun p : Euc d × ℝ ↦
        f p * cylTimeDeriv φ p + cylWeakTimeDeriv T f p * (φ p - φ (p.1, T))) =
      fun p ↦ f p * cylTimeDeriv φ p + cylWeakTimeDeriv T f p * φ p := by
    funext p; simp [hφT p.1]
  have heqR : (fun x : Euc d ↦ f₀ x * (φ (x, 0) - φ (x, T))) = fun x ↦ f₀ x * φ (x, 0) := by
    funext x; simp [hφT x]
  rw [heq] at hL; rw [heqR] at hR
  exact tendsto_nhds_unique (hL.congr fun n ↦ hid n) hR

theorem HasTerminalTrace.integral_eq_of_contDiff_one {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : Euc d × ℝ → ℝ} {fT : Euc d → ℝ} (h : HasTerminalTrace T f fT) {φ : Euc d × ℝ → ℝ}
    (hφ : IsCylinderContDiff T 1 φ) (hφ0 : ∀ x : Euc d, φ (x, 0) = 0) :
    ∫ p in cylinderSet d T, (f p * cylTimeDeriv φ p + cylWeakTimeDeriv T f p * φ p) =
      ∫ x in unitCube d, fT x * φ (x, T) := by
  obtain ⟨ψ, hψ_cd, hψ_pt, hψ_td, M, hM, hψ_bd⟩ := cylSpaceTimeMoll_prop hT.le hφ
  let ψ0 : ℕ → Euc d × ℝ → ℝ := fun n p ↦ ψ n p - ψ n (p.1, 0)
  have hψ0_cd : ∀ n, IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ0 n) := fun n ↦
    ⟨(hψ_cd n).1.sub ((hψ_cd n).1.comp (contDiff_fst.prodMk contDiff_const)), fun x t k ↦ by
      simp [ψ0, (hψ_cd n).2 x t k, (hψ_cd n).2 x 0 k]⟩
  have hid : ∀ n, ∫ p in cylinderSet d T, (f p * cylTimeDeriv (ψ0 n) p +
      cylWeakTimeDeriv T f p * ψ0 n p) = ∫ x in unitCube d, fT x * ψ0 n (x, T) :=
    fun n ↦ h.integral_cylWeakTimeDeriv_eq hT (hψ0_cd n) fun x ↦ by simp [ψ0]
  have hgt := h.hasCylinderWeakTimeDeriv hT
  have hL := tendsto_integral_trace_shift hT h.1 hgt.2.1 hψ_cd hψ_pt hψ_td hM hψ_bd
    0 (Set.left_mem_Icc.mpr hT.le)
  have hR := tendsto_boundary_trace_shift h.2.1 hψ_cd hψ_pt hM hψ_bd
    T 0 (Set.right_mem_Icc.mpr hT.le) (Set.left_mem_Icc.mpr hT.le)
  have heq :
      (fun p : Euc d × ℝ ↦
        f p * cylTimeDeriv φ p + cylWeakTimeDeriv T f p * (φ p - φ (p.1, 0))) =
      fun p ↦ f p * cylTimeDeriv φ p + cylWeakTimeDeriv T f p * φ p := by
    funext p; simp [hφ0 p.1]
  have heqR : (fun x : Euc d ↦ fT x * (φ (x, T) - φ (x, 0))) = fun x ↦ fT x * φ (x, T) := by
    funext x; simp [hφ0 x]
  rw [heq] at hL; rw [heqR] at hR
  exact tendsto_nhds_unique (hL.congr fun n ↦ hid n) hR

end SpaceTimeMollification

end Papers.arxiv_2604_00681
