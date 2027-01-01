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

public import Papers.arxiv_2604_00681.TorusSpaces
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding

/-!
# Second-Order Periodic Sobolev Space `W^{2,p}(𝕋^d)` and `W^{1,p}(𝕋^d)` Embeddings

1. Weak periodic Hessian `HasPeriodicWeakHessian`, weak periodic Laplacian
   `periodicWeakLaplacian`, and the Sobolev space predicate `MemPeriodicW2p` with norm
   `periodicW2pNorm`, closure properties, symmetry of mixed weak second derivatives, and exponent
   monotonicity.
2. Periodic wrapping `wrapUnit` lifting `u ∈ W^{1,p}(𝕋^d)` to `TauCeti.W1p` on the enlarged open
   cube `(-3/2, 3/2)^d`, yielding subcritical, critical, borderline (`p ≥ d`), and supercritical
   (`q > d` → `L^∞`) Sobolev embeddings for `W^{1,p}(𝕋^d)`, plus explicit `W^{1,2}(𝕋^d)` forms.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_00681

open Filter MeasureTheory Module Metric Set Topology TauCeti
open PaperLib.Analysis.PDE
open TopologicalSpace (Opens)
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

/-! ### 1. Second-Order Periodic Sobolev Space `W^{2,p}(𝕋^d)` -/

section PeriodicW2p

/-- Continuous linear functional extracting the `(i, j)` matrix entry of a Hessian array. -/
@[expose] def hessEntryCLM {d : ℕ} (i j : Fin d) : (Fin d → Fin d → ℝ) →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

@[simp]
theorem hessEntryCLM_apply {d : ℕ} (i j : Fin d) (M : Fin d → Fin d → ℝ) :
    hessEntryCLM i j M = M i j := rfl

theorem norm_hessEntry_le {d : ℕ} (M : Fin d → Fin d → ℝ) (i j : Fin d) :
    ‖M i j‖ ≤ ‖M‖ :=
  (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)

theorem memLp_hess_entry {d : ℕ} {μ : Measure (Euc d)} {p : ℝ≥0∞}
    {H : Euc d → Fin d → Fin d → ℝ} (hH : MemLp H p μ) (i j : Fin d) :
    MemLp (fun x ↦ H x i j) p μ := by
  have hm : AEStronglyMeasurable (fun x ↦ H x i j) μ :=
    (hessEntryCLM i j).continuous.comp_aestronglyMeasurable hH.aestronglyMeasurable
  exact hH.norm.mono' hm (ae_of_all _ fun x ↦ norm_hessEntry_le (H x) i j)

theorem integrable_hess_entry {d : ℕ} {μ : Measure (Euc d)}
    {H : Euc d → Fin d → Fin d → ℝ} (hH : Integrable H μ) (i j : Fin d) :
    Integrable (fun x ↦ H x i j) μ :=
  (hessEntryCLM i j).integrable_comp hH

/-- `(g, H)` is the weak gradient and weak Hessian of `u` on `𝕋^d` (`Q = (-1/2, 1/2)^d`). -/
def HasPeriodicWeakHessian {d : ℕ} (u : Euc d → ℝ) (g : Euc d → Euc d)
    (H : Euc d → Fin d → Fin d → ℝ) : Prop :=
  HasPeriodicWeakGrad u g ∧
  Integrable H (torusMeasure d) ∧
  ∀ φ : Euc d → ℝ, IsPeriodicContDiff 1 φ → ∀ i j : Fin d,
    ∫ x in unitCube d, g x i * partialDeriv j φ x = - ∫ x in unitCube d, φ x * H x i j

theorem HasPeriodicWeakHessian.hasPeriodicWeakGrad {d : ℕ} {u : Euc d → ℝ}
    {g : Euc d → Euc d} {H : Euc d → Fin d → Fin d → ℝ}
    (h : HasPeriodicWeakHessian u g H) : HasPeriodicWeakGrad u g := h.1

theorem HasPeriodicWeakHessian.integrable {d : ℕ} {u : Euc d → ℝ}
    {g : Euc d → Euc d} {H : Euc d → Fin d → Fin d → ℝ}
    (h : HasPeriodicWeakHessian u g H) : Integrable H (torusMeasure d) := h.2.1

theorem HasPeriodicWeakHessian.integral_mul_partialDeriv {d : ℕ} {u : Euc d → ℝ}
    {g : Euc d → Euc d} {H : Euc d → Fin d → Fin d → ℝ}
    (h : HasPeriodicWeakHessian u g H) {φ : Euc d → ℝ} (hφ : IsPeriodicContDiff 1 φ)
    (i j : Fin d) :
    ∫ x in unitCube d, g x i * partialDeriv j φ x = - ∫ x in unitCube d, φ x * H x i j :=
  h.2.2 φ hφ i j

/-- Construct `HasPeriodicWeakHessian u g H` from weak gradient, integrable Hessian, and
integration against `C^1_per` test functions. -/
theorem hasPeriodicWeakHessian_mk {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    {H : Euc d → Fin d → Fin d → ℝ} (hg : HasPeriodicWeakGrad u g)
    (hH : Integrable H (torusMeasure d))
    (hibp : ∀ φ : Euc d → ℝ, IsPeriodicContDiff 1 φ → ∀ i j : Fin d,
      ∫ x in unitCube d, g x i * partialDeriv j φ x = - ∫ x in unitCube d, φ x * H x i j) :
    HasPeriodicWeakHessian u g H :=
  ⟨hg, hH, hibp⟩

/-- Predicate `u ∈ W^{2,p}(𝕋^d)`: `u ∈ W^{1,p}(𝕋^d)` and its weak Hessian lies in
`L^p(torusMeasure d)`. -/
def MemPeriodicW2p {d : ℕ} (p : ℝ≥0∞) (u : Euc d → ℝ) : Prop :=
  MemPeriodicW1p p u ∧
  ∃ g : Euc d → Euc d, ∃ H : Euc d → Fin d → Fin d → ℝ,
    MemLp g p (torusMeasure d) ∧ MemLp H p (torusMeasure d) ∧ HasPeriodicWeakHessian u g H

/-- Construct `MemPeriodicW2p p u` from `MemPeriodicW1p p u`, `L^p` bounds on `g` and `H`, and
`HasPeriodicWeakHessian u g H`. -/
theorem memPeriodicW2p_mk {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ} {g : Euc d → Euc d}
    {H : Euc d → Fin d → Fin d → ℝ} (hu : MemPeriodicW1p p u)
    (hg : MemLp g p (torusMeasure d)) (hH : MemLp H p (torusMeasure d))
    (hweak : HasPeriodicWeakHessian u g H) : MemPeriodicW2p p u :=
  ⟨hu, g, H, hg, hH, hweak⟩

/-- Chosen periodic weak Hessian of `u` (unique `torusMeasure d`-a.e.). -/
def periodicWeakHessian {d : ℕ} (u : Euc d → ℝ) : Euc d → Fin d → Fin d → ℝ := by
  classical
  exact if h : ∃ g H, HasPeriodicWeakHessian u g H then
    Classical.choose (Classical.choose_spec h) else 0

/-- Chosen periodic weak Laplacian `Δ_w u = ∑ i, (D²_w u)_{ii}` on `𝕋^d`. -/
def periodicWeakLaplacian {d : ℕ} (u : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∑ i : Fin d, periodicWeakHessian u x i i

theorem periodicWeakLaplacian_def {d : ℕ} (u : Euc d → ℝ) (x : Euc d) :
    periodicWeakLaplacian u x = ∑ i : Fin d, periodicWeakHessian u x i i := by
  rfl

theorem HasPeriodicWeakHessian.ae_eq {d : ℕ} {u : Euc d → ℝ} {g₁ g₂ : Euc d → Euc d}
    {H₁ H₂ : Euc d → Fin d → Fin d → ℝ}
    (h₁ : HasPeriodicWeakHessian u g₁ H₁) (h₂ : HasPeriodicWeakHessian u g₂ H₂) :
    H₁ =ᵐ[torusMeasure d] H₂ := by
  have hg : g₁ =ᵐ[torusMeasure d] g₂ := h₁.1.ae_eq h₂.1
  have hentry : ∀ i j : Fin d, (fun x ↦ H₁ x i j) =ᵐ[torusMeasure d] fun x ↦ H₂ x i j := by
    intro i j
    have hdiff : (fun x ↦ H₁ x i j - H₂ x i j) =ᵐ[torusMeasure d] 0 := by
      refine ae_eq_zero_of_integral_periodic_contDiff_mul_eq_zero
        ((integrable_hess_entry h₁.2.1 i j).sub (integrable_hess_entry h₂.2.1 i j))
        fun φ hφ ↦ ?_
      have hφ1 : IsPeriodicContDiff 1 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
      have hφ0 : IsPeriodicContDiff 0 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
      have hfun : (fun x ↦ φ x * (H₁ x i j - H₂ x i j)) =
          fun x ↦ φ x * H₁ x i j - φ x * H₂ x i j := by
        funext x; ring
      have hg_ae : (fun x ↦ g₁ x i * partialDeriv j φ x) =ᵐ[torusMeasure d]
          fun x ↦ g₂ x i * partialDeriv j φ x := by
        filter_upwards [hg] with x hx
        rw [hx]
      rw [torusMeasure_eq] at hg_ae
      have heq : ∫ x in unitCube d, φ x * H₁ x i j = ∫ x in unitCube d, φ x * H₂ x i j := by
        apply neg_inj.mp
        rw [← h₁.2.2 φ hφ1 i j, ← h₂.2.2 φ hφ1 i j]
        exact integral_congr_ae hg_ae
      have hint1 : Integrable (fun x ↦ φ x * H₁ x i j) (torusMeasure d) := by
        simpa [smul_eq_mul] using
          integrable_periodicContDiff_smul hφ0 (integrable_hess_entry h₁.2.1 i j)
      have hint2 : Integrable (fun x ↦ φ x * H₂ x i j) (torusMeasure d) := by
        simpa [smul_eq_mul] using
          integrable_periodicContDiff_smul hφ0 (integrable_hess_entry h₂.2.1 i j)
      rw [torusMeasure_eq] at hint1 hint2
      rw [hfun, integral_sub hint1 hint2, heq, sub_self]
    filter_upwards [hdiff] with x hx
    exact sub_eq_zero.mp hx
  have h1 : ∀ᵐ x ∂torusMeasure d, ∀ i j : Fin d, H₁ x i j = H₂ x i j :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hentry i j
  filter_upwards [h1] with x hx
  funext i j; exact hx i j

theorem HasPeriodicWeakHessian.periodicWeakHessian_ae_eq {d : ℕ} {u : Euc d → ℝ}
    {g : Euc d → Euc d} {H : Euc d → Fin d → Fin d → ℝ}
    (h : HasPeriodicWeakHessian u g H) :
    periodicWeakHessian u =ᵐ[torusMeasure d] H := by
  classical
  have hex : ∃ g' H', HasPeriodicWeakHessian u g' H' := ⟨g, H, h⟩
  have hdef : periodicWeakHessian u = Classical.choose (Classical.choose_spec hex) := by
    simp [periodicWeakHessian, hex]
  rw [hdef]
  exact (Classical.choose_spec (Classical.choose_spec hex)).ae_eq h

theorem HasPeriodicWeakHessian.symm {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    {H : Euc d → Fin d → Fin d → ℝ} (h : HasPeriodicWeakHessian u g H) :
    ∀ᵐ x ∂torusMeasure d, ∀ i j : Fin d, H x i j = H x j i := by
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  have hzero : (fun x ↦ H x i j - H x j i) =ᵐ[torusMeasure d] 0 := by
    refine ae_eq_zero_of_integral_periodic_contDiff_mul_eq_zero
      ((integrable_hess_entry h.2.1 i j).sub (integrable_hess_entry h.2.1 j i))
      fun φ hφ ↦ ?_
    have hφ2 : IsPeriodicContDiff 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hφ1 : IsPeriodicContDiff 1 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hφ0 : IsPeriodicContDiff 0 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hφi : IsPeriodicContDiff 1 (partialDeriv i φ) := hφ2.partialDeriv_periodic i
    have hφj : IsPeriodicContDiff 1 (partialDeriv j φ) := hφ2.partialDeriv_periodic j
    have hij := h.2.2 φ hφ1 i j
    have hji := h.2.2 φ hφ1 j i
    have hgi := h.1.integral_mul_partialDeriv hφj i
    have hgj := h.1.integral_mul_partialDeriv hφi j
    have hcomm : ∫ x in unitCube d, u x * partialDeriv i (partialDeriv j φ) x =
        ∫ x in unitCube d, u x * partialDeriv j (partialDeriv i φ) x := by
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
      rw [partialDeriv_comm hφ2.1.contDiffAt i j]
    have heq : ∫ x in unitCube d, φ x * H x i j = ∫ x in unitCube d, φ x * H x j i := by
      apply neg_inj.mp
      rw [← hij, ← hji]
      have hflip1 : ∫ x in unitCube d, g x i * partialDeriv j φ x =
          ∫ x in unitCube d, partialDeriv j φ x * g x i :=
        setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ mul_comm _ _
      have hflip2 : ∫ x in unitCube d, g x j * partialDeriv i φ x =
          ∫ x in unitCube d, partialDeriv i φ x * g x j :=
        setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ mul_comm _ _
      linarith [hgi, hgj, hcomm, hflip1, hflip2]
    have hfun : (fun x ↦ φ x * (H x i j - H x j i)) =
        fun x ↦ φ x * H x i j - φ x * H x j i := by funext x; ring
    have hint1 : Integrable (fun x ↦ φ x * H x i j) (torusMeasure d) := by
      simpa [smul_eq_mul] using
        integrable_periodicContDiff_smul hφ0 (integrable_hess_entry h.2.1 i j)
    have hint2 : Integrable (fun x ↦ φ x * H x j i) (torusMeasure d) := by
      simpa [smul_eq_mul] using
        integrable_periodicContDiff_smul hφ0 (integrable_hess_entry h.2.1 j i)
    rw [torusMeasure_eq] at hint1 hint2
    rw [hfun, integral_sub hint1 hint2, heq, sub_self]
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

theorem HasPeriodicWeakHessian.congr_ae {d : ℕ} {u₁ u₂ : Euc d → ℝ} {g₁ g₂ : Euc d → Euc d}
    {H₁ H₂ : Euc d → Fin d → Fin d → ℝ} (h : HasPeriodicWeakHessian u₁ g₁ H₁)
    (hu : u₁ =ᵐ[torusMeasure d] u₂) (hg : g₁ =ᵐ[torusMeasure d] g₂)
    (hH : H₁ =ᵐ[torusMeasure d] H₂) : HasPeriodicWeakHessian u₂ g₂ H₂ := by
  refine ⟨h.1.congr_ae hu hg, h.2.1.congr hH, fun φ hφ i j ↦ ?_⟩
  have hL : (fun x ↦ g₁ x i * partialDeriv j φ x) =ᵐ[torusMeasure d]
      fun x ↦ g₂ x i * partialDeriv j φ x := by
    filter_upwards [hg] with x hx; rw [hx]
  have hR : (fun x ↦ φ x * H₁ x i j) =ᵐ[torusMeasure d] fun x ↦ φ x * H₂ x i j := by
    filter_upwards [hH] with x hx; rw [hx]
  rw [torusMeasure_eq] at hL hR
  rw [← integral_congr_ae hL, ← integral_congr_ae hR]
  exact h.2.2 φ hφ i j

theorem hasPeriodicWeakHessian_const {d : ℕ} (c : ℝ) :
    HasPeriodicWeakHessian (fun _ : Euc d ↦ c) 0 0 :=
  ⟨hasPeriodicWeakGrad_const c, integrable_zero _ _ _, fun _ _ _ _ ↦ by simp⟩

theorem HasPeriodicWeakHessian.add {d : ℕ} {u₁ u₂ : Euc d → ℝ} {g₁ g₂ : Euc d → Euc d}
    {H₁ H₂ : Euc d → Fin d → Fin d → ℝ}
    (h₁ : HasPeriodicWeakHessian u₁ g₁ H₁) (h₂ : HasPeriodicWeakHessian u₂ g₂ H₂) :
    HasPeriodicWeakHessian (fun x ↦ u₁ x + u₂ x) (fun x ↦ g₁ x + g₂ x)
      (fun x i j ↦ H₁ x i j + H₂ x i j) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ i j ↦ ?_⟩
  have h1 : (fun x ↦ (g₁ x + g₂ x) i * partialDeriv j φ x) =
      fun x ↦ g₁ x i * partialDeriv j φ x + g₂ x i * partialDeriv j φ x := by
    funext x; rw [PiLp.add_apply]; ring
  have h2 : (fun x ↦ φ x * (H₁ x i j + H₂ x i j)) =
      fun x ↦ φ x * H₁ x i j + φ x * H₂ x i j := by funext x; ring
  have hint1 : Integrable (fun x ↦ g₁ x i * partialDeriv j φ x) (torusMeasure d) := by
    simpa [smul_eq_mul] using
      integrable_smul_periodicContDiff (integrable_euc_proj h₁.1.integrable_grad i)
        (hφ.partialDeriv_of_one j)
  have hint2 : Integrable (fun x ↦ g₂ x i * partialDeriv j φ x) (torusMeasure d) := by
    simpa [smul_eq_mul] using
      integrable_smul_periodicContDiff (integrable_euc_proj h₂.1.integrable_grad i)
        (hφ.partialDeriv_of_one j)
  have hφ0 := hφ.of_le (zero_le : (0 : WithTop ℕ∞) ≤ 1)
  have hint3 : Integrable (fun x ↦ φ x * H₁ x i j) (torusMeasure d) := by
    simpa [smul_eq_mul] using
      integrable_periodicContDiff_smul hφ0 (integrable_hess_entry h₁.2.1 i j)
  have hint4 : Integrable (fun x ↦ φ x * H₂ x i j) (torusMeasure d) := by
    simpa [smul_eq_mul] using
      integrable_periodicContDiff_smul hφ0 (integrable_hess_entry h₂.2.1 i j)
  rw [torusMeasure_eq] at hint1 hint2 hint3 hint4
  rw [h1, integral_add hint1 hint2, h2, integral_add hint3 hint4,
    h₁.2.2 φ hφ i j, h₂.2.2 φ hφ i j]
  ring

theorem HasPeriodicWeakHessian.neg {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    {H : Euc d → Fin d → Fin d → ℝ} (h : HasPeriodicWeakHessian u g H) :
    HasPeriodicWeakHessian (fun x ↦ -u x) (fun x ↦ -g x) (fun x i j ↦ -H x i j) := by
  refine ⟨h.1.neg, h.2.1.neg, fun φ hφ i j ↦ ?_⟩
  have h1 : (fun x ↦ (-g x) i * partialDeriv j φ x) =
      fun x ↦ -(g x i * partialDeriv j φ x) := by funext x; rw [PiLp.neg_apply]; ring
  have h2 : (fun x ↦ φ x * -H x i j) = fun x ↦ -(φ x * H x i j) := by funext x; ring
  rw [h1, integral_neg, h2, integral_neg, h.2.2 φ hφ i j]

theorem HasPeriodicWeakHessian.sub {d : ℕ} {u₁ u₂ : Euc d → ℝ} {g₁ g₂ : Euc d → Euc d}
    {H₁ H₂ : Euc d → Fin d → Fin d → ℝ}
    (h₁ : HasPeriodicWeakHessian u₁ g₁ H₁) (h₂ : HasPeriodicWeakHessian u₂ g₂ H₂) :
    HasPeriodicWeakHessian (fun x ↦ u₁ x - u₂ x) (fun x ↦ g₁ x - g₂ x)
      (fun x i j ↦ H₁ x i j - H₂ x i j) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem HasPeriodicWeakHessian.smul {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    {H : Euc d → Fin d → Fin d → ℝ} (c : ℝ) (h : HasPeriodicWeakHessian u g H) :
    HasPeriodicWeakHessian (fun x ↦ c * u x) (fun x ↦ c • g x)
      (fun x i j ↦ c * H x i j) := by
  have hH : Integrable (fun x i j ↦ c * H x i j) (torusMeasure d) := by
    simpa [Pi.smul_def, smul_eq_mul] using
      (c • ContinuousLinearMap.id ℝ (Fin d → Fin d → ℝ)).integrable_comp h.2.1
  refine ⟨h.1.smul c, hH, fun φ hφ i j ↦ ?_⟩
  have h1 : (fun x ↦ (c • g x) i * partialDeriv j φ x) =
      fun x ↦ c • (g x i * partialDeriv j φ x) := by
    funext x; rw [PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have h2 : (fun x ↦ φ x * (c * H x i j)) = fun x ↦ c • (φ x * H x i j) := by
    funext x; rw [smul_eq_mul]; ring
  rw [h1, integral_smul, h.2.2 φ hφ i j, h2, integral_smul, smul_neg]

theorem HasPeriodicWeakHessian.integral_mul_partialDeriv_partialDeriv {d : ℕ} {u : Euc d → ℝ}
    {g : Euc d → Euc d} {H : Euc d → Fin d → Fin d → ℝ}
    (h : HasPeriodicWeakHessian u g H) {φ : Euc d → ℝ} (hφ : IsPeriodicContDiff 2 φ)
    (i j : Fin d) :
    ∫ x in unitCube d, u x * partialDeriv j (partialDeriv i φ) x =
      ∫ x in unitCube d, φ x * H x i j := by
  have hφ1 : IsPeriodicContDiff 1 φ := hφ.of_le (by norm_num)
  have hφi : IsPeriodicContDiff 1 (partialDeriv i φ) := hφ.partialDeriv_periodic i
  have h1 := h.1.integral_mul_partialDeriv hφi j
  have h2 := h.2.2 φ hφ1 i j
  have hflip_int : ∫ x in unitCube d, partialDeriv i φ x * g x j =
      ∫ x in unitCube d, g x j * partialDeriv i φ x :=
    setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ mul_comm _ _
  have hcomm : ∫ x in unitCube d, g x i * partialDeriv j φ x =
      ∫ x in unitCube d, g x j * partialDeriv i φ x := by
    have hgi := h.1.integral_mul_partialDeriv (hφ.partialDeriv_periodic j) i
    have hcomm_p : ∫ x in unitCube d, u x * partialDeriv i (partialDeriv j φ) x =
        ∫ x in unitCube d, u x * partialDeriv j (partialDeriv i φ) x := by
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
      rw [partialDeriv_comm hφ.1.contDiffAt i j]
    have hflip1 : ∫ x in unitCube d, g x i * partialDeriv j φ x =
        ∫ x in unitCube d, partialDeriv j φ x * g x i :=
      setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ mul_comm _ _
    linarith [hgi, h1, hcomm_p, hflip1, hflip_int]
  linarith [h1, h2, hflip_int, hcomm]

theorem HasPeriodicWeakHessian.integral_mul_laplacian {d : ℕ} {u : Euc d → ℝ}
    {g : Euc d → Euc d} {H : Euc d → Fin d → Fin d → ℝ}
    (h : HasPeriodicWeakHessian u g H) {φ : Euc d → ℝ} (hφ : IsPeriodicContDiff 2 φ) :
    ∫ x in unitCube d, u x * Δ φ x = ∫ x in unitCube d, φ x * ∑ i : Fin d, H x i i := by
  have hφ0 := hφ.of_le (zero_le : (0 : WithTop ℕ∞) ≤ 2)
  have hfun1 : (fun x ↦ u x * Δ φ x) =
      fun x ↦ ∑ i : Fin d, u x * partialDeriv i (partialDeriv i φ) x := by
    funext x
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hφ.1.contDiffAt, Finset.mul_sum]
  have hfun2 : (fun x ↦ φ x * ∑ i : Fin d, H x i i) =
      fun x ↦ ∑ i : Fin d, φ x * H x i i := by
    funext x; rw [Finset.mul_sum]
  rw [hfun1, hfun2, integral_sum_finset, integral_sum_finset]
  · exact Finset.sum_congr rfl fun i _ ↦ h.integral_mul_partialDeriv_partialDeriv hφ i i
  · intro i _
    have hint := integrable_periodicContDiff_smul hφ0 (integrable_hess_entry h.2.1 i i)
    rw [torusMeasure_eq] at hint
    simpa [smul_eq_mul] using hint
  · intro i _
    have hcd : IsPeriodicContDiff 0 (partialDeriv i (partialDeriv i φ)) :=
      ((hφ.partialDeriv_periodic i).partialDeriv_of_one i)
    have hint := integrable_smul_periodicContDiff h.1.integrable hcd
    rw [torusMeasure_eq] at hint
    simpa [smul_eq_mul] using hint

theorem IsPeriodicContDiff.hasPeriodicWeakHessian {d : ℕ} {u : Euc d → ℝ}
    (hu : IsPeriodicContDiff 2 u) :
    HasPeriodicWeakHessian u (∇ u) (fun x i j ↦ partialDeriv j (partialDeriv i u) x) := by
  have hu1 : IsPeriodicContDiff 1 u := hu.of_le (by norm_num)
  have hu2 : IsPeriodicContDiff (1 + 1 : WithTop ℕ∞) u := by
    rwa [show (1 : WithTop ℕ∞) + 1 = 2 by rfl]
  refine ⟨hu1.hasPeriodicWeakGrad, ?_, fun φ hφ i j ↦ ?_⟩
  · have hcont : Continuous (fun x (i j : Fin d) ↦ partialDeriv j (partialDeriv i u) x) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        ((hu2.partialDeriv_periodic i).partialDeriv_of_one j).1.continuous
    have hper : IsUnitPeriodic (fun x (i j : Fin d) ↦ partialDeriv j (partialDeriv i u) x) := by
      intro x k; funext i j
      exact ((hu2.partialDeriv_periodic i).partialDeriv_of_one j).2 x k
    exact IsPeriodicContDiff.integrable ⟨contDiff_zero.mpr hcont, hper⟩
  · have hui : IsPeriodicContDiff 1 (partialDeriv i u) := hu2.partialDeriv_periodic i
    have hfun : (fun x ↦ (∇ u x) i * partialDeriv j φ x) =
        fun x ↦ partialDeriv i u x * partialDeriv j φ x := by
      funext x; rw [gradient_apply_eq_partialDeriv]
    have hcomm : ∫ x in unitCube d, partialDeriv j (partialDeriv i u) x * φ x =
        ∫ x in unitCube d, φ x * partialDeriv j (partialDeriv i u) x :=
      setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ mul_comm _ _
    rw [hfun, integral_mul_partialDeriv_eq_neg hui hφ j, hcomm]

theorem MemPeriodicW2p.memPeriodicW1p {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ}
    (h : MemPeriodicW2p p u) : MemPeriodicW1p p u := h.1

theorem MemPeriodicW2p.memLp {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ}
    (h : MemPeriodicW2p p u) : MemLp u p (torusMeasure d) := h.1.memLp

theorem MemPeriodicW2p.memLp_grad {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ}
    (h : MemPeriodicW2p p u) : MemLp (periodicWeakGrad u) p (torusMeasure d) := h.1.memLp_grad

theorem MemPeriodicW2p.hasPeriodicWeakHessian {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ}
    (h : MemPeriodicW2p p u) :
    HasPeriodicWeakHessian u (periodicWeakGrad u) (periodicWeakHessian u) := by
  rcases h.2 with ⟨g, H, _, _, hgh⟩
  exact hgh.congr_ae .rfl hgh.1.periodicWeakGrad_ae_eq.symm
    hgh.periodicWeakHessian_ae_eq.symm

theorem MemPeriodicW2p.memLp_hessian {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ}
    (h : MemPeriodicW2p p u) : MemLp (periodicWeakHessian u) p (torusMeasure d) := by
  rcases h.2 with ⟨g, H, _, hHp, hgh⟩
  exact hHp.ae_eq hgh.periodicWeakHessian_ae_eq.symm

theorem MemPeriodicW2p.memLp_laplacian {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ}
    (h : MemPeriodicW2p p u) : MemLp (periodicWeakLaplacian u) p (torusMeasure d) := by
  have hfun : periodicWeakLaplacian u = fun x ↦ ∑ i : Fin d, periodicWeakHessian u x i i := rfl
  rw [hfun]
  exact memLp_sum_finset Finset.univ fun i _ ↦ memLp_hess_entry h.memLp_hessian i i

theorem MemPeriodicW2p.integral_mul_laplacian {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ}
    (h : MemPeriodicW2p p u) {φ : Euc d → ℝ} (hφ : IsPeriodicContDiff 2 φ) :
    ∫ x in unitCube d, u x * Δ φ x = ∫ x in unitCube d, φ x * periodicWeakLaplacian u x :=
  h.hasPeriodicWeakHessian.integral_mul_laplacian hφ

theorem MemPeriodicW2p.ae_eq {d : ℕ} {p : ℝ≥0∞} {u₁ u₂ : Euc d → ℝ}
    (h₁ : MemPeriodicW2p p u₁) (hu : u₁ =ᵐ[torusMeasure d] u₂) : MemPeriodicW2p p u₂ := by
  rcases h₁.2 with ⟨g, H, hgp, hHp, hgh⟩
  exact ⟨h₁.1.ae_eq hu, g, H, hgp, hHp, hgh.congr_ae hu .rfl .rfl⟩

theorem memPeriodicW2p_const {d : ℕ} (p : ℝ≥0∞) (c : ℝ) :
    MemPeriodicW2p p (fun _ : Euc d ↦ c) :=
  ⟨memPeriodicW1p_const p c, 0, 0, MemLp.zero, MemLp.zero, hasPeriodicWeakHessian_const c⟩

theorem MemPeriodicW2p.add {d : ℕ} {p : ℝ≥0∞} {u₁ u₂ : Euc d → ℝ}
    (h₁ : MemPeriodicW2p p u₁) (h₂ : MemPeriodicW2p p u₂) :
    MemPeriodicW2p p (fun x ↦ u₁ x + u₂ x) := by
  rcases h₁.2 with ⟨g₁, H₁, hg₁, hH₁, hgh₁⟩
  rcases h₂.2 with ⟨g₂, H₂, hg₂, hH₂, hgh₂⟩
  exact ⟨h₁.1.add h₂.1, fun x ↦ g₁ x + g₂ x, fun x i j ↦ H₁ x i j + H₂ x i j,
    hg₁.add hg₂, hH₁.add hH₂, hgh₁.add hgh₂⟩

theorem MemPeriodicW2p.neg {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ}
    (h : MemPeriodicW2p p u) : MemPeriodicW2p p (fun x ↦ -u x) := by
  rcases h.2 with ⟨g, H, hgp, hHp, hgh⟩
  exact ⟨h.1.neg, fun x ↦ -g x, fun x i j ↦ -H x i j, hgp.neg, hHp.neg, hgh.neg⟩

theorem MemPeriodicW2p.sub {d : ℕ} {p : ℝ≥0∞} {u₁ u₂ : Euc d → ℝ}
    (h₁ : MemPeriodicW2p p u₁) (h₂ : MemPeriodicW2p p u₂) :
    MemPeriodicW2p p (fun x ↦ u₁ x - u₂ x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem MemPeriodicW2p.smul {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ} (c : ℝ)
    (h : MemPeriodicW2p p u) : MemPeriodicW2p p (fun x ↦ c * u x) := by
  rcases h.2 with ⟨g, H, hgp, hHp, hgh⟩
  refine ⟨h.1.smul c, fun x ↦ c • g x, fun x i j ↦ c * H x i j, hgp.const_smul c, ?_,
    hgh.smul c⟩
  have hsmul : (fun x i j ↦ c * H x i j) = fun x ↦ c • H x := rfl
  rw [hsmul]
  exact hHp.const_smul c

theorem IsPeriodicContDiff.memPeriodicW2p {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ}
    (hu : IsPeriodicContDiff 2 u) : MemPeriodicW2p p u := by
  have hu1 : IsPeriodicContDiff 1 u := hu.of_le (by norm_num)
  have hu2 : IsPeriodicContDiff (1 + 1 : WithTop ℕ∞) u := by
    rwa [show (1 : WithTop ℕ∞) + 1 = 2 by rfl]
  refine ⟨hu1.memPeriodicW1p p, ∇ u, fun x i j ↦ partialDeriv j (partialDeriv i u) x,
    hu1.gradient_of_one.memLp p, ?_, hu.hasPeriodicWeakHessian⟩
  have hcont : Continuous (fun x (i j : Fin d) ↦ partialDeriv j (partialDeriv i u) x) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      ((hu2.partialDeriv_periodic i).partialDeriv_of_one j).1.continuous
  have hper : IsUnitPeriodic (fun x (i j : Fin d) ↦ partialDeriv j (partialDeriv i u) x) := by
    intro x k; funext i j
    exact ((hu2.partialDeriv_periodic i).partialDeriv_of_one j).2 x k
  exact IsPeriodicContDiff.memLp ⟨contDiff_zero.mpr hcont, hper⟩ p

theorem MemPeriodicW2p.mono_exponent {d : ℕ} {p q : ℝ≥0∞} (hpq : p ≤ q) {u : Euc d → ℝ}
    (hu : MemPeriodicW2p q u) : MemPeriodicW2p p u := by
  rcases hu.2 with ⟨g, H, hgq, hHq, hgh⟩
  exact ⟨hu.1.mono_exponent hpq, g, H, hgq.mono_exponent hpq, hHq.mono_exponent hpq, hgh⟩

/-- `W^{2,p}(𝕋^d)` norm `‖u‖_{L^p} + ‖∇u‖_{L^p} + ‖D²u‖_{L^p}` on `Q = (-1/2, 1/2)^d`. -/
def periodicW2pNorm (d : ℕ) (p : ℝ≥0∞) (u : Euc d → ℝ) : ℝ :=
  periodicW1pNorm d p u + (eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal

theorem periodicW2pNorm_def (d : ℕ) (p : ℝ≥0∞) (u : Euc d → ℝ) :
    periodicW2pNorm d p u =
      periodicW1pNorm d p u + (eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal := by
  rfl

theorem periodicW2pNorm_nonneg (d : ℕ) (p : ℝ≥0∞) (u : Euc d → ℝ) :
    0 ≤ periodicW2pNorm d p u :=
  add_nonneg (periodicW1pNorm_nonneg d p u) ENNReal.toReal_nonneg

theorem periodicW2pNorm_add_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {u v : Euc d → ℝ}
    (hu : MemPeriodicW2p p u) (hv : MemPeriodicW2p p v) :
    periodicW2pNorm d p (fun x ↦ u x + v x) ≤
      periodicW2pNorm d p u + periodicW2pNorm d p v := by
  have hw1 := periodicW1pNorm_add_le hp hu.1 hv.1
  have hsum := hu.hasPeriodicWeakHessian.add hv.hasPeriodicWeakHessian
  have hH_ae : periodicWeakHessian (fun x ↦ u x + v x) =ᵐ[torusMeasure d]
      fun x ↦ periodicWeakHessian u x + periodicWeakHessian v x :=
    hsum.periodicWeakHessian_ae_eq
  have h2 : eLpNorm (periodicWeakHessian (fun x ↦ u x + v x)) p (torusMeasure d) ≤
      eLpNorm (periodicWeakHessian u) p (torusMeasure d) +
        eLpNorm (periodicWeakHessian v) p (torusMeasure d) :=
    (eLpNorm_congr_ae hH_ae).trans_le
      (eLpNorm_add_le (f := periodicWeakHessian u) (g := periodicWeakHessian v) hp)
  have ht2 : (eLpNorm (periodicWeakHessian (fun x ↦ u x + v x)) p (torusMeasure d)).toReal ≤
      (eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal +
        (eLpNorm (periodicWeakHessian v) p (torusMeasure d)).toReal := by
    rw [← ENNReal.toReal_add hu.memLp_hessian.eLpNorm_lt_top.ne
      hv.memLp_hessian.eLpNorm_lt_top.ne]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hu.memLp_hessian.eLpNorm_lt_top.ne,
        hv.memLp_hessian.eLpNorm_lt_top.ne⟩) h2
  dsimp only [periodicW2pNorm]; linarith

end PeriodicW2p

/-! ### 2. `TauCeti.W1p` Bridge and `W^{1,p}(𝕋^d)` Sobolev Embeddings -/

section PeriodicSobolevEmbeddings

/-- Centered interval representative `wrapCoord t = (t + 1/2) - ⌊t + 1/2⌋ - 1/2 ∈ [-1/2, 1/2)`. -/
@[expose] def wrapCoord (t : ℝ) : ℝ :=
  (t + 1 / 2) - ⌊t + 1 / 2⌋ - 1 / 2

/-- Coordinatewise wrapping `ℝ^d → [-1/2, 1/2)^d`. -/
@[expose] def wrapUnit {d : ℕ} (x : Euc d) : Euc d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ wrapCoord (x i)

@[simp]
theorem wrapUnit_apply {d : ℕ} (x : Euc d) (i : Fin d) :
    wrapUnit x i = wrapCoord (x i) := rfl

theorem wrapCoord_add_int (t : ℝ) (k : ℤ) : wrapCoord (t + k) = wrapCoord t := by
  simp only [wrapCoord]
  rw [add_right_comm t (k : ℝ) (1 / 2 : ℝ), Int.floor_add_intCast]
  push_cast
  ring

theorem wrapUnit_isUnitPeriodic {d : ℕ} : IsUnitPeriodic (wrapUnit (d := d)) := by
  intro x k
  ext i
  simp [wrapUnit_apply, intVec_apply, wrapCoord_add_int]

theorem wrapCoord_eq_self {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    wrapCoord t = t := by
  have h1 : 0 ≤ t + 1 / 2 := by linarith [ht.1]
  have h2 : t + 1 / 2 < 1 := by linarith [ht.2]
  have hfl : ⌊t + 1 / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h1, h2⟩
  simp only [wrapCoord, hfl, Int.cast_zero]
  ring

theorem wrapUnit_eq_self {d : ℕ} {x : Euc d} (hx : x ∈ unitCube d) : wrapUnit x = x := by
  ext i
  exact wrapCoord_eq_self (hx i)

theorem wrapUnit_vadd_eq {d : ℕ} (k : Fin d → ℤ) {x : Euc d} (hx : x ∈ unitCube d) :
    wrapUnit (intVec k + x) = x := by
  rw [add_comm (intVec k) x, wrapUnit_isUnitPeriodic x k, wrapUnit_eq_self hx]

theorem measurable_wrapUnit {d : ℕ} : Measurable (wrapUnit (d := d)) := by
  have hsum : wrapUnit (d := d) =
      fun x ↦ ∑ i : Fin d, wrapCoord (x i) • EuclideanSpace.single i (1 : ℝ) := by
    funext x; exact euc_eq_sum_single (wrapUnit x)
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hxi : Measurable fun x : Euc d ↦ x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).continuous.measurable
  have hfl : Measurable fun x : Euc d ↦ (⌊x i + 1 / 2⌋ : ℝ) :=
    measurable_from_top.comp
      ((Monotone.measurable fun _ _ hab ↦ Int.floor_mono hab).comp (hxi.add_const (1 / 2 : ℝ)))
  have hcoord : Measurable fun x : Euc d ↦ wrapCoord (x i) :=
    ((hxi.add_const (1 / 2 : ℝ)).sub hfl).sub_const (1 / 2 : ℝ)
  exact hcoord.smul_const _

/-- Enlarged open cube `Ω = (-3/2, 3/2)^d` strictly containing `closure (unitCube d)`. -/
@[expose] def enlargedCube (d : ℕ) : Set (Euc d) :=
  {x : Euc d | ∀ i : Fin d, x i ∈ Set.Ioo (-3 / 2 : ℝ) (3 / 2)}

theorem isOpen_enlargedCube (d : ℕ) : IsOpen (enlargedCube d) := by
  have h : enlargedCube d =
      ⋂ i : Fin d, (fun x : Euc d ↦ x i) ⁻¹' Set.Ioo (-3 / 2 : ℝ) (3 / 2) := by
    ext x; simp [enlargedCube]
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).continuous

/-- `enlargedCube d` packaged as `TopologicalSpace.Opens (Euc d)`. -/
def enlargedCubeOpen (d : ℕ) : Opens (Euc d) :=
  ⟨enlargedCube d, isOpen_enlargedCube d⟩

theorem coe_enlargedCubeOpen (d : ℕ) :
    (enlargedCubeOpen d : Set (Euc d)) = enlargedCube d := by
  rfl

theorem closure_unitCube_subset_enlargedCube (d : ℕ) :
    closure (unitCube d) ⊆ enlargedCube d := by
  let K : Set (Euc d) := {x : Euc d | ∀ i : Fin d, x i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
  have hKc : IsClosed K := by
    have h : K = ⋂ i : Fin d, (fun x : Euc d ↦ x i) ⁻¹' Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      ext x; simp [K]
    rw [h]
    exact isClosed_iInter fun i ↦
      isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).continuous
  have hsub : unitCube d ⊆ K := fun x hx i ↦ ⟨(hx i).1.le, (hx i).2.le⟩
  have hcl : closure (unitCube d) ⊆ K := hKc.closure_subset_iff.mpr hsub
  exact hcl.trans fun x hx i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

/-- Finite integer lattice box `[-M, M]^d`. -/
def cubeBoxFinset (d M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)

theorem mem_cubeBoxFinset_iff {d M : ℕ} {k : Fin d → ℤ} :
    k ∈ cubeBoxFinset d M ↔ ∀ i : Fin d, -(M : ℤ) ≤ k i ∧ k i ≤ M := by
  simp [cubeBoxFinset]

theorem neg_mem_cubeBoxFinset_iff {d M : ℕ} {k : Fin d → ℤ} :
    -k ∈ cubeBoxFinset d M ↔ k ∈ cubeBoxFinset d M := by
  simp only [mem_cubeBoxFinset_iff, Pi.neg_apply]
  constructor <;> intro h i <;> have hi := h i <;> omega

theorem unitCube_vadd_pairwise_disjoint (d : ℕ) :
    Pairwise fun k₁ k₂ : Fin d → ℤ ↦
      Disjoint (intVec k₁ +ᵥ unitCube d) (intVec k₂ +ᵥ unitCube d) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  rintro x ⟨y₁, hy₁, hy₁x⟩ ⟨y₂, hy₂, hy₂x⟩
  apply hne
  ext i
  have hsub : (y₁ i - y₂ i : ℝ) = k₂ i - k₁ i := by
    have h1 := congrArg (fun v : Euc d ↦ v i) hy₁x
    have h2 := congrArg (fun v : Euc d ↦ v i) hy₂x
    simp only [vadd_eq_add, PiLp.add_apply, intVec_apply] at h1 h2
    linarith
  have hlt : |(k₂ i : ℝ) - (k₁ i : ℝ)| < 1 := by
    rw [← hsub]
    have ha := hy₁ i
    have hb := hy₂ i
    rw [Set.mem_Ioo] at ha hb
    exact abs_sub_lt_iff.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  have hltz : |k₂ i - k₁ i| < 1 := by exact_mod_cast hlt
  exact (sub_eq_zero.mp (Int.abs_lt_one_iff.mp hltz)).symm

private lemma volume_hyperplane_eq_zero {d : ℕ} (_hd : 0 < d) (i : Fin d) (c : ℝ) :
    volume {x : Euc d | x i = c} = 0 := by
  let L : Euc d →ₗ[ℝ] ℝ := (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).toLinearMap
  have hker_ne : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    have hval : L (EuclideanSpace.single i (1 : ℝ)) = 1 := by
      simp [L, EuclideanSpace.single]
    linarith
  have hzero : volume (LinearMap.ker L : Set (Euc d)) = 0 :=
    Measure.addHaar_submodule volume (LinearMap.ker L) hker_ne
  let v₀ : Euc d := c • EuclideanSpace.single i (1 : ℝ)
  have hLx : ∀ x : Euc d, L x = x i := fun x ↦ by
    simp [L, PiLp.inner_apply, EuclideanSpace.single]
  have hv₀ : L v₀ = c := by
    simp [L, v₀, map_smul, EuclideanSpace.single]
  have hset : {x : Euc d | x i = c} = v₀ +ᵥ (LinearMap.ker L : Set (Euc d)) := by
    ext x
    constructor
    · intro hx
      refine ⟨x - v₀, ?_, by simp⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hLx x, hx, hv₀, sub_self]
    · rintro ⟨w, hw, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hw
      change (v₀ + w) i = c
      rw [← hLx (v₀ + w), map_add, hv₀, hw, add_zero]
  rw [hset, measure_vadd]
  exact hzero

private lemma volume_compl_iUnion_unitCube_eq_zero (d : ℕ) :
    volume (Set.univ \ ⋃ k : Fin d → ℤ, intVec k +ᵥ unitCube d) = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniv : (⋃ k : Fin 0 → ℤ, intVec k +ᵥ unitCube 0) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨0, x, fun i ↦ Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
    rw [huniv, Set.sdiff_self, measure_empty]
  · let half : Set (Euc d) := ⋃ (i : Fin d) (m : ℤ), {x : Euc d | x i = (m : ℝ) - 1 / 2}
    have hsub : Set.univ \ (⋃ k : Fin d → ℤ, intVec k +ᵥ unitCube d) ⊆ half := by
      intro x hx
      rw [Set.mem_sdiff] at hx
      by_contra hnhalf
      apply hx.2
      refine Set.mem_iUnion.mpr ⟨fun i ↦ ⌊x i + 1 / 2⌋, x - intVec (fun i ↦ ⌊x i + 1 / 2⌋),
        ?_, by simp [vadd_eq_add]⟩
      intro i
      have hne : x i ≠ (⌊x i + 1 / 2⌋ : ℝ) - 1 / 2 := by
        intro heq
        exact hnhalf (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⌊x i + 1 / 2⌋, heq⟩⟩)
      have hfl : (⌊x i + 1 / 2⌋ : ℝ) ≤ x i + 1 / 2 := Int.floor_le _
      have hfl_lt : (⌊x i + 1 / 2⌋ : ℝ) < x i + 1 / 2 :=
        lt_of_le_of_ne hfl (by intro heq; apply hne; linarith)
      have hlt_succ : x i + 1 / 2 < (⌊x i + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      simp only [PiLp.sub_apply, intVec_apply, Set.mem_Ioo]
      exact ⟨by linarith, by linarith⟩
    have hhalf : volume half = 0 :=
      measure_iUnion_null fun i ↦ measure_iUnion_null fun m ↦
        volume_hyperplane_eq_zero hd i ((m : ℝ) - 1 / 2)
    exact measure_mono_null hsub hhalf

private lemma subset_iUnion_cubeBox_of_bound {d M : ℕ} {x : Euc d}
    (hx : ∀ i : Fin d, |x i| ≤ M + 1 / 2) {k : Fin d → ℤ}
    (hk : x ∈ intVec k +ᵥ unitCube d) : k ∈ cubeBoxFinset d (M + 1) := by
  rw [mem_cubeBoxFinset_iff]
  intro i
  rcases hk with ⟨y, hy, rfl⟩
  have hyi := hy i
  rw [Set.mem_Ioo] at hyi
  have hxi := hx i
  simp only [vadd_eq_add, PiLp.add_apply, intVec_apply] at hxi
  have hlo : ((-(M + 1 : ℤ) : ℤ) : ℝ) ≤ k i := by
    push_cast
    linarith [(abs_le.mp hxi).1, hyi.2]
  have hhi : (k i : ℝ) ≤ ((M + 1 : ℤ) : ℝ) := by
    push_cast
    linarith [(abs_le.mp hxi).2, hyi.1]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private lemma indicator_wrapUnit_memLp {d : ℕ} {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}
    {f : Euc d → F} (hf : MemLp f p (torusMeasure d)) (k : Fin d → ℤ) :
    MemLp ((intVec k +ᵥ unitCube d).indicator (f ∘ wrapUnit)) p volume := by
  have hf_ind : MemLp ((unitCube d).indicator f) p volume := memLp_iff.mpr <| by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_unitCube d).nullMeasurableSet,
      ← torusMeasure_eq]
    exact hf.eLpNorm_lt_top
  have heq_lp : (intVec k +ᵥ unitCube d).indicator (f ∘ wrapUnit) =
      (unitCube d).indicator f ∘ (fun x : Euc d ↦ -intVec k + x) := by
    funext x
    by_cases hy : -intVec k + x ∈ unitCube d
    · have hx : x ∈ intVec k +ᵥ unitCube d := ⟨-intVec k + x, hy, by simp⟩
      have hwrap : wrapUnit x = -intVec k + x := by
        conv_lhs => rw [show x = intVec k + (-intVec k + x) by simp]
        exact wrapUnit_vadd_eq k hy
      rw [Set.indicator_of_mem hx, Function.comp_apply, Function.comp_apply,
        Set.indicator_of_mem hy, hwrap]
    · have hnx : x ∉ intVec k +ᵥ unitCube d := by
        rintro ⟨y, hy', rfl⟩
        exact hy (by simpa [vadd_eq_add] using hy')
      rw [Set.indicator_of_notMem hnx, Function.comp_apply, Set.indicator_of_notMem hy]
  have hmp_neg : MeasurePreserving (fun x : Euc d ↦ -intVec k + x) volume volume :=
    measurePreserving_add_left volume (-intVec k)
  rw [heq_lp]
  exact hf_ind.comp_measurePreserving hmp_neg

private lemma eLpNorm_indicator_wrapUnit {d : ℕ} {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}
    {f : Euc d → F} (hf : AEStronglyMeasurable f (torusMeasure d)) (k : Fin d → ℤ) :
    eLpNorm ((intVec k +ᵥ unitCube d).indicator (f ∘ wrapUnit)) p volume =
      eLpNorm f p (torusMeasure d) := by
  have hmp_neg : MeasurePreserving (fun x : Euc d ↦ -intVec k + x) volume volume :=
    measurePreserving_add_left volume (-intVec k)
  have heq_lp : (intVec k +ᵥ unitCube d).indicator (f ∘ wrapUnit) =
      (unitCube d).indicator f ∘ (fun x : Euc d ↦ -intVec k + x) := by
    funext x
    by_cases hy : -intVec k + x ∈ unitCube d
    · have hx : x ∈ intVec k +ᵥ unitCube d := ⟨-intVec k + x, hy, by simp⟩
      have hwrap : wrapUnit x = -intVec k + x := by
        conv_lhs => rw [show x = intVec k + (-intVec k + x) by simp]
        exact wrapUnit_vadd_eq k hy
      rw [Set.indicator_of_mem hx, Function.comp_apply, Function.comp_apply,
        Set.indicator_of_mem hy, hwrap]
    · have hnx : x ∉ intVec k +ᵥ unitCube d := by
        rintro ⟨y, hy', rfl⟩
        exact hy (by simpa [vadd_eq_add] using hy')
      rw [Set.indicator_of_notMem hnx, Function.comp_apply, Set.indicator_of_notMem hy]
  have hf_meas : AEStronglyMeasurable f (volume.restrict (unitCube d)) := by
    rw [← torusMeasure_eq]; exact hf
  have hf_ind : AEStronglyMeasurable ((unitCube d).indicator f) volume :=
    (aestronglyMeasurable_indicator_iff (measurableSet_unitCube d)).mpr hf_meas
  rw [heq_lp, eLpNorm_comp_measurePreserving hf_ind hmp_neg,
    eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_unitCube d).nullMeasurableSet,
    ← torusMeasure_eq]

private lemma memLp_wrapUnit_of_bound {d M : ℕ} {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} {f : Euc d → F} (hf : MemLp f p (torusMeasure d))
    {s : Set (Euc d)} (hs : MeasurableSet s)
    (hb : ∀ x ∈ s, ∀ i : Fin d, |x i| ≤ M + 1 / 2) :
    MemLp (f ∘ wrapUnit) p (volume.restrict s) := by
  let S := cubeBoxFinset d (M + 1)
  have hsum_mem : MemLp (fun x ↦ ∑ k ∈ S, (intVec k +ᵥ unitCube d).indicator (f ∘ wrapUnit) x)
      p volume :=
    memLp_sum_finset S fun k _ ↦ indicator_wrapUnit_memLp hf k
  have hae : (f ∘ wrapUnit) =ᵐ[volume.restrict s]
      fun x ↦ ∑ k ∈ S, (intVec k +ᵥ unitCube d).indicator (f ∘ wrapUnit) x := by
    have hcompl : {a : Euc d | ∀ k : Fin d → ℤ, a ∉ intVec k +ᵥ unitCube d} =
        Set.univ \ ⋃ k : Fin d → ℤ, intVec k +ᵥ unitCube d := by
      ext a; simp
    have hnull : ∀ᵐ x ∂volume, x ∉ Set.univ \ ⋃ k : Fin d → ℤ, intVec k +ᵥ unitCube d := by
      rw [ae_iff]
      simpa only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion, not_exists, not_not,
        hcompl] using volume_compl_iUnion_unitCube_eq_zero d
    have hmem_s : ∀ᵐ x ∂volume.restrict s, x ∈ s := ae_restrict_mem hs
    filter_upwards [ae_restrict_of_ae hnull, hmem_s] with x hx hxs
    have hcov : x ∈ ⋃ k : Fin d → ℤ, intVec k +ᵥ unitCube d := by
      by_contra hc; exact hx ⟨Set.mem_univ x, hc⟩
    rcases Set.mem_iUnion.mp hcov with ⟨k₀, hk₀⟩
    have hk₀S : k₀ ∈ S := subset_iUnion_cubeBox_of_bound (hb x hxs) hk₀
    rw [Finset.sum_eq_single k₀]
    · exact (Set.indicator_of_mem hk₀ _).symm
    · intro k _ hkne
      have hnot : x ∉ intVec k +ᵥ unitCube d := fun hk ↦
        False.elim (Set.disjoint_left.mp (unitCube_vadd_pairwise_disjoint d hkne) hk hk₀)
      exact Set.indicator_of_notMem hnot _
    · intro hc; exact absurd hk₀S hc
  exact (hsum_mem.mono_measure Measure.restrict_le_self).ae_eq hae.symm

/-- Periodically wrapping an `L^p(𝕋^d)` function via `wrapUnit` preserves `L^p` bounds on
any measurable bounded subset `s`, scaled by the covering box cardinality. -/
theorem eLpNorm_wrapUnit_le_card_mul {d M : ℕ} {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Euc d → F} (hf : AEStronglyMeasurable f (torusMeasure d))
    {s : Set (Euc d)} (hs : MeasurableSet s)
    (hb : ∀ x ∈ s, ∀ i : Fin d, |x i| ≤ M + 1 / 2) :
    eLpNorm (f ∘ wrapUnit) p (volume.restrict s) ≤
      ((cubeBoxFinset d (M + 1)).card : ℝ≥0∞) * eLpNorm f p (torusMeasure d) := by
  let S := cubeBoxFinset d (M + 1)
  have hae : (f ∘ wrapUnit) =ᵐ[volume.restrict s]
      fun x ↦ ∑ k ∈ S, (intVec k +ᵥ unitCube d).indicator (f ∘ wrapUnit) x := by
    have hcompl : {a : Euc d | ∀ k : Fin d → ℤ, a ∉ intVec k +ᵥ unitCube d} =
        Set.univ \ ⋃ k : Fin d → ℤ, intVec k +ᵥ unitCube d := by
      ext a; simp
    have hnull : ∀ᵐ x ∂volume, x ∉ Set.univ \ ⋃ k : Fin d → ℤ, intVec k +ᵥ unitCube d := by
      rw [ae_iff]
      simpa only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion, not_exists, not_not,
        hcompl] using volume_compl_iUnion_unitCube_eq_zero d
    have hmem_s : ∀ᵐ x ∂volume.restrict s, x ∈ s := ae_restrict_mem hs
    filter_upwards [ae_restrict_of_ae hnull, hmem_s] with x hx hxs
    have hcov : x ∈ ⋃ k : Fin d → ℤ, intVec k +ᵥ unitCube d := by
      by_contra hc; exact hx ⟨Set.mem_univ x, hc⟩
    rcases Set.mem_iUnion.mp hcov with ⟨k₀, hk₀⟩
    have hk₀S : k₀ ∈ S := subset_iUnion_cubeBox_of_bound (hb x hxs) hk₀
    rw [Finset.sum_eq_single k₀]
    · exact (Set.indicator_of_mem hk₀ _).symm
    · intro k _ hkne
      have hnot : x ∉ intVec k +ᵥ unitCube d := fun hk ↦
        False.elim (Set.disjoint_left.mp (unitCube_vadd_pairwise_disjoint d hkne) hk hk₀)
      exact Set.indicator_of_notMem hnot _
    · intro hc; exact absurd hk₀S hc
  calc eLpNorm (f ∘ wrapUnit) p (volume.restrict s)
      = eLpNorm (fun x ↦ ∑ k ∈ S, (intVec k +ᵥ unitCube d).indicator (f ∘ wrapUnit) x)
          p (volume.restrict s) := eLpNorm_congr_ae hae
    _ ≤ eLpNorm (fun x ↦ ∑ k ∈ S, (intVec k +ᵥ unitCube d).indicator (f ∘ wrapUnit) x)
          p volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ ∑ k ∈ S, eLpNorm ((intVec k +ᵥ unitCube d).indicator (f ∘ wrapUnit)) p volume := by
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s' ha ih =>
          have hfun : (fun x ↦ ∑ k ∈ insert a s',
              (intVec k +ᵥ unitCube d).indicator (f ∘ wrapUnit) x) =
              fun x ↦ (intVec a +ᵥ unitCube d).indicator (f ∘ wrapUnit) x +
                ∑ k ∈ s', (intVec k +ᵥ unitCube d).indicator (f ∘ wrapUnit) x := by
            funext x; rw [Finset.sum_insert ha]
          rw [hfun, Finset.sum_insert ha]
          exact (eLpNorm_add_le hp).trans (add_le_add le_rfl ih)
    _ = ∑ _k ∈ S, eLpNorm f p (torusMeasure d) := by
        refine Finset.sum_congr rfl fun k _ ↦ eLpNorm_indicator_wrapUnit hf k
    _ = (S.card : ℝ≥0∞) * eLpNorm f p (torusMeasure d) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Periodically wrapping an integrable torus function gives a locally integrable function
on `ℝ^d`. -/
theorem locallyIntegrable_wrapUnit {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : Euc d → F} (hf : Integrable f (torusMeasure d)) :
    LocallyIntegrable (f ∘ wrapUnit) volume := by
  intro x₀
  refine ⟨Metric.ball x₀ 1, Metric.ball_mem_nhds x₀ zero_lt_one, ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_ge (‖x₀‖ + 1)
  have hb : ∀ x ∈ Metric.ball x₀ 1, ∀ i : Fin d, |x i| ≤ M + 1 / 2 := fun x hx i ↦ by
    have hxi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
    have hdist : ‖x - x₀‖ ≤ 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hx).le
    have hnx : ‖x‖ ≤ ‖x₀‖ + 1 := by
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖x₀‖ := add_le_add hdist le_rfl
        _ = ‖x₀‖ + 1 := add_comm _ _
    linarith [hxi, hnx, hM]
  exact memLp_one_iff_integrable.mp
    (memLp_wrapUnit_of_bound (memLp_one_iff_integrable.mpr hf) measurableSet_ball hb)

private lemma setIntegral_mul_wrapUnit_vadd {d : ℕ} {h f : Euc d → ℝ} (k : Fin d → ℤ) :
    ∫ x in intVec k +ᵥ unitCube d, h x * f (wrapUnit x) ∂volume =
      ∫ y in unitCube d, h (y + intVec k) * f y ∂volume := by
  rw [← integral_indicator ((measurableSet_unitCube d).const_vadd (intVec k)),
    ← integral_indicator (measurableSet_unitCube d)]
  have hcomp : (fun y : Euc d ↦
      (intVec k +ᵥ unitCube d).indicator (fun x ↦ h x * f (wrapUnit x)) (intVec k + y)) =
      (unitCube d).indicator fun y ↦ h (y + intVec k) * f y := by
    funext y
    by_cases hy : y ∈ unitCube d
    · have hmem : intVec k + y ∈ intVec k +ᵥ unitCube d := ⟨y, hy, rfl⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy, wrapUnit_vadd_eq k hy,
        add_comm (intVec k) y]
    · have hny : intVec k + y ∉ intVec k +ᵥ unitCube d := by
        rintro ⟨z, hz, hz_eq⟩
        exact hy ((add_left_cancel hz_eq) ▸ hz)
      rw [Set.indicator_of_notMem hny, Set.indicator_of_notMem hy]
  rw [← integral_add_left_eq_self
    (fun x ↦ (intVec k +ᵥ unitCube d).indicator (fun x ↦ h x * f (wrapUnit x)) x) (intVec k)]
  rw [hcomp]

private lemma integral_compactContinuous_wrapUnit_eq_sum {d M : ℕ} {h : Euc d → ℝ}
    (hcont : Continuous h) (h_out : ∀ x : Euc d, x ∉ Metric.closedBall 0 M → h x = 0)
    {f : Euc d → ℝ} (hf : Integrable f (torusMeasure d)) :
    Integrable (fun x ↦ h x * f (wrapUnit x)) volume ∧
    ∫ x, h x * f (wrapUnit x) ∂volume =
      ∑ k ∈ cubeBoxFinset d (M + 1), ∫ y in unitCube d, h (y - intVec k) * f y ∂volume := by
  let S := cubeBoxFinset d (M + 1)
  let A : (Fin d → ℤ) → Set (Euc d) := fun k ↦ intVec k +ᵥ unitCube d
  have hA_meas : ∀ k : Fin d → ℤ, MeasurableSet (A k) := fun k ↦
    (measurableSet_unitCube d).const_vadd (intVec k)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Euc d) M).exists_bound_of_continuousOn
    hcont.continuousOn
  have hC_all : ∀ x : Euc d, |h x| ≤ C := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : Euc d) M
    · simpa [Real.norm_eq_abs] using hC x hx
    · rw [h_out x hx, abs_zero]
      have hx0 : (0 : Euc d) ∈ Metric.closedBall (0 : Euc d) M :=
        Metric.mem_closedBall_self (by positivity)
      exact (abs_nonneg (h 0)).trans (by simpa [Real.norm_eq_abs] using hC 0 hx0)
  let C' : ℝ := max C 0
  have hprod_mem : ∀ k : Fin d → ℤ,
      Integrable ((A k).indicator fun x ↦ h x * f (wrapUnit x)) volume := fun k ↦ by
    have hk_int : Integrable ((A k).indicator (f ∘ wrapUnit)) volume :=
      memLp_one_iff_integrable.mp (indicator_wrapUnit_memLp (memLp_one_iff_integrable.mpr hf) k)
    have hsm : AEStronglyMeasurable ((A k).indicator fun x ↦ h x * f (wrapUnit x)) volume := by
      have heq : ((A k).indicator fun x ↦ h x * f (wrapUnit x)) =
          fun x ↦ h x * ((A k).indicator (f ∘ wrapUnit) x) := by
        funext x
        by_cases hx : x ∈ A k <;> simp [hx]
      rw [heq]
      exact hcont.aestronglyMeasurable.mul hk_int.aestronglyMeasurable
    refine (hk_int.norm.const_mul C').mono' hsm (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ A k
    · simp only [Set.indicator_of_mem hx, Function.comp_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC_all x).trans (le_max_left _ _)) (abs_nonneg _)
    · simp [Set.indicator_of_notMem hx]
  have hsum_int : Integrable
      (fun x ↦ ∑ k ∈ S, (A k).indicator (fun x ↦ h x * f (wrapUnit x)) x) volume :=
    integrable_sum_finset S fun k _ ↦ hprod_mem k
  have hae : (fun x ↦ h x * f (wrapUnit x)) =ᵐ[volume]
      fun x ↦ ∑ k ∈ S, (A k).indicator (fun x ↦ h x * f (wrapUnit x)) x := by
    have hcompl : {a : Euc d | ∀ k : Fin d → ℤ, a ∉ intVec k +ᵥ unitCube d} =
        Set.univ \ ⋃ k : Fin d → ℤ, intVec k +ᵥ unitCube d := by
      ext a; simp
    have hnull : ∀ᵐ x ∂volume, x ∉ Set.univ \ ⋃ k : Fin d → ℤ, intVec k +ᵥ unitCube d := by
      rw [ae_iff]
      simpa only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion, not_exists, not_not,
        hcompl] using volume_compl_iUnion_unitCube_eq_zero d
    filter_upwards [hnull] with x hx
    have hcov : x ∈ ⋃ k : Fin d → ℤ, A k := by
      by_contra hc; exact hx ⟨Set.mem_univ x, hc⟩
    rcases Set.mem_iUnion.mp hcov with ⟨k₀, hk₀⟩
    by_cases hk₀S : k₀ ∈ S
    · rw [Finset.sum_eq_single k₀]
      · exact (Set.indicator_of_mem hk₀ (fun x ↦ h x * f (wrapUnit x))).symm
      · intro k _ hkne
        have hnot : x ∉ A k := fun hk ↦
          False.elim (Set.disjoint_left.mp (unitCube_vadd_pairwise_disjoint d hkne) hk hk₀)
        exact Set.indicator_of_notMem hnot _
      · intro hc; exact absurd hk₀S hc
    · have hnot_ball : x ∉ Metric.closedBall (0 : Euc d) M := by
        intro hmem
        apply hk₀S
        refine subset_iUnion_cubeBox_of_bound (fun i ↦ ?_) hk₀
        exact (PiLp.norm_apply_le x i).trans
          (le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hmem) (by linarith))
      have hx0 : h x = 0 := h_out x hnot_ball
      have hzero_sum : ∑ k ∈ S, (A k).indicator (fun x ↦ h x * f (wrapUnit x)) x = 0 := by
        refine Finset.sum_eq_zero fun k hkS ↦ ?_
        have hnot : x ∉ A k := fun hk ↦ by
          have hkeq : k = k₀ := by
            by_contra hne
            exact Set.disjoint_left.mp (unitCube_vadd_pairwise_disjoint d hne) hk hk₀
          exact hk₀S (hkeq ▸ hkS)
        exact Set.indicator_of_notMem hnot _
      simp [hx0, hzero_sum]
  refine ⟨hsum_int.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_sum_finset S fun k _ ↦ hprod_mem k]
  calc ∑ k ∈ S, ∫ x, (A k).indicator (fun x ↦ h x * f (wrapUnit x)) x ∂volume
      = ∑ k ∈ S, ∫ x in A k, h x * f (wrapUnit x) ∂volume :=
        Finset.sum_congr rfl fun k _ ↦ integral_indicator (hA_meas k)
    _ = ∑ k ∈ S, ∫ y in unitCube d, h (y + intVec k) * f y ∂volume :=
        Finset.sum_congr rfl fun k _ ↦ setIntegral_mul_wrapUnit_vadd k
    _ = ∑ k ∈ S, ∫ y in unitCube d, h (y - intVec k) * f y ∂volume := by
        refine Finset.sum_equiv (Equiv.neg _) (fun k ↦ ?_) (fun k _ ↦ ?_)
        · simpa only [Equiv.neg_apply] using
            (neg_mem_cubeBoxFinset_iff (d := d) (M := M + 1) (k := k)).symm
        · have hvec : ∀ y : Euc d, y - intVec (-k) = y + intVec k := fun y ↦ by
            ext i; simp [intVec_apply, sub_eq_add_neg]
          refine setIntegral_congr_fun (measurableSet_unitCube d) fun y _ ↦ ?_
          rw [Equiv.neg_apply, hvec y]

private lemma integrable_continuous_mul_torus {d : ℕ} {h f : Euc d → ℝ}
    (hcont : Continuous h) (hf : Integrable f (torusMeasure d)) :
    Integrable (fun y ↦ h y * f y) (torusMeasure d) := by
  obtain ⟨C, hC⟩ := (isCompact_closure_unitCube d).exists_bound_of_continuousOn hcont.continuousOn
  let C' : ℝ := max C 0
  refine (hf.norm.const_mul C').mono' (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  have hmem : ∀ᵐ y ∂torusMeasure d, y ∈ closure (unitCube d) := by
    refine ae_mono (Measure.restrict_mono subset_closure le_rfl) ?_
    exact ae_restrict_mem isClosed_closure.measurableSet
  filter_upwards [hmem] with y hy
  have hCy : |h y| ≤ C := by simpa [Real.norm_eq_abs] using hC y hy
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hCy.trans (le_max_left _ _)) (abs_nonneg _)

private lemma unitCube_translate_disjoint_gen {d : ℕ} {x₀ : Euc d} {M : ℕ}
    {φ : Euc d → ℝ} (hsupp : tsupport φ ⊆ Metric.closedBall 0 M)
    {y : Euc d} (hy : y ∈ Metric.ball x₀ 1) {k : Fin d → ℤ}
    (hk : φ (y - intVec k) ≠ 0) :
    k ∈ Fintype.piFinset fun i : Fin d ↦ Finset.Icc (⌊x₀ i⌋ - (M : ℤ) - 2)
      (⌈x₀ i⌉ + (M : ℤ) + 2) := by
  have hmem : y - intVec k ∈ Metric.closedBall 0 M :=
    hsupp (subset_tsupport φ (Function.mem_support.mpr hk))
  have hnorm : ‖y - intVec k‖ ≤ M := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hyx : ‖y - x₀‖ < 1 := Metric.mem_ball.mp hy
  rw [Fintype.mem_piFinset]
  intro i
  have hi1 : |(y - x₀) i| < 1 := by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ i).trans_lt hyx
  have hi2 : |(y - intVec k) i| ≤ M := by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ i).trans hnorm
  simp only [PiLp.sub_apply, intVec_apply, abs_lt, abs_le] at hi1 hi2
  have hfl : (⌊x₀ i⌋ : ℝ) ≤ x₀ i := Int.floor_le _
  have hcl : x₀ i ≤ (⌈x₀ i⌉ : ℝ) := Int.le_ceil _
  have hlo : ((⌊x₀ i⌋ - (M : ℤ) - 2 : ℤ) : ℝ) ≤ k i := by push_cast; linarith
  have hhi : (k i : ℝ) ≤ ((⌈x₀ i⌉ + (M : ℤ) + 2 : ℤ) : ℝ) := by push_cast; linarith
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private lemma isPeriodicContDiff_periodize {d : ℕ} {φ : Euc d → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    IsPeriodicContDiff 1 (fun x ↦ ∑' k : Fin d → ℤ, φ (x - intVec k)) := by
  let ψ : Euc d → ℝ := fun x ↦ ∑' k : Fin d → ℤ, φ (x - intVec k)
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := exists_nat_ge R
  have hsub : tsupport φ ⊆ Metric.closedBall 0 M :=
    hR.trans (Metric.closedBall_subset_closedBall hM)
  refine ⟨?_, fun x m ↦ ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x₀
    let S := Fintype.piFinset fun i : Fin d ↦
      Finset.Icc (⌊x₀ i⌋ - (M : ℤ) - 2) (⌈x₀ i⌉ + (M : ℤ) + 2)
    have heq : ψ =ᶠ[𝓝 x₀] fun y ↦ ∑ k ∈ S, φ (y - intVec k) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun y hy ↦ ?_
      refine tsum_eq_sum fun k hk ↦ ?_
      by_contra hne
      exact hk (unitCube_translate_disjoint_gen hsub hy hne)
    have hsum : ContDiff ℝ 1 (fun y ↦ ∑ k ∈ S, φ (y - intVec k)) :=
      ContDiff.sum fun k _ ↦ hφ.comp (contDiff_id.sub contDiff_const)
    exact hsum.contDiffAt.congr_of_eventuallyEq heq
  · dsimp only [ψ]
    rw [← (Equiv.subRight m).tsum_eq (fun k ↦ φ (x - intVec k))]
    refine tsum_congr fun k ↦ ?_
    have hvec : x + intVec m - intVec k = x - intVec (Equiv.subRight m k) := by
      ext i; simp [intVec_apply, Equiv.subRight]; ring
    rw [hvec]

/-- Periodically wrapping `u` and its periodic weak gradient `g` yields a `TauCeti` weak Fréchet
derivative on `enlargedCubeOpen d`. -/
theorem hasWeakFDerivOn_wrapUnit {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    (hg_wk : HasPeriodicWeakGrad u g) :
    HasWeakFDerivOn volume (enlargedCubeOpen d) (u ∘ wrapUnit)
      (fun x ↦ innerSL ℝ (g (wrapUnit x))) := by
  let uWrap : Euc d → ℝ := u ∘ wrapUnit
  let gWrap : Euc d → Euc d := g ∘ wrapUnit
  have hu_loc : LocallyIntegrable uWrap volume := locallyIntegrable_wrapUnit hg_wk.integrable
  have hU_loc : LocallyIntegrable (fun x ↦ innerSL ℝ (gWrap x)) volume := by
    have hg_loc : LocallyIntegrable gWrap volume :=
      locallyIntegrable_wrapUnit hg_wk.integrable_grad
    intro x₀
    obtain ⟨s, hs, hi⟩ := hg_loc x₀
    exact ⟨s, hs, (innerSL ℝ (E := Euc d)).integrable_comp hi⟩
  refine hasWeakFDerivOn_of_forall_integral_fderiv_smul hu_loc hU_loc
    (fun φ hφ hcomp v ↦ ?_) (enlargedCubeOpen d)
  obtain ⟨R, hR⟩ := hcomp.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := exists_nat_ge (max R 0 + 1)
  let S := cubeBoxFinset d (M + 1)
  let ψ : Euc d → ℝ := fun x ↦ ∑' k : Fin d → ℤ, φ (x - intVec k)
  have hψ : IsPeriodicContDiff 1 ψ := isPeriodicContDiff_periodize hφ hcomp
  have hsub_M : tsupport φ ⊆ Metric.closedBall 0 M :=
    hR.trans (Metric.closedBall_subset_closedBall (le_trans (le_max_left _ _) (by linarith [hM])))
  have hψ_fin : ∀ y ∈ unitCube d, ψ y = ∑ k ∈ S, φ (y - intVec k) := fun y hy ↦ by
    refine tsum_eq_sum fun k hk ↦ ?_
    by_contra hne
    have hmem : y - intVec k ∈ Metric.closedBall 0 M :=
      hsub_M (subset_tsupport φ (Function.mem_support.mpr hne))
    apply hk
    rw [mem_cubeBoxFinset_iff]
    intro i
    have hyi := hy i
    rw [Set.mem_Ioo] at hyi
    have hnorm : ‖y - intVec k‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have hni : |(y - intVec k) i| ≤ M := by
      rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ i).trans hnorm
    simp only [PiLp.sub_apply, intVec_apply, abs_le] at hni
    have hlo : (-(M + 1 : ℤ) : ℝ) ≤ k i := by push_cast; linarith [hyi.1, hyi.2]
    have hhi : (k i : ℝ) ≤ (M + 1 : ℤ) := by push_cast; linarith [hyi.1, hyi.2]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hψ_loc : ∀ y ∈ unitCube d, ψ =ᶠ[𝓝 y] fun z ↦ ∑ k ∈ S, φ (z - intVec k) := fun y hy ↦
    Filter.eventually_of_mem ((isOpen_unitCube d).mem_nhds hy) fun z hz ↦ hψ_fin z hz
  have hfderiv_ψ : ∀ y ∈ unitCube d,
      fderiv ℝ ψ y v = ∑ k ∈ S, fderiv ℝ φ (y - intVec k) v := fun y hy ↦ by
    rw [(hψ_loc y hy).fderiv_eq]
    have hfun : (fun z ↦ ∑ k ∈ S, φ (z - intVec k)) = ∑ k ∈ S, fun z ↦ φ (z - intVec k) := by
      ext z; simp
    have hsum : fderiv ℝ (∑ k ∈ S, fun z ↦ φ (z - intVec k)) y =
        ∑ k ∈ S, fderiv ℝ (fun z ↦ φ (z - intVec k)) y :=
      fderiv_sum fun k _ ↦
        ((hφ.differentiable one_ne_zero).comp (differentiable_id.sub_const _)).differentiableAt
    rw [hfun, hsum, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc : fderiv ℝ (fun z ↦ φ (z - intVec k)) y = fderiv ℝ φ (y - intVec k) := by
      simpa [Function.comp_def] using
        (((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp y
          ((hasFDerivAt_id y).sub_const (intVec k))).fderiv
    rw [hc]
  have hL_split := integral_compactContinuous_wrapUnit_eq_sum (M := M)
    (h := fun x ↦ fderiv ℝ φ x v)
    (continuous_id.clm_apply continuous_const |>.comp
      ((hφ.continuous_fderiv one_ne_zero)))
    (fun x hx ↦ by
      have hx0 : x ∉ tsupport φ := fun hm ↦ hx (hsub_M hm)
      rw [(notMem_tsupport_iff_eventuallyEq.mp hx0).fderiv_eq]; simp)
    hg_wk.integrable
  let g_v : Euc d → ℝ := fun y ↦ ⟪g y, v⟫_ℝ
  have hgv_int : Integrable g_v (torusMeasure d) :=
    (innerSL ℝ v).integrable_comp hg_wk.integrable_grad |>.congr (ae_of_all _ fun y ↦ by
      simp [g_v, innerSL_apply_apply, real_inner_comm])
  have hR_split := integral_compactContinuous_wrapUnit_eq_sum (M := M) (h := φ)
    hφ.continuous (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsub_M hm)) hgv_int
  have hLHS_eq : ∑ k ∈ S, ∫ y in unitCube d, fderiv ℝ φ (y - intVec k) v * u y ∂volume =
      ∫ y in unitCube d, u y * fderiv ℝ ψ y v ∂volume := by
    have hcomm : ∀ k : Fin d → ℤ,
        ∫ y in unitCube d, fderiv ℝ φ (y - intVec k) v * u y ∂volume =
          ∫ y in unitCube d, u y * fderiv ℝ φ (y - intVec k) v ∂volume := fun k ↦
      setIntegral_congr_fun (measurableSet_unitCube d) fun y _ ↦ mul_comm _ _
    rw [Finset.sum_congr rfl fun k _ ↦ hcomm k, ← integral_sum_finset S]
    · refine setIntegral_congr_fun (measurableSet_unitCube d) fun y hy ↦ ?_
      rw [← Finset.mul_sum, ← hfderiv_ψ y hy]
    · intro k _
      have hc : Continuous (fun y ↦ fderiv ℝ φ (y - intVec k) v) :=
        ((hφ.continuous_fderiv one_ne_zero).comp (continuous_id.sub continuous_const)).clm_apply
          continuous_const
      have hint := integrable_continuous_mul_torus hc hg_wk.integrable
      rw [torusMeasure_eq] at hint
      simpa [mul_comm] using hint
  have hRHS_eq : ∑ k ∈ S, ∫ y in unitCube d, φ (y - intVec k) * g_v y ∂volume =
      ∫ y in unitCube d, ψ y * g_v y ∂volume := by
    rw [← integral_sum_finset S]
    · refine setIntegral_congr_fun (measurableSet_unitCube d) fun y hy ↦ ?_
      rw [← Finset.sum_mul, ← hψ_fin y hy]
    · intro k _
      have hc : Continuous (fun y ↦ φ (y - intVec k)) :=
        hφ.continuous.comp (continuous_id.sub continuous_const)
      have hint := integrable_continuous_mul_torus hc hgv_int
      rw [torusMeasure_eq] at hint
      exact hint
  let L : Euc d →L[ℝ] ℝ := innerSL ℝ v
  have hcomm1 :=
    L.integral_comp_comm (integrable_smul_periodicContDiff hg_wk.integrable hψ.gradient_of_one)
  have hcomm2 := L.integral_comp_comm
    (integrable_periodicContDiff_smul (hψ.of_le (zero_le : (0 : WithTop ℕ∞) ≤ 1))
      hg_wk.integrable_grad)
  rw [torusMeasure_eq] at hcomm1 hcomm2
  have h1 : (fun y ↦ L (u y • ∇ ψ y)) = fun y ↦ u y * fderiv ℝ ψ y v := by
    funext y
    simp only [L, innerSL_apply_apply, real_inner_smul_right]
    congr 1
    rw [real_inner_comm, ← InnerProductSpace.toDual_symm_apply]
    rfl
  have h2 : (fun y ↦ L (ψ y • g y)) = fun y ↦ ψ y * g_v y := by
    funext y
    simp only [L, g_v, innerSL_apply_apply, real_inner_smul_right, real_inner_comm]
  have heq_wk : ∫ y in unitCube d, u y • ∇ ψ y = - ∫ y in unitCube d, ψ y • g y :=
    hg_wk.integral_smul_gradient hψ
  have hmid : ∫ y in unitCube d, u y * fderiv ℝ ψ y v =
      - ∫ y in unitCube d, ψ y * g_v y := by
    rw [← h1, hcomm1, heq_wk, map_neg, ← hcomm2, h2]
  have hRHS_val : - ∫ y in unitCube d, ψ y * g_v y ∂volume =
      - ∫ x, φ x * g_v (wrapUnit x) ∂volume := by
    rw [← hRHS_eq, ← hR_split.2]
  have hR_simp : ∫ x, φ x * g_v (wrapUnit x) ∂volume =
      ∫ x, φ x • (innerSL ℝ (gWrap x)) v ∂volume := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [g_v, gWrap, innerSL_apply_apply, real_inner_comm]
  calc ∫ x, fderiv ℝ φ x v • uWrap x ∂volume
      = ∫ x, fderiv ℝ φ x v * uWrap x ∂volume := rfl
    _ = ∑ k ∈ S, ∫ y in unitCube d, fderiv ℝ φ (y - intVec k) v * u y ∂volume := hL_split.2
    _ = ∫ y in unitCube d, u y * fderiv ℝ ψ y v ∂volume := hLHS_eq
    _ = - ∫ y in unitCube d, ψ y * g_v y ∂volume := hmid
    _ = - ∫ x, φ x * g_v (wrapUnit x) ∂volume := hRHS_val
    _ = - ∫ x, φ x • (innerSL ℝ (gWrap x)) v ∂volume := by rw [hR_simp]

private lemma enlargedCube_bound {d : ℕ} {x : Euc d} (hx : x ∈ (enlargedCubeOpen d : Set (Euc d))) :
    ∀ i : Fin d, |x i| ≤ (2 : ℕ) + 1 / 2 := fun i ↦ by
  have hxi := hx i
  exact abs_le.mpr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

private lemma toW1pEnlarged_memLp {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ}
    (hu : MemPeriodicW1p p u) :
    MemLp (u ∘ wrapUnit) p (volume.restrict ↑(enlargedCubeOpen d)) :=
  memLp_wrapUnit_of_bound hu.memLp (enlargedCubeOpen d).isOpen.measurableSet
    (fun _ hx ↦ enlargedCube_bound hx)

private lemma toW1pEnlarged_grad_memLp {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ}
    (hu : MemPeriodicW1p p u) :
    MemLp (periodicWeakGrad u ∘ wrapUnit) p (volume.restrict ↑(enlargedCubeOpen d)) :=
  memLp_wrapUnit_of_bound hu.memLp_grad (enlargedCubeOpen d).isOpen.measurableSet
    (fun _ hx ↦ enlargedCube_bound hx)

private lemma toW1pEnlarged_weak {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ}
    (hu : MemPeriodicW1p p u) :
    HasWeakFDerivOn volume (enlargedCubeOpen d)
      ((toW1pEnlarged_memLp hu).toLp (u ∘ wrapUnit))
      (fun x ↦
        innerSL ℝ (((toW1pEnlarged_grad_memLp hu).toLp (periodicWeakGrad u ∘ wrapUnit)) x)) := by
  have hU_weak := hasWeakFDerivOn_wrapUnit hu.hasPeriodicWeakGrad
  refine (hU_weak.congr_ae (toW1pEnlarged_memLp hu).coeFn_toLp.symm).congr_ae_deriv ?_
  filter_upwards [(toW1pEnlarged_grad_memLp hu).coeFn_toLp] with x hx
  rw [hx]; rfl

/-- Lift `u ∈ W^{1,p}(𝕋^d)` (via `wrapUnit`) to an element of `TauCeti.W1p` on
`enlargedCubeOpen d = (-3/2, 3/2)^d`. -/
private def toW1pEnlarged {d : ℕ} {p : ℝ≥0∞} (_hp : Fact (1 ≤ p)) {u : Euc d → ℝ}
    (hu : MemPeriodicW1p p u) : W1p volume (enlargedCubeOpen d) p :=
  W1p.mk ((toW1pEnlarged_memLp hu).toLp _) ((toW1pEnlarged_grad_memLp hu).toLp _)
    (toW1pEnlarged_weak hu)

private lemma value_toW1pEnlarged_ae_eq {d : ℕ} {p : ℝ≥0∞} (hp : Fact (1 ≤ p))
    {u : Euc d → ℝ} (hu : MemPeriodicW1p p u) :
    (W1p.value (toW1pEnlarged hp hu) : Euc d → ℝ) =ᵐ[torusMeasure d] u := by
  have h1 : (W1p.value (toW1pEnlarged hp hu) : Euc d → ℝ) =ᵐ[volume.restrict (enlargedCube d)]
      u ∘ wrapUnit := by
    dsimp only [toW1pEnlarged]
    rw [W1p.value_mk]
    exact MemLp.coeFn_toLp _
  have h2 : (W1p.value (toW1pEnlarged hp hu) : Euc d → ℝ) =ᵐ[torusMeasure d] u ∘ wrapUnit :=
    ae_restrict_of_ae_restrict_of_subset
      (subset_closure.trans (closure_unitCube_subset_enlargedCube d)) h1
  have hmem : ∀ᵐ x ∂torusMeasure d, x ∈ unitCube d :=
    ae_restrict_mem (measurableSet_unitCube d)
  filter_upwards [h2, hmem] with x hx hxc
  rw [hx, Function.comp_apply, wrapUnit_eq_self hxc]

private lemma enorm_toW1pEnlarged_le {d : ℕ} {p : ℝ≥0∞} (hp : Fact (1 ≤ p))
    {u : Euc d → ℝ} (hu : MemPeriodicW1p p u) :
    ‖toW1pEnlarged hp hu‖ₑ ≤
      ((cubeBoxFinset d 3).card : ℝ≥0∞) *
        (eLpNorm u p (torusMeasure d) + eLpNorm (periodicWeakGrad u) p (torusMeasure d)) := by
  have hb_enlarged : ∀ x ∈ enlargedCube d, ∀ i : Fin d, |x i| ≤ (2 : ℕ) + 1 / 2 := fun x hx i ↦ by
    have hxi := hx i
    exact abs_le.mpr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have hle := W1p.enorm_le_enorm_value_add_enorm_gradient (toW1pEnlarged hp hu)
  have hv : ‖W1p.value (toW1pEnlarged hp hu)‖ₑ =
      eLpNorm (u ∘ wrapUnit) p (volume.restrict (enlargedCube d)) := by
    dsimp only [toW1pEnlarged]
    rw [W1p.value_mk, Lp.eNorm_def]
    exact eLpNorm_congr_ae ((toW1pEnlarged_memLp hu).coeFn_toLp)
  have hg : ‖W1p.gradient (toW1pEnlarged hp hu)‖ₑ =
      eLpNorm (periodicWeakGrad u ∘ wrapUnit) p (volume.restrict (enlargedCube d)) := by
    dsimp only [toW1pEnlarged]
    rw [W1p.gradient_mk, Lp.eNorm_def]
    exact eLpNorm_congr_ae ((toW1pEnlarged_grad_memLp hu).coeFn_toLp)
  rw [hv, hg] at hle
  have h1 := eLpNorm_wrapUnit_le_card_mul hp.out hu.memLp.aestronglyMeasurable
    (isOpen_enlargedCube d).measurableSet hb_enlarged
  have h2 := eLpNorm_wrapUnit_le_card_mul hp.out hu.memLp_grad.aestronglyMeasurable
    (isOpen_enlargedCube d).measurableSet hb_enlarged
  calc ‖toW1pEnlarged hp hu‖ₑ
      ≤ eLpNorm (u ∘ wrapUnit) p (volume.restrict (enlargedCube d)) +
          eLpNorm (periodicWeakGrad u ∘ wrapUnit) p (volume.restrict (enlargedCube d)) := hle
    _ ≤ ((cubeBoxFinset d 3).card : ℝ≥0∞) * eLpNorm u p (torusMeasure d) +
          ((cubeBoxFinset d 3).card : ℝ≥0∞) * eLpNorm (periodicWeakGrad u) p (torusMeasure d) :=
        add_le_add h1 h2
    _ = ((cubeBoxFinset d 3).card : ℝ≥0∞) *
          (eLpNorm u p (torusMeasure d) + eLpNorm (periodicWeakGrad u) p (torusMeasure d)) := by
        rw [mul_add]

/-- **Periodic Sobolev inequality (`W^{1,p}(𝕋^d) ↪ L^q(𝕋^d)`, `1/p⋆ + 1/d = 1/p`)**. -/
theorem periodic_W1p_sobolev_le_of_inv_add (d : ℕ) {p pstar q : ℝ≥0∞}
    (hp1 : Fact (1 ≤ p)) (hpstar : pstar ≠ (∞ : ℝ≥0∞))
    (hexp : pstar⁻¹ + (d : ℝ≥0∞)⁻¹ = p⁻¹) (hq : q ≤ pstar) :
    ∃ C : ℝ≥0, ∀ u : Euc d → ℝ, MemPeriodicW1p p u →
      MemLp u q (torusMeasure d) ∧
      eLpNorm u q (torusMeasure d) ≤
        C * (eLpNorm u p (torusMeasure d) + eLpNorm (periodicWeakGrad u) p (torusMeasure d)) := by
  obtain ⟨C₀, hC₀⟩ := W1p.exists_eLpNorm_value_le_of_isCompact_closure
    (mu := volume) (Omega := enlargedCubeOpen d) hpstar
    (by simpa [finrank_euclideanSpace_fin] using hexp)
    (isCompact_closure_unitCube d) (closure_unitCube_subset_enlargedCube d) hq
  refine ⟨C₀ * (cubeBoxFinset d 3).card, fun u hu ↦ ?_⟩
  have heq : eLpNorm u q (torusMeasure d) ≤
      (C₀ * (cubeBoxFinset d 3).card : ℝ≥0) *
        (eLpNorm u p (torusMeasure d) + eLpNorm (periodicWeakGrad u) p (torusMeasure d)) := by
    calc eLpNorm u q (torusMeasure d)
        = eLpNorm (W1p.value (toW1pEnlarged hp1 hu) : Euc d → ℝ) q (torusMeasure d) :=
          eLpNorm_congr_ae (value_toW1pEnlarged_ae_eq hp1 hu).symm
      _ ≤ C₀ * ‖toW1pEnlarged hp1 hu‖ₑ := hC₀ (toW1pEnlarged hp1 hu)
      _ ≤ C₀ * (((cubeBoxFinset d 3).card : ℝ≥0∞) *
            (eLpNorm u p (torusMeasure d) + eLpNorm (periodicWeakGrad u) p (torusMeasure d))) := by
          have := enorm_toW1pEnlarged_le hp1 hu
          gcongr
      _ = ((C₀ * (cubeBoxFinset d 3).card : ℝ≥0) : ℝ≥0∞) *
            (eLpNorm u p (torusMeasure d) + eLpNorm (periodicWeakGrad u) p (torusMeasure d)) := by
          push_cast; ring
  have hfin : ((C₀ * (cubeBoxFinset d 3).card : ℝ≥0) : ℝ≥0∞) *
      (eLpNorm u p (torusMeasure d) + eLpNorm (periodicWeakGrad u) p (torusMeasure d)) <
        (∞ : ℝ≥0∞) :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.mpr ⟨hu.memLp.eLpNorm_lt_top, hu.memLp_grad.eLpNorm_lt_top⟩)
  exact ⟨memLp_iff.mpr (heq.trans_lt hfin), heq⟩

/-- **Periodic Sobolev inequality for arbitrary finite gain `1/q - 1/s ≤ 1/d`**. -/
theorem periodic_W1p_sobolev_le_of_inv_sub_inv_le {d : ℕ} (hd : 0 < d) {q s : ℝ≥0}
    (hq1 : Fact (1 ≤ (q : ℝ≥0∞))) (hqs : q ≤ s)
    (hgap : (q : ℝ)⁻¹ - (s : ℝ)⁻¹ ≤ (d : ℝ)⁻¹) :
    ∃ C : ℝ≥0, ∀ u : Euc d → ℝ, MemPeriodicW1p (q : ℝ≥0∞) u →
      MemLp u (s : ℝ≥0∞) (torusMeasure d) ∧
      eLpNorm u (s : ℝ≥0∞) (torusMeasure d) ≤
        C * (eLpNorm u q (torusMeasure d) +
          eLpNorm (periodicWeakGrad u) q (torusMeasure d)) := by
  have hne : NeZero d := ⟨hd.ne'⟩
  have hnt : Nontrivial (Euc d) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), 0, fun h ↦ by
      have := congrArg (fun v : Euc d ↦ v ⟨0, hd⟩) h
      simp [EuclideanSpace.single] at this⟩⟩
  obtain ⟨C₀, hC₀⟩ := W1p.exists_eLpNorm_value_le_of_inv_sub_inv_le
    (μ := volume) (Ω := enlargedCubeOpen d) hqs
    (by simpa [finrank_euclideanSpace_fin] using hgap)
    (isCompact_closure_unitCube d) (closure_unitCube_subset_enlargedCube d)
  refine ⟨C₀ * (cubeBoxFinset d 3).card, fun u hu ↦ ?_⟩
  have heq : eLpNorm u s (torusMeasure d) ≤
      ((C₀ * (cubeBoxFinset d 3).card : ℝ≥0) : ℝ≥0∞) *
        (eLpNorm u q (torusMeasure d) + eLpNorm (periodicWeakGrad u) q (torusMeasure d)) := by
    calc eLpNorm u s (torusMeasure d)
        = eLpNorm (W1p.value (toW1pEnlarged hq1 hu) : Euc d → ℝ) s (torusMeasure d) :=
          eLpNorm_congr_ae (value_toW1pEnlarged_ae_eq hq1 hu).symm
      _ ≤ C₀ * ‖toW1pEnlarged hq1 hu‖ₑ := hC₀ (toW1pEnlarged hq1 hu)
      _ ≤ C₀ * (((cubeBoxFinset d 3).card : ℝ≥0∞) *
            (eLpNorm u q (torusMeasure d) + eLpNorm (periodicWeakGrad u) q (torusMeasure d))) := by
          have := enorm_toW1pEnlarged_le hq1 hu
          gcongr
      _ = ((C₀ * (cubeBoxFinset d 3).card : ℝ≥0) : ℝ≥0∞) *
            (eLpNorm u q (torusMeasure d) + eLpNorm (periodicWeakGrad u) q (torusMeasure d)) := by
          push_cast; ring
  have hfin : ((C₀ * (cubeBoxFinset d 3).card : ℝ≥0) : ℝ≥0∞) *
      (eLpNorm u q (torusMeasure d) + eLpNorm (periodicWeakGrad u) q (torusMeasure d)) <
        (∞ : ℝ≥0∞) :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.mpr ⟨hu.memLp.eLpNorm_lt_top, hu.memLp_grad.eLpNorm_lt_top⟩)
  exact ⟨memLp_iff.mpr (heq.trans_lt hfin), heq⟩

/-- **Periodic Sobolev integrability at and above dimension (`d ≤ p`, all finite `r`)**. -/
theorem MemPeriodicW1p.memLp_of_dim_le {d : ℕ} {p : ℝ≥0∞} (hp1 : Fact (1 ≤ p))
    (hdp : (d : ℝ≥0∞) ≤ p) (r : ℝ≥0) {u : Euc d → ℝ} (hu : MemPeriodicW1p p u) :
    MemLp u r (torusMeasure d) := by
  have hm := W1p.memLp_value_of_isCompact_closure_of_finrank_le
    (μ := volume) (Ω := enlargedCubeOpen d)
    (by simpa [finrank_euclideanSpace_fin] using hdp)
    (isCompact_closure_unitCube d) (closure_unitCube_subset_enlargedCube d) r
    (toW1pEnlarged hp1 hu)
  exact hm.ae_eq (value_toW1pEnlarged_ae_eq hp1 hu)

/-- **Supercritical periodic Morrey embedding (`W^{1,q}(𝕋^d) ↪ L^∞(𝕋^d)`, `q > d`)**. -/
theorem periodic_W1p_lpInfty_le (d : ℕ) {q : ℝ≥0} (hq1 : Fact (1 ≤ (q : ℝ≥0∞)))
    (hq : (d : ℝ≥0) < q) :
    ∃ C : ℝ≥0, ∀ u : Euc d → ℝ, MemPeriodicW1p (q : ℝ≥0∞) u →
      MemLp u (∞ : ℝ≥0∞) (torusMeasure d) ∧
      eLpNorm u (∞ : ℝ≥0∞) (torusMeasure d) ≤
        C * (eLpNorm u q (torusMeasure d) +
          eLpNorm (periodicWeakGrad u) q (torusMeasure d)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, fun u hu ↦ ?_⟩
    have hconst : u = fun _ : Euc 0 ↦ u 0 := funext fun x ↦ congrArg u (Subsingleton.elim x 0)
    have hmeas : torusMeasure 0 Set.univ = 1 := by
      simp [torusMeasure, volume_unitCube]
    have hq0 : (q : ℝ≥0∞) ≠ 0 := by
      intro h0
      have h1 : (1 : ℝ≥0∞) ≤ 0 := h0 ▸ hq1.out
      exact absurd h1 (by simp)
    have hne0 : torusMeasure 0 ≠ 0 := fun h ↦ by simp [h] at hmeas
    have hlq : eLpNorm u q (torusMeasure 0) = ‖u 0‖ₑ := by
      conv_lhs => rw [hconst]
      rw [eLpNorm_const (u 0) hq0 hne0, hmeas, ENNReal.one_rpow, mul_one]
    have hli : eLpNorm u (∞ : ℝ≥0∞) (torusMeasure 0) ≤ ‖u 0‖ₑ := by
      have hb := eLpNorm_le_of_ae_bound (p := (∞ : ℝ≥0∞)) (μ := torusMeasure 0)
        hu.memLp.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [congrFun hconst x])
      simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul, ofReal_norm] using hb
    have heq : eLpNorm u (∞ : ℝ≥0∞) (torusMeasure 0) ≤
        ((1 : ℝ≥0) : ℝ≥0∞) *
          (eLpNorm u q (torusMeasure 0) + eLpNorm (periodicWeakGrad u) q (torusMeasure 0)) := by
      rw [ENNReal.coe_one, one_mul]
      exact hli.trans (hlq ▸ le_self_add)
    exact ⟨by rw [hconst]; exact memLp_const (u 0), heq⟩
  · have hnt : Nontrivial (Euc d) :=
      ⟨⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), 0, fun h ↦ by
        have := congrArg (fun v : Euc d ↦ v ⟨0, hd⟩) h
        simp [EuclideanSpace.single] at this⟩⟩
    obtain ⟨S, hS⟩ := W1p.exists_lpInftyEmbeddingL_of_isCompact_closure
      (μ := volume) (Ω := enlargedCubeOpen d)
      (by simpa [finrank_euclideanSpace_fin] using hq)
      (isCompact_closure_unitCube d) (closure_unitCube_subset_enlargedCube d)
    have hfinV : volume (unitCube d) ≠ (∞ : ℝ≥0∞) := by
      rw [volume_unitCube]; exact ENNReal.one_ne_top
    have hinf_fact : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
    obtain ⟨C₀, hC₀⟩ := W1p.exists_eLpNorm_value_le_of_ae_eq hfinV le_rfl S hS
    refine ⟨C₀ * (cubeBoxFinset d 3).card, fun u hu ↦ ?_⟩
    have hSn : eLpNorm (W1p.value (toW1pEnlarged hq1 hu) : Euc d → ℝ) (∞ : ℝ≥0∞)
          (torusMeasure d) ≤ C₀ * ‖toW1pEnlarged hq1 hu‖ₑ := by
      rw [torusMeasure_eq]
      exact hC₀ (toW1pEnlarged hq1 hu)
    have heq : eLpNorm u (∞ : ℝ≥0∞) (torusMeasure d) ≤
        ((C₀ * (cubeBoxFinset d 3).card : ℝ≥0) : ℝ≥0∞) *
          (eLpNorm u q (torusMeasure d) + eLpNorm (periodicWeakGrad u) q (torusMeasure d)) := by
      calc eLpNorm u (∞ : ℝ≥0∞) (torusMeasure d)
          = eLpNorm (W1p.value (toW1pEnlarged hq1 hu) : Euc d → ℝ) (∞ : ℝ≥0∞)
              (torusMeasure d) :=
            eLpNorm_congr_ae (value_toW1pEnlarged_ae_eq hq1 hu).symm
        _ ≤ C₀ * ‖toW1pEnlarged hq1 hu‖ₑ := hSn
        _ ≤ C₀ * (((cubeBoxFinset d 3).card : ℝ≥0∞) *
              (eLpNorm u q (torusMeasure d) +
                eLpNorm (periodicWeakGrad u) q (torusMeasure d))) := by
            have := enorm_toW1pEnlarged_le hq1 hu
            gcongr
        _ = ((C₀ * (cubeBoxFinset d 3).card : ℝ≥0) : ℝ≥0∞) *
              (eLpNorm u q (torusMeasure d) + eLpNorm (periodicWeakGrad u) q (torusMeasure d)) := by
            push_cast; ring
    have hfin : ((C₀ * (cubeBoxFinset d 3).card : ℝ≥0) : ℝ≥0∞) *
        (eLpNorm u q (torusMeasure d) + eLpNorm (periodicWeakGrad u) q (torusMeasure d)) <
          (∞ : ℝ≥0∞) :=
      ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.add_lt_top.mpr ⟨hu.memLp.eLpNorm_lt_top, hu.memLp_grad.eLpNorm_lt_top⟩)
    exact ⟨memLp_iff.mpr (heq.trans_lt hfin), heq⟩

/-- **Hilbert Sobolev embedding `W^{1,2}(𝕋^d) ↪ L^q(𝕋^d)`**.
For `d ≥ 3`, `q ≤ 2d / (d - 2)`; for `d ≤ 2`, any finite `q : ℝ≥0` satisfies `u ∈ L^q`. -/
theorem MemPeriodicW1p.memLp_of_W12 {d : ℕ} {u : Euc d → ℝ} (hu : MemPeriodicW1p 2 u)
    (q : ℝ≥0) (hq : d ≤ 2 ∨ (q : ℝ) ≤ (2 * d : ℝ) / (d - 2 : ℝ)) :
    MemLp u q (torusMeasure d) := by
  have hp2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  by_cases hd2 : d ≤ 2
  · exact hu.memLp_of_dim_le hp2 (by exact_mod_cast hd2) q
  · have hqd : (q : ℝ) ≤ (2 * d : ℝ) / (d - 2 : ℝ) := hq.resolve_left hd2
    have hd3 : 2 < d := by omega
    rcases le_or_gt q 2 with hq2 | h2q
    · exact hu.memLp.mono_exponent (by exact_mod_cast hq2)
    · have hgap : ((2 : ℝ≥0) : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ (d : ℝ)⁻¹ := by
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        have hdm2 : (0 : ℝ) < (d : ℝ) - 2 := by
          have : (2 : ℝ) < d := by exact_mod_cast hd3
          linarith
        have hq_pos : (0 : ℝ) < q :=
          lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast h2q.le)
        have hinv : ((2 * (d : ℝ)) / ((d : ℝ) - 2))⁻¹ ≤ (q : ℝ)⁻¹ :=
          inv_anti₀ hq_pos hqd
        rw [inv_div] at hinv
        have hcalc : ((2 : ℝ≥0) : ℝ)⁻¹ - ((d : ℝ) - 2) / (2 * d) = (d : ℝ)⁻¹ := by
          norm_num; field_simp; ring
        linarith
      exact (periodic_W1p_sobolev_le_of_inv_sub_inv_le (by omega) hp2 h2q.le hgap |>.choose_spec
        u hu).1

end PeriodicSobolevEmbeddings

end Papers.arxiv_2604_00681
