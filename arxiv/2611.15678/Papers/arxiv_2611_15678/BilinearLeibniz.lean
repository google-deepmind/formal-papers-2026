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

public import Papers.arxiv_2611_15678.SpatialHolder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Bilinear Leibniz Rule and Regularity Closure

This module establishes the multi-index Leibniz rule `partialDerivAlpha_bilinear` for continuous
bilinear maps `B : F₁ →L[ℝ] F₂ →L[ℝ] F₃` and proves that `HasBoundedSpatialDerivs` and
`HasFiniteSpatialHolder` are closed under bilinear combinations.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_15678

open Filter Finset MeasureTheory Metric Set
open scoped BigOperators ContDiff

section BilinearLeibniz

private lemma norm_bilinear_le {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (a : F₁) (b : F₂) :
    ‖B a b‖ ≤ ‖B‖ * ‖a‖ * ‖b‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm B a) (norm_nonneg b))

private lemma degree_mono_le {n : ℕ} {γ α : MultiIndex n} (h : γ ≤ α) :
    γ.degree ≤ α.degree :=
  Finset.sum_le_sum fun j _ ↦ h j

private lemma contDiff_partialDeriv_succ {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : Euc n → F}
    (hf : ContDiff ℝ ((k + 1 : ℕ)) f) {γ : MultiIndex n} (hγ : γ.degree ≤ k) :
    ContDiff ℝ (1 : ℕ) (γ.partialDerivAlpha f) := by
  have h1 : ContDiff ℝ ((1 + γ.degree : ℕ) : WithTop ℕ∞) f :=
    hf.of_le (by exact_mod_cast (by omega : 1 + γ.degree ≤ k + 1))
  have hk : (1 + γ.degree : WithTop ℕ∞) ≤ ((1 + γ.degree : ℕ) : WithTop ℕ∞) := by
    simp [Nat.cast_add]
  exact MultiIndex.ContDiff.partialDerivAlpha h1 γ hk

private lemma partialDeriv_bilinear {n : ℕ} {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : Euc n → F₁} {g : Euc n → F₂} {x : Euc n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ B (f y) (g y)) x =
      B (PaperLib.Analysis.PDE.partialDeriv i f x) (g x) +
        B (f x) (PaperLib.Analysis.PDE.partialDeriv i g x) := by
  have hfd := ContinuousLinearMap.hasFDerivAt_of_bilinear B hf.hasFDerivAt hg.hasFDerivAt
  rw [PaperLib.Analysis.PDE.partialDeriv_apply, hfd.fderiv]
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    PaperLib.Analysis.PDE.partialDeriv_apply]
  rw [add_comm]

private lemma partialDeriv_sum_comm {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι)
    (u : ι → Euc n → F) {x : Euc n} (hu : ∀ a ∈ s, DifferentiableAt ℝ (u a) x)
    (i : Fin n) :
    PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ ∑ a ∈ s, u a y) x =
      ∑ a ∈ s, PaperLib.Analysis.PDE.partialDeriv i (u a) x := by
  classical
  have hsum : (fun y ↦ ∑ a ∈ s, u a y) = ∑ a ∈ s, u a := by funext y; simp
  have hf : HasFDerivAt (fun y ↦ ∑ a ∈ s, u a y) (∑ a ∈ s, fderiv ℝ (u a) x) x := by
    rw [hsum]
    exact HasFDerivAt.sum fun a ha ↦ (hu a ha).hasFDerivAt
  rw [PaperLib.Analysis.PDE.partialDeriv_apply, hf.fderiv, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ ↦ (PaperLib.Analysis.PDE.partialDeriv_apply i (u a) x).symm

private lemma contDiff_bilinear {n : ℕ} {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {k : ℕ} {f : Euc n → F₁} {g : Euc n → F₂}
    (hf : ContDiff ℝ (k : ℕ) f) (hg : ContDiff ℝ (k : ℕ) g) :
    ContDiff ℝ (k : ℕ) (fun y ↦ B (f y) (g y)) :=
  (B.contDiff.comp hf).clm_apply hg

private lemma mem_iicFinset_of_add_single_le {n : ℕ} {β γ : MultiIndex n} {i : Fin n}
    (hγ : γ ∈ β.iicFinset) : γ + Pi.single i 1 ∈ (β + Pi.single i 1).iicFinset := by
  rw [MultiIndex.mem_iicFinset_iff] at hγ ⊢
  intro j
  by_cases hj : j = i
  · subst hj; simpa [Pi.add_apply] using Nat.add_le_add_right (hγ j) 1
  · simp [Pi.add_apply, hj, hγ j]

/-- Multi-index Leibniz rule for a continuous bilinear map `B : F₁ →L[ℝ] F₂ →L[ℝ] F₃`. -/
theorem partialDerivAlpha_bilinear {n : ℕ} {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (α : MultiIndex n)
    {f : Euc n → F₁} {g : Euc n → F₂}
    (hf : ContDiff ℝ (α.degree : ℕ) f) (hg : ContDiff ℝ (α.degree : ℕ) g) (x : Euc n) :
    α.partialDerivAlpha (fun y ↦ B (f y) (g y)) x =
      ∑ γ ∈ α.iicFinset,
        (α.choose γ : ℝ) • B (γ.partialDerivAlpha f x) ((α - γ).partialDerivAlpha g x) := by
  suffices h : ∀ k : ℕ, ∀ α : MultiIndex n, α.degree = k →
      ∀ f : Euc n → F₁, ∀ g : Euc n → F₂,
      ContDiff ℝ (k : ℕ) f → ContDiff ℝ (k : ℕ) g → ∀ x : Euc n,
      α.partialDerivAlpha (fun y ↦ B (f y) (g y)) x =
        ∑ γ ∈ α.iicFinset,
          (α.choose γ : ℝ) •
            B (γ.partialDerivAlpha f x) ((α - γ).partialDerivAlpha g x) from
    h α.degree α rfl f g hf hg x
  intro k
  induction k with
  | zero =>
    intro α hα f g _ _ x
    have hmem := MultiIndex.mem_degreeLeFinset_iff.mpr hα.le
    rw [degreeLeFinset_zero_eq, Finset.mem_singleton] at hmem
    subst hmem
    have hiic : (0 : MultiIndex n).iicFinset = {0} := by
      ext γ
      rw [MultiIndex.mem_iicFinset_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun j ↦ Nat.le_zero.mp (h j), fun h ↦ by subst h; exact le_rfl⟩
    rw [hiic, Finset.sum_singleton, MultiIndex.choose_zero_right]
    have h00 : (0 : MultiIndex n) - 0 = 0 := by ext j; simp
    rw [h00]
    simp [MultiIndex.partialDerivAlpha_zero]
  | succ k ih =>
    intro α hα f g hf hg x
    obtain ⟨i, hi_pos⟩ := le_of_exists_pos (by omega : 1 ≤ α.degree)
    have hi1 : 1 ≤ α i := hi_pos
    set β : MultiIndex n := α - Pi.single i 1
    have hβα : β + Pi.single i 1 = α := sub_single_add_single hi1
    have hβdeg : β.degree = k := by
      have hsub := degree_sub_of_le (α := α) (γ := Pi.single i 1) fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa using hi1
        · simp [hj]
      rw [MultiIndex.degree_single, hα] at hsub
      exact hsub.trans (Nat.add_sub_cancel k 1)
    have hcd_k_f : ContDiff ℝ (k : ℕ) f := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hcd_k_g : ContDiff ℝ (k : ℕ) g := hg.of_le (by exact_mod_cast Nat.le_succ k)
    have hβ_eq : β.partialDerivAlpha (fun z ↦ B (f z) (g z)) =
        fun y ↦ ∑ γ ∈ β.iicFinset, (β.choose γ : ℝ) •
          B (γ.partialDerivAlpha f y) ((β - γ).partialDerivAlpha g y) := by
      funext y; exact ih β hβdeg f g hcd_k_f hcd_k_g y
    have hfg_cd : ContDiff ℝ ((β.degree + 1 : ℕ)) (fun y ↦ B (f y) (g y)) := by
      rw [hβdeg]; exact contDiff_bilinear B hf hg
    rw [← hβα, MultiIndex.partialDerivAlpha_add_single β i hfg_cd.contDiffAt, hβ_eq]
    have hterm_diff : ∀ γ ∈ β.iicFinset, DifferentiableAt ℝ (fun y ↦
        (β.choose γ : ℝ) • B (γ.partialDerivAlpha f y) ((β - γ).partialDerivAlpha g y)) x := by
      intro γ hγ
      have hγ_le := MultiIndex.mem_iicFinset_iff.mp hγ
      have hfγ := contDiff_partialDeriv_succ hf
        (hβdeg ▸ degree_mono_le hγ_le)
      have hgβγ := contDiff_partialDeriv_succ hg
        (hβdeg ▸ (degree_sub_of_le hγ_le ▸ Nat.sub_le _ _))
      exact ((contDiff_bilinear B hfγ hgβγ).const_smul (β.choose γ : ℝ)).differentiable
        (by norm_num) x
    rw [partialDeriv_sum_comm β.iicFinset _ hterm_diff i]
    have hterm_eq : ∀ γ ∈ β.iicFinset,
        PaperLib.Analysis.PDE.partialDeriv i (fun y ↦
          (β.choose γ : ℝ) • B (γ.partialDerivAlpha f y) ((β - γ).partialDerivAlpha g y)) x =
        (β.choose γ : ℝ) •
          B ((γ + Pi.single i 1).partialDerivAlpha f x)
            ((α - (γ + Pi.single i 1)).partialDerivAlpha g x) +
        (β.choose γ : ℝ) •
          B (γ.partialDerivAlpha f x) ((α - γ).partialDerivAlpha g x) := by
      intro γ hγ
      have hγ_le := MultiIndex.mem_iicFinset_iff.mp hγ
      have hγ_deg : γ.degree ≤ k := hβdeg ▸ degree_mono_le hγ_le
      have hβγ_deg : (β - γ).degree ≤ k := hβdeg ▸ (degree_sub_of_le hγ_le ▸ Nat.sub_le _ _)
      have hfγ := contDiff_partialDeriv_succ hf hγ_deg
      have hgβγ := contDiff_partialDeriv_succ hg hβγ_deg
      have hsmul_d : PaperLib.Analysis.PDE.partialDeriv i (fun y ↦
          (β.choose γ : ℝ) • B (γ.partialDerivAlpha f y) ((β - γ).partialDerivAlpha g y)) x =
          (β.choose γ : ℝ) • PaperLib.Analysis.PDE.partialDeriv i
            (fun y ↦ B (γ.partialDerivAlpha f y) ((β - γ).partialDerivAlpha g y)) x := by
        have hfd : HasFDerivAt (fun y ↦ (β.choose γ : ℝ) •
            B (γ.partialDerivAlpha f y) ((β - γ).partialDerivAlpha g y))
            ((β.choose γ : ℝ) •
              fderiv ℝ (fun y ↦ B (γ.partialDerivAlpha f y) ((β - γ).partialDerivAlpha g y)) x) x :=
          ((contDiff_bilinear B hfγ hgβγ).differentiable
            (by norm_num) x).hasFDerivAt.const_smul (β.choose γ : ℝ)
        rw [PaperLib.Analysis.PDE.partialDeriv_apply, hfd.fderiv,
          smul_apply, PaperLib.Analysis.PDE.partialDeriv_apply]
      rw [hsmul_d, partialDeriv_bilinear B (hfγ.differentiable (by norm_num) x)
        (hgβγ.differentiable (by norm_num) x) i, smul_add]
      have hf1 : PaperLib.Analysis.PDE.partialDeriv i (γ.partialDerivAlpha f) x =
          (γ + Pi.single i 1).partialDerivAlpha f x :=
        (MultiIndex.partialDerivAlpha_add_single γ i
          ((hf.of_le (by exact_mod_cast (by omega : γ.degree + 1 ≤ k + 1))).contDiffAt)).symm
      have hg1 : PaperLib.Analysis.PDE.partialDeriv i ((β - γ).partialDerivAlpha g) x =
          (α - γ).partialDerivAlpha g x := by
        rw [← MultiIndex.partialDerivAlpha_add_single (β - γ) i
          ((hg.of_le (by exact_mod_cast (by omega : (β - γ).degree + 1 ≤ k + 1))).contDiffAt),
          ← sub_add_single_of_le i hγ_le, hβα]
      have hα_sub : β - γ = α - (γ + Pi.single i 1) := by
        rw [← hβα]
        funext j
        by_cases hj : j = i
        · subst hj; simp [Pi.add_apply, Pi.sub_apply]
        · simp [hj]
      rw [hf1, hg1, hα_sub]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
    have hS1_flt : ∑ γ ∈ β.iicFinset, (β.choose γ : ℝ) •
        B ((γ + Pi.single i 1).partialDerivAlpha f x)
          ((α - (γ + Pi.single i 1)).partialDerivAlpha g x) =
        ∑ δ ∈ α.iicFinset.filter (fun δ ↦ 1 ≤ δ i),
          (β.choose (δ - Pi.single i 1) : ℝ) •
            B (δ.partialDerivAlpha f x) ((α - δ).partialDerivAlpha g x) := by
      refine Finset.sum_nbij' (fun γ ↦ γ + Pi.single i 1) (fun δ ↦ δ - Pi.single i 1)
        ?_ ?_ ?_ ?_ ?_
      · intro γ hγ
        have hmem := mem_iicFinset_of_add_single_le (i := i) hγ
        rw [hβα] at hmem
        exact Finset.mem_filter.mpr ⟨hmem, by simp [Pi.add_apply]⟩
      · intro δ hδ
        obtain ⟨hδ_mem, _⟩ := Finset.mem_filter.mp hδ
        rw [MultiIndex.mem_iicFinset_iff] at hδ_mem ⊢
        intro j
        by_cases hj : j = i
        · subst hj
          have h1 : δ j ≤ α j := hδ_mem j
          have h2 : α j = β j + 1 := by rw [← hβα]; simp
          simp only [Pi.sub_apply, Pi.single_eq_same]; omega
        · have hle := hδ_mem j
          rw [← hβα, Pi.add_apply, Pi.single_eq_of_ne hj, add_zero] at hle
          rw [Pi.sub_apply, Pi.single_eq_of_ne hj, tsub_zero]
          exact hle
      · intro γ _; ext j; by_cases hj : j = i <;> simp [hj]
      · intro δ hδ; exact sub_single_add_single (Finset.mem_filter.mp hδ).2
      · intro γ _
        have hsub_eq : γ + Pi.single i 1 - Pi.single i 1 = γ := by
          ext j; by_cases hj : j = i <;> simp [hj]
        rw [hsub_eq]
    have hS1 : ∑ δ ∈ α.iicFinset.filter (fun δ ↦ 1 ≤ δ i),
        (β.choose (δ - Pi.single i 1) : ℝ) •
          B (δ.partialDerivAlpha f x) ((α - δ).partialDerivAlpha g x) =
        ∑ δ ∈ α.iicFinset,
          (if 1 ≤ δ i then (β.choose (δ - Pi.single i 1) : ℝ) else 0) •
            B (δ.partialDerivAlpha f x) ((α - δ).partialDerivAlpha g x) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      split_ifs <;> simp
    have hS2 : ∑ γ ∈ β.iicFinset, (β.choose γ : ℝ) •
        B (γ.partialDerivAlpha f x) ((α - γ).partialDerivAlpha g x) =
        ∑ δ ∈ α.iicFinset, (β.choose δ : ℝ) •
          B (δ.partialDerivAlpha f x) ((α - δ).partialDerivAlpha g x) := by
      refine Finset.sum_subset (fun γ hγ ↦ ?_) (fun δ _ hδβ ↦ ?_)
      · rw [MultiIndex.mem_iicFinset_iff] at hγ ⊢
        rw [← hβα]; exact le_trans hγ (fun j ↦ Nat.le_add_right _ _)
      · rw [MultiIndex.mem_iicFinset_iff] at hδβ
        rw [MultiIndex.choose_eq_zero_of_not_le hδβ]; simp
    rw [hS1_flt, hS1, hS2, ← Finset.sum_add_distrib, ← hβα]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [← add_smul, add_comm (if 1 ≤ δ i then (β.choose (δ - Pi.single i 1) : ℝ) else 0),
      ← choose_add_single_eq β δ i]

/-- Spatial-slice multi-index Leibniz rule for `spatialPartial`. -/
theorem spatialPartial_bilinear {n : ℕ} {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (α : MultiIndex n) {u : Euc n → ℝ → F₁} {v : Euc n → ℝ → F₂}
    {t : ℝ} (hu : ContDiff ℝ (α.degree : ℕ) (fun y ↦ u y t))
    (hv : ContDiff ℝ (α.degree : ℕ) (fun y ↦ v y t)) (x : Euc n) :
    spatialPartial α (fun y τ ↦ B (u y τ) (v y τ)) x t =
      ∑ γ ∈ α.iicFinset,
        (α.choose γ : ℝ) • B (spatialPartial γ u x t) (spatialPartial (α - γ) v x t) := by
  simp only [spatialPartial_def]
  exact partialDerivAlpha_bilinear B α hu hv x

theorem HasBoundedSpatialDerivs.bilinear {n : ℕ} {T : ℝ} {s : ℕ} {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {u : Euc n → ℝ → F₁} {v : Euc n → ℝ → F₂}
    (hu : HasBoundedSpatialDerivs n T s u) (hv : HasBoundedSpatialDerivs n T s v) :
    HasBoundedSpatialDerivs n T s (fun x t ↦ B (u x t) (v x t)) := by
  have ⟨hu_cd, M₁, hM₁⟩ := (hasBoundedSpatialDerivs_iff u).mp hu
  have ⟨hv_cd, M₂, hM₂⟩ := (hasBoundedSpatialDerivs_iff v).mp hv
  refine (hasBoundedSpatialDerivs_iff _).mpr
    ⟨fun t ht ↦ contDiff_bilinear B (hu_cd t ht) (hv_cd t ht),
      (2 : ℝ) ^ s * ‖B‖ * max M₁ 0 * max M₂ 0, fun α hα x t ht ↦ ?_⟩
  have hαdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
  rw [spatialPartial_bilinear B α ((hu_cd t ht).of_le (by exact_mod_cast hαdeg))
    ((hv_cd t ht).of_le (by exact_mod_cast hαdeg)) x]
  calc ‖∑ γ ∈ α.iicFinset,
        (α.choose γ : ℝ) • B (spatialPartial γ u x t) (spatialPartial (α - γ) v x t)‖
      ≤ ∑ γ ∈ α.iicFinset, ‖(α.choose γ : ℝ) •
          B (spatialPartial γ u x t) (spatialPartial (α - γ) v x t)‖ := norm_sum_le _ _
    _ ≤ ∑ γ ∈ α.iicFinset, (α.choose γ : ℝ) * (‖B‖ * max M₁ 0 * max M₂ 0) := by
        refine Finset.sum_le_sum fun γ hγ ↦ ?_
        have hγ_le := MultiIndex.mem_iicFinset_iff.mp hγ
        have hγ_deg : γ.degree ≤ s := (degree_mono_le hγ_le).trans hαdeg
        have hαγ_deg : (α - γ).degree ≤ s := (degree_sub_of_le hγ_le ▸ Nat.sub_le _ _).trans hαdeg
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have huγ := (hM₁ γ (MultiIndex.mem_degreeLeFinset_iff.mpr hγ_deg) x t ht).trans
          (le_max_left _ 0)
        have hvαγ := (hM₂ (α - γ) (MultiIndex.mem_degreeLeFinset_iff.mpr hαγ_deg) x t ht).trans
          (le_max_left _ 0)
        exact (norm_bilinear_le B _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left huγ (norm_nonneg _)) hvαγ
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (le_max_right _ 0)))
    _ = (∑ γ ∈ α.iicFinset, (α.choose γ : ℝ)) * (‖B‖ * max M₁ 0 * max M₂ 0) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (2 : ℝ) ^ s * (‖B‖ * max M₁ 0 * max M₂ 0) := by
        have hsum : (∑ γ ∈ α.iicFinset, (α.choose γ : ℝ)) = (2 : ℝ) ^ α.degree := by
          exact_mod_cast MultiIndex.sum_iicFinset_choose α
        rw [hsum]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hαdeg) ?_
        exact mul_nonneg (mul_nonneg (norm_nonneg _) (le_max_right _ 0)) (le_max_right _ 0)
    _ = (2 : ℝ) ^ s * ‖B‖ * max M₁ 0 * max M₂ 0 := by ring

theorem HasFiniteSpatialHolder.bilinear {n : ℕ} {T σ : ℝ} {s : ℕ} {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {u : Euc n → ℝ → F₁} {v : Euc n → ℝ → F₂}
    (hu : HasFiniteSpatialHolder n T s σ u) (hv : HasFiniteSpatialHolder n T s σ v) :
    HasFiniteSpatialHolder n T s σ (fun x t ↦ B (u x t) (v x t)) := by
  have ⟨hub, huH⟩ := (hasFiniteSpatialHolder_iff u).mp hu
  have ⟨hvb, hvH⟩ := (hasFiniteSpatialHolder_iff v).mp hv
  have ⟨hu_cd, M₁, hM₁⟩ := (hasBoundedSpatialDerivs_iff u).mp hub
  have ⟨hv_cd, M₂, hM₂⟩ := (hasBoundedSpatialDerivs_iff v).mp hvb
  refine (hasFiniteSpatialHolder_iff _).mpr ⟨hub.bilinear B hvb, fun hσ ↦ ?_⟩
  rcases huH hσ with ⟨H₁, hH₁⟩
  rcases hvH hσ with ⟨H₂, hH₂⟩
  refine ⟨(2 : ℝ) ^ s * ‖B‖ * (max H₁ 0 * max M₂ 0 + max M₁ 0 * max H₂ 0), ?_⟩
  intro α hα x y t ht hxy hle
  have hαdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
  rw [spatialPartial_bilinear B α ((hu_cd t ht).of_le (by exact_mod_cast hαdeg))
    ((hv_cd t ht).of_le (by exact_mod_cast hαdeg)) x,
    spatialPartial_bilinear B α ((hu_cd t ht).of_le (by exact_mod_cast hαdeg))
    ((hv_cd t ht).of_le (by exact_mod_cast hαdeg)) y,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ γ ∈ α.iicFinset,
      ‖(α.choose γ : ℝ) • B (spatialPartial γ u x t) (spatialPartial (α - γ) v x t) -
        (α.choose γ : ℝ) • B (spatialPartial γ u y t) (spatialPartial (α - γ) v y t)‖ ≤
      (α.choose γ : ℝ) * (‖B‖ * (max H₁ 0 * max M₂ 0 + max M₁ 0 * max H₂ 0)) * ‖x - y‖ ^ σ := by
    intro γ hγ
    have hγ_le := MultiIndex.mem_iicFinset_iff.mp hγ
    have hγ_deg : γ.degree ≤ s := (degree_mono_le hγ_le).trans hαdeg
    have hαγ_deg : (α - γ).degree ≤ s := (degree_sub_of_le hγ_le ▸ Nat.sub_le _ _).trans hαdeg
    have hγ_mem := MultiIndex.mem_degreeLeFinset_iff.mpr hγ_deg
    have hαγ_mem := MultiIndex.mem_degreeLeFinset_iff.mpr hαγ_deg
    have hdiff : B (spatialPartial γ u x t) (spatialPartial (α - γ) v x t) -
        B (spatialPartial γ u y t) (spatialPartial (α - γ) v y t) =
        B (spatialPartial γ u x t - spatialPartial γ u y t) (spatialPartial (α - γ) v x t) +
        B (spatialPartial γ u y t)
          (spatialPartial (α - γ) v x t - spatialPartial (α - γ) v y t) := by
      simp only [map_sub, sub_apply]; abel
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), hdiff]
    have hdu := (hH₁ γ hγ_mem x y t ht hxy hle).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ 0) (Real.rpow_nonneg (norm_nonneg _) _))
    have hdv := (hH₂ (α - γ) hαγ_mem x y t ht hxy hle).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ 0) (Real.rpow_nonneg (norm_nonneg _) _))
    have hvx := (hM₂ (α - γ) hαγ_mem x t ht).trans (le_max_left _ 0)
    have huy := (hM₁ γ hγ_mem y t ht).trans (le_max_left _ 0)
    have h1 : ‖B (spatialPartial γ u x t - spatialPartial γ u y t)
        (spatialPartial (α - γ) v x t)‖ ≤ ‖B‖ * (max H₁ 0 * max M₂ 0) * ‖x - y‖ ^ σ :=
      ((norm_bilinear_le B _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hdu (norm_nonneg _))
        hvx (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (le_max_right _ 0)
          (Real.rpow_nonneg (norm_nonneg _) _))))).trans_eq (by ring)
    have h2 : ‖B (spatialPartial γ u y t)
        (spatialPartial (α - γ) v x t - spatialPartial (α - γ) v y t)‖ ≤
        ‖B‖ * (max M₁ 0 * max H₂ 0) * ‖x - y‖ ^ σ :=
      ((norm_bilinear_le B _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left huy (norm_nonneg _))
        hdv (norm_nonneg _) (mul_nonneg (norm_nonneg _) (le_max_right _ 0)))).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2))
      (Nat.cast_nonneg _)).trans_eq (by ring)
  calc ‖∑ γ ∈ α.iicFinset,
        ((α.choose γ : ℝ) • B (spatialPartial γ u x t) (spatialPartial (α - γ) v x t) -
          (α.choose γ : ℝ) • B (spatialPartial γ u y t) (spatialPartial (α - γ) v y t))‖
      ≤ ∑ γ ∈ α.iicFinset,
          ‖(α.choose γ : ℝ) • B (spatialPartial γ u x t) (spatialPartial (α - γ) v x t) -
            (α.choose γ : ℝ) • B (spatialPartial γ u y t) (spatialPartial (α - γ) v y t)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ γ ∈ α.iicFinset, (α.choose γ : ℝ) *
          (‖B‖ * (max H₁ 0 * max M₂ 0 + max M₁ 0 * max H₂ 0)) * ‖x - y‖ ^ σ :=
        Finset.sum_le_sum fun γ hγ ↦ hterm γ hγ
    _ = (∑ γ ∈ α.iicFinset, (α.choose γ : ℝ)) *
          (‖B‖ * (max H₁ 0 * max M₂ 0 + max M₁ 0 * max H₂ 0)) * ‖x - y‖ ^ σ := by
        simp only [← Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ s * ‖B‖ * (max H₁ 0 * max M₂ 0 + max M₁ 0 * max H₂ 0) * ‖x - y‖ ^ σ := by
        have hsum : (∑ γ ∈ α.iicFinset, (α.choose γ : ℝ)) = (2 : ℝ) ^ α.degree := by
          exact_mod_cast MultiIndex.sum_iicFinset_choose α
        rw [hsum]
        calc (2 : ℝ) ^ α.degree * (‖B‖ * (max H₁ 0 * max M₂ 0 + max M₁ 0 * max H₂ 0)) *
              ‖x - y‖ ^ σ
            ≤ (2 : ℝ) ^ s * (‖B‖ * (max H₁ 0 * max M₂ 0 + max M₁ 0 * max H₂ 0)) *
                ‖x - y‖ ^ σ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hαdeg) (by positivity))
                (Real.rpow_nonneg (norm_nonneg _) _)
          _ = (2 : ℝ) ^ s * ‖B‖ * (max H₁ 0 * max M₂ 0 + max M₁ 0 * max H₂ 0) *
                ‖x - y‖ ^ σ := by ring

end BilinearLeibniz

end Papers.arxiv_2611_15678
