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

public import Papers.arxiv_2611_15678.SmallViscosityLinear

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Product Bounds and Parametric Spatial Integral Estimates (`Section 6`)

This module supplies supporting nonlinear estimates for `NashMoserStep`:
- Sharp `|·|_0`-endpoint tame Hölder product bounds (`spatialHolderNorm_bilinear_zero_le`,
  `spatialHolderNorm_mul_zero_le`, `spatialHolderNorm_inner_zero_le`),
  `spatialHolderNorm_spatialGradVec_le`, and `spatialHolderNorm_le_spatialNorm_succ`;
- Parametric interval-integral `C^s` and `C^{s, σ}` regularity and tame norms
  (`spatialNorm_param_integral_le`, `spatialHolderNorm_param_integral_le`);
- Generic algebraic, continuity, and finset-sum spatial regularity helpers.
-/

namespace Papers.arxiv_2611_15678

open Filter Finset InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Topology

public section

noncomputable section

/-- Extract spatial `ContDiff` from `HasBoundedSpatialDerivs`. -/
theorem bd_contDiff_ns {n : ℕ} {T : ℝ} {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasBoundedSpatialDerivs n T k w) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ContDiff ℝ (k : ℕ) (fun y ↦ w y t) :=
  ((hasBoundedSpatialDerivs_iff _).mp hw).1 t ht

theorem HasFiniteSpatialHolder.bounded {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasFiniteSpatialHolder n T s σ w) : HasBoundedSpatialDerivs n T s w :=
  ((hasFiniteSpatialHolder_iff _).mp hw).1

private lemma opNorm_innerSL_le_one (n : ℕ) :
    ‖(innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ ?_).trans_eq
    (one_mul _).symm
  rw [innerSL_apply_apply]
  exact abs_real_inner_le_norm x y

theorem intervalIntegral_sum' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ r in a..b, ∑ i ∈ s, f i r) = ∑ i ∈ s, ∫ r in a..b, f i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hadd := intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_apply] at hadd
    simp_rw [Finset.sum_insert hi]
    rw [hadd, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-! ### Sharp `|·|_0` Tame Hölder Product Estimates -/

private lemma degree_mono_le' {n : ℕ} {γ α : MultiIndex n} (h : γ ≤ α) :
    γ.degree ≤ α.degree :=
  Finset.sum_le_sum fun j _ ↦ h j

section BilinearZero

universe u₁ u₂ u₃

private lemma interp_cross_pair_le (n k s : ℕ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (_hs : 1 ≤ s) (hk : k ≤ s) :
    ∃ C > 0, ∀ (T : ℝ) {E₁ : Type u₁} {E₂ : Type u₂}
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
      {u₁ : Euc n → ℝ → E₁} {u₂ : Euc n → ℝ → E₂},
      HasFiniteSpatialHolder n T s σ u₁ →
      HasFiniteSpatialHolder n T s σ u₂ →
      spatialHolderNorm n T k σ u₁ * spatialNorm n T (s - k) u₂ ≤
        C * (spatialNorm n T 0 u₁ * spatialHolderNorm n T s σ u₂ +
          spatialHolderNorm n T s σ u₁ * spatialNorm n T 0 u₂) := by
  have hr12 : ((0 : ℕ) : ℝ) + 0 ≤ (k : ℝ) + σ := by
    simpa only [Nat.cast_zero, zero_add] using add_nonneg (Nat.cast_nonneg k) hσ0
  have hr23 : (k : ℝ) + σ ≤ (s : ℝ) + σ := add_le_add (Nat.cast_le.mpr hk) le_rfl
  have hr13 : ((0 : ℕ) : ℝ) + 0 < (s : ℝ) + σ := by
    rw [Nat.cast_zero, zero_add]
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr _hs
    linarith
  obtain ⟨C₁, hC₁, hi₁⟩ := spatialHolderNorm_interp n 0 k s le_rfl zero_lt_one hσ0 hσ1 hσ0 hσ1
    hr12 hr23 hr13
  have hr12' : ((0 : ℕ) : ℝ) + 0 ≤ ((s - k : ℕ) : ℝ) + 0 := by
    simpa only [Nat.cast_zero, add_zero] using (Nat.cast_nonneg (α := ℝ) (s - k))
  have hr23' : ((s - k : ℕ) : ℝ) + 0 ≤ (s : ℝ) + σ :=
    add_le_add (Nat.cast_le.mpr (Nat.sub_le s k)) hσ0
  obtain ⟨C₂, hC₂, hi₂⟩ := spatialHolderNorm_interp n 0 (s - k) s le_rfl zero_lt_one
    le_rfl zero_lt_one hσ0 hσ1 hr12' hr23' hr13
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun T {E₁ E₂} _ _ _ _ {u₁ u₂} hu₁ hu₂ ↦ ?_⟩
  let θ₁ : ℝ := (((k : ℝ) + σ) - (0 + 0)) / (((s : ℝ) + σ) - (0 + 0))
  let θ₂ : ℝ := ((((s - k : ℕ) : ℝ) + 0) - (0 + 0)) / (((s : ℝ) + σ) - (0 + 0))
  have hθ₁_eq : θ₁ = ((k : ℝ) + σ) / ((s : ℝ) + σ) := by dsimp only [θ₁]; ring
  have hpos : (s : ℝ) + σ ≠ 0 := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr _hs
    linarith
  have hθ₂_eq : θ₂ = 1 - θ₁ := by
    have hsub : ((s - k : ℕ) : ℝ) = (s : ℝ) - (k : ℝ) := Nat.cast_sub hk
    dsimp only [θ₂]
    rw [hθ₁_eq, hsub]
    simp only [add_zero, sub_zero]
    field_simp [hpos]
    ring
  have hθ₁0 : 0 ≤ θ₁ := by rw [hθ₁_eq]; positivity
  have hθ₁1 : θ₁ ≤ 1 := by
    rw [hθ₁_eq, div_le_one (by positivity)]
    linarith [show (k : ℝ) ≤ s from Nat.cast_le.mpr hk]
  have hb₁ := hi₁ T u₁ hu₁
  have hb₂ := hi₂ T u₂ hu₂
  simp only [spatialHolderNorm_zero_exp, Nat.cast_zero, sub_zero, add_zero] at hb₁ hb₂
  have hb₁' : spatialHolderNorm n T k σ u₁ ≤
      C₁ * (spatialNorm n T 0 u₁) ^ (1 - θ₁) * (spatialHolderNorm n T s σ u₁) ^ θ₁ := by
    simpa only [hθ₁_eq] using hb₁
  have hb₂' : spatialNorm n T (s - k) u₂ ≤
      C₂ * (spatialNorm n T 0 u₂) ^ (1 - θ₂) * (spatialHolderNorm n T s σ u₂) ^ θ₂ := by
    simpa only [θ₂, sub_zero, add_zero] using hb₂
  have hprod := mul_le_mul hb₁' hb₂' (spatialNorm_nonneg _ _ _ _)
    (mul_nonneg (mul_nonneg hC₁.le (Real.rpow_nonneg (spatialNorm_nonneg _ _ _ _) _))
      (Real.rpow_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) _))
  have hθ₂_rw : (spatialNorm n T 0 u₂) ^ (1 - θ₂) * (spatialHolderNorm n T s σ u₂) ^ θ₂ =
      (spatialNorm n T 0 u₂) ^ θ₁ * (spatialHolderNorm n T s σ u₂) ^ (1 - θ₁) := by
    rw [hθ₂_eq, sub_sub_cancel]
  have hpow := rpow_mul_rpow_le_add (spatialNorm_nonneg n T 0 u₁)
    (spatialHolderNorm_nonneg n T s σ u₁) (spatialNorm_nonneg n T 0 u₂)
    (spatialHolderNorm_nonneg n T s σ u₂) hθ₁0 hθ₁1
  calc spatialHolderNorm n T k σ u₁ * spatialNorm n T (s - k) u₂
      ≤ C₁ * ((spatialNorm n T 0 u₁) ^ (1 - θ₁) * (spatialHolderNorm n T s σ u₁) ^ θ₁) *
          (C₂ * ((spatialNorm n T 0 u₂) ^ (1 - θ₂) * (spatialHolderNorm n T s σ u₂) ^ θ₂)) := by
          simpa only [mul_assoc] using hprod
    _ = (C₁ * C₂) *
          ((spatialNorm n T 0 u₁) ^ (1 - θ₁) * (spatialHolderNorm n T s σ u₁) ^ θ₁ *
            ((spatialNorm n T 0 u₂) ^ θ₁ * (spatialHolderNorm n T s σ u₂) ^ (1 - θ₁))) := by
          rw [hθ₂_rw]; ring
    _ ≤ (C₁ * C₂) *
          (spatialNorm n T 0 u₁ * spatialHolderNorm n T s σ u₂ +
            spatialHolderNorm n T s σ u₁ * spatialNorm n T 0 u₂) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hC₁.le hC₂.le)

private lemma sup_cross_pair_le (n k s : ℕ) {σ : ℝ} (hs : 1 ≤ s) (hk : k ≤ s) :
    ∃ C > 0, ∀ (T : ℝ) {E₁ : Type u₁} {E₂ : Type u₂}
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
      {u₁ : Euc n → ℝ → E₁} {u₂ : Euc n → ℝ → E₂},
      HasFiniteSpatialHolder n T s σ u₁ →
      HasFiniteSpatialHolder n T s σ u₂ →
      spatialNorm n T k u₁ * spatialNorm n T (s - k) u₂ ≤
        C * (spatialNorm n T 0 u₁ * spatialHolderNorm n T s σ u₂ +
          spatialHolderNorm n T s σ u₁ * spatialNorm n T 0 u₂) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  obtain ⟨C₁, hC₁, hi₁⟩ := spatialNorm_interp n 0 k s (Nat.zero_le k) hk hs
  obtain ⟨C₂, hC₂, hi₂⟩ := spatialNorm_interp n 0 (s - k) s (Nat.zero_le _) (Nat.sub_le s k) hs
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun T {E₁ E₂} _ _ _ _ {u₁ u₂} hu₁ hu₂ ↦ ?_⟩
  let θ : ℝ := ((k : ℝ) - 0) / ((s : ℝ) - 0)
  have hθ0 : 0 ≤ θ := by
    dsimp only [θ]; rw [sub_zero, sub_zero]; exact div_nonneg (Nat.cast_nonneg k) hs_pos.le
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]; rw [sub_zero, sub_zero, div_le_one hs_pos]
    exact Nat.cast_le.mpr hk
  have hθ' : (((s - k : ℕ) : ℝ) - 0) / ((s : ℝ) - 0) = 1 - θ := by
    rw [Nat.cast_sub hk]; dsimp only [θ]
    have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
    simp only [sub_zero]; field_simp [hs_ne]
  have hb₁ := hi₁ T u₁ hu₁.bounded
  have hb₂ := hi₂ T u₂ hu₂.bounded
  simp only [Nat.cast_zero, sub_zero] at hb₁ hb₂
  have hb₁' : spatialNorm n T k u₁ ≤
      C₁ * ((spatialNorm n T 0 u₁) ^ (1 - θ) * (spatialNorm n T s u₁) ^ θ) := by
    simpa only [θ, sub_zero, mul_assoc] using hb₁
  have hb₂' : spatialNorm n T (s - k) u₂ ≤
      C₂ * ((spatialNorm n T 0 u₂) ^ (1 - (1 - θ)) * (spatialNorm n T s u₂) ^ (1 - θ)) := by
    have h2 : spatialNorm n T (s - k) u₂ ≤
        C₂ * spatialNorm n T 0 u₂ ^ (1 - (↑(s - k) : ℝ) / (↑s : ℝ)) *
          spatialNorm n T s u₂ ^ ((↑(s - k) : ℝ) / (↑s : ℝ)) := hb₂
    have hθ'' : (↑(s - k) : ℝ) / (↑s : ℝ) = 1 - θ := by simpa only [sub_zero] using hθ'
    rw [hθ''] at h2
    simpa only [mul_assoc] using h2
  have hpow := rpow_mul_rpow_le_add (spatialNorm_nonneg n T 0 u₁)
    (spatialNorm_nonneg n T s u₁) (spatialNorm_nonneg n T 0 u₂)
    (spatialNorm_nonneg n T s u₂) hθ0 hθ1
  have hle_sh : spatialNorm n T 0 u₁ * spatialNorm n T s u₂ +
      spatialNorm n T s u₁ * spatialNorm n T 0 u₂ ≤
      spatialNorm n T 0 u₁ * spatialHolderNorm n T s σ u₂ +
        spatialHolderNorm n T s σ u₁ * spatialNorm n T 0 u₂ :=
    add_le_add
      (mul_le_mul_of_nonneg_left (spatialNorm_le_spatialHolderNorm _ _ _ _ _)
        (spatialNorm_nonneg _ _ _ _))
      (mul_le_mul_of_nonneg_right (spatialNorm_le_spatialHolderNorm _ _ _ _ _)
        (spatialNorm_nonneg _ _ _ _))
  calc spatialNorm n T k u₁ * spatialNorm n T (s - k) u₂
      ≤ (C₁ * ((spatialNorm n T 0 u₁) ^ (1 - θ) * (spatialNorm n T s u₁) ^ θ)) *
          (C₂ * ((spatialNorm n T 0 u₂) ^ (1 - (1 - θ)) *
            (spatialNorm n T s u₂) ^ (1 - θ))) :=
          mul_le_mul hb₁' hb₂' (spatialNorm_nonneg _ _ _ _)
            (mul_nonneg hC₁.le (mul_nonneg (Real.rpow_nonneg (spatialNorm_nonneg _ _ _ _) _)
              (Real.rpow_nonneg (spatialNorm_nonneg _ _ _ _) _)))
    _ = (C₁ * C₂) * ((spatialNorm n T 0 u₁) ^ (1 - θ) * (spatialNorm n T s u₁) ^ θ *
          ((spatialNorm n T 0 u₂) ^ θ * (spatialNorm n T s u₂) ^ (1 - θ))) := by
          rw [sub_sub_cancel]; ring
    _ ≤ (C₁ * C₂) * (spatialNorm n T 0 u₁ * spatialNorm n T s u₂ +
          spatialNorm n T s u₁ * spatialNorm n T 0 u₂) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hC₁.le hC₂.le)
    _ ≤ (C₁ * C₂) * _ := mul_le_mul_of_nonneg_left hle_sh (mul_nonneg hC₁.le hC₂.le)

theorem spatialHolderNorm_bilinear_zero_le (n s : ℕ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ (T : ℝ) {E₁ : Type u₁} {E₂ : Type u₂} {E₃ : Type u₃}
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
      [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
      (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {u₁ : Euc n → ℝ → E₁} {u₂ : Euc n → ℝ → E₂},
      HasFiniteSpatialHolder n T s σ u₁ →
      HasFiniteSpatialHolder n T s σ u₂ →
      HasFiniteSpatialHolder n T s σ (fun x t ↦ B (u₁ x t) (u₂ x t)) ∧
        spatialHolderNorm n T s σ (fun x t ↦ B (u₁ x t) (u₂ x t)) ≤
          C * ‖B‖ * (spatialNorm n T 0 u₁ * spatialHolderNorm n T s σ u₂ +
            spatialHolderNorm n T s σ u₁ * spatialNorm n T 0 u₂) := by
  cases s with
  | zero =>
    refine ⟨2, by norm_num, fun T {E₁ E₂ E₃} _ _ _ _ _ _ B {u₁ u₂} hu₁ hu₂ ↦ ?_⟩
    have hbd_bi : HasBoundedSpatialDerivs n T 0 (fun x t ↦ B (u₁ x t) (u₂ x t)) :=
      hu₁.bounded.bilinear B hu₂.bounded
    let P₀ : ℝ := spatialNorm n T 0 u₁ * spatialHolderNorm n T 0 σ u₂ +
      spatialHolderNorm n T 0 σ u₁ * spatialNorm n T 0 u₂
    have hP₀_nn : 0 ≤ P₀ :=
      add_nonneg (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialHolderNorm_nonneg _ _ _ _ _))
        (mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) (spatialNorm_nonneg _ _ _ _))
    have hS : spatialNorm n T 0 (fun x t ↦ B (u₁ x t) (u₂ x t)) ≤ ‖B‖ * P₀ := by
      refine spatialNorm_le (mul_nonneg (norm_nonneg B) hP₀_nn) fun α hα x t ht ↦ ?_
      have hα0 := multiIndex_eq_zero_of_degree_eq_zero
        (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hα))
      subst hα0; rw [spatialPartial_zero]
      calc ‖B (u₁ x t) (u₂ x t)‖ ≤ ‖B‖ * ‖u₁ x t‖ * ‖u₂ x t‖ := B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * (spatialNorm n T 0 u₁ * spatialHolderNorm n T 0 σ u₂) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (norm_le_spatialNorm hu₁.bounded x ht)
                ((norm_le_spatialNorm hu₂.bounded x ht).trans
                  (spatialNorm_le_spatialHolderNorm _ _ _ _ _))
                (norm_nonneg _) (spatialNorm_nonneg _ _ _ _))
              (norm_nonneg B)
        _ ≤ ‖B‖ * P₀ := mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right
              (mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) (spatialNorm_nonneg _ _ _ _)))
            (norm_nonneg B)
    have hH : σ ≠ 0 → ∀ α ∈ MultiIndex.degreeLeFinset n 0, ∀ x y : Euc n, ∀ t ∈ Set.Icc 0 T,
        x ≠ y → ‖x - y‖ ≤ 1 →
          ‖spatialPartial α (fun x' t' ↦ B (u₁ x' t') (u₂ x' t')) x t -
            spatialPartial α (fun x' t' ↦ B (u₁ x' t') (u₂ x' t')) y t‖ ≤
              (‖B‖ * P₀) * ‖x - y‖ ^ σ := by
      intro hσ α hα x y t ht _ hle
      have hα0 := multiIndex_eq_zero_of_degree_eq_zero
        (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hα))
      subst hα0; rw [spatialPartial_zero, spatialPartial_zero]
      have hd₁ := norm_spatialPartial_diff_le_spatialHolderNorm hu₁ hσ
        (MultiIndex.zero_mem_degreeLeFinset n 0) x y ht hle
      have hd₂ := norm_spatialPartial_diff_le_spatialHolderNorm hu₂ hσ
        (MultiIndex.zero_mem_degreeLeFinset n 0) x y ht hle
      rw [spatialPartial_zero, spatialPartial_zero] at hd₁ hd₂
      have h1_sub : ‖u₁ x t - u₁ y t‖ ≤ spatialHolderNorm n T 0 σ u₁ * ‖x - y‖ ^ σ :=
        hd₁.trans (mul_le_mul_of_nonneg_right
          (sub_le_self _ (spatialNorm_nonneg _ _ _ _)) (Real.rpow_nonneg (norm_nonneg _) σ))
      have h2_sub : ‖u₂ x t - u₂ y t‖ ≤ spatialHolderNorm n T 0 σ u₂ * ‖x - y‖ ^ σ :=
        hd₂.trans (mul_le_mul_of_nonneg_right
          (sub_le_self _ (spatialNorm_nonneg _ _ _ _)) (Real.rpow_nonneg (norm_nonneg _) σ))
      have hsplit : B (u₁ x t) (u₂ x t) - B (u₁ y t) (u₂ y t) =
          B (u₁ x t) (u₂ x t - u₂ y t) + B (u₁ x t - u₁ y t) (u₂ y t) := by
        rw [map_sub (B (u₁ x t)), map_sub B, sub_apply]; abel
      rw [hsplit]
      calc ‖B (u₁ x t) (u₂ x t - u₂ y t) + B (u₁ x t - u₁ y t) (u₂ y t)‖
          ≤ ‖B (u₁ x t) (u₂ x t - u₂ y t)‖ + ‖B (u₁ x t - u₁ y t) (u₂ y t)‖ := norm_add_le _ _
        _ ≤ ‖B‖ * ‖u₁ x t‖ * ‖u₂ x t - u₂ y t‖ + ‖B‖ * ‖u₁ x t - u₁ y t‖ * ‖u₂ y t‖ :=
            add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
        _ ≤ ‖B‖ * spatialNorm n T 0 u₁ * (spatialHolderNorm n T 0 σ u₂ * ‖x - y‖ ^ σ) +
              ‖B‖ * (spatialHolderNorm n T 0 σ u₁ * ‖x - y‖ ^ σ) * spatialNorm n T 0 u₂ :=
            add_le_add
              (mul_le_mul
                (mul_le_mul_of_nonneg_left (norm_le_spatialNorm hu₁.bounded x ht) (norm_nonneg B))
                h2_sub (norm_nonneg _) (mul_nonneg (norm_nonneg B) (spatialNorm_nonneg _ _ _ _)))
              (mul_le_mul (mul_le_mul_of_nonneg_left h1_sub (norm_nonneg B))
                (norm_le_spatialNorm hu₂.bounded y ht) (norm_nonneg _)
                (mul_nonneg (norm_nonneg B)
                  (mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _)
                    (Real.rpow_nonneg (norm_nonneg _) σ))))
        _ = (‖B‖ * P₀) * ‖x - y‖ ^ σ := by dsimp only [P₀]; ring
    have hfin := spatialHolderNorm_le_of_bounds (mul_nonneg (norm_nonneg B) hP₀_nn)
      (mul_nonneg (norm_nonneg B) hP₀_nn) hbd_bi hS hH
    exact ⟨hfin.1, hfin.2.trans_eq (by ring)⟩
  | succ r =>
    set s : ℕ := r + 1
    have hs : 1 ≤ s := Nat.le_add_left 1 r
    let C_ch : ℝ := ∑ α ∈ MultiIndex.degreeLeFinset n s, ∑ γ ∈ α.iicFinset, (α.choose γ : ℝ)
    let K_sup : ℝ := ∑ k ∈ Finset.range (s + 1),
      if hk : k ≤ s then (sup_cross_pair_le.{u₁, u₂} n k s (σ := σ) hs hk).choose else 0
    let K_cr₁ : ℝ := ∑ k ∈ Finset.range (s + 1),
      if hk : k ≤ s then (interp_cross_pair_le.{u₁, u₂} n k s hσ0 hσ1 hs hk).choose else 0
    let K_cr₂ : ℝ := ∑ k ∈ Finset.range (s + 1),
      if hk : k ≤ s then (interp_cross_pair_le.{u₂, u₁} n k s hσ0 hσ1 hs hk).choose else 0
    let K_cr : ℝ := K_cr₁ + K_cr₂
    have hCch_nn : 0 ≤ C_ch :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have hKsup_nn : 0 ≤ K_sup := Finset.sum_nonneg fun k _ ↦ by
      split_ifs with hk
      · exact (sup_cross_pair_le.{u₁, u₂} n k s (σ := σ) hs hk).choose_spec.1.le
      · exact le_rfl
    have hKcr₁_nn : 0 ≤ K_cr₁ := Finset.sum_nonneg fun k _ ↦ by
      split_ifs with hk
      · exact (interp_cross_pair_le.{u₁, u₂} n k s hσ0 hσ1 hs hk).choose_spec.1.le
      · exact le_rfl
    have hKcr₂_nn : 0 ≤ K_cr₂ := Finset.sum_nonneg fun k _ ↦ by
      split_ifs with hk
      · exact (interp_cross_pair_le.{u₂, u₁} n k s hσ0 hσ1 hs hk).choose_spec.1.le
      · exact le_rfl
    have hKcr_nn : 0 ≤ K_cr := add_nonneg hKcr₁_nn hKcr₂_nn
    let C_tot : ℝ := C_ch * (K_sup + 2 * K_cr) + 1
    refine ⟨C_tot, by positivity, fun T {E₁ E₂ E₃} _ _ _ _ _ _ B {u₁ u₂} hu₁ hu₂ ↦ ?_⟩
    have hbd_bi : HasBoundedSpatialDerivs n T s (fun x t ↦ B (u₁ x t) (u₂ x t)) :=
      hu₁.bounded.bilinear B hu₂.bounded
    let P : ℝ := spatialNorm n T 0 u₁ * spatialHolderNorm n T s σ u₂ +
      spatialHolderNorm n T s σ u₁ * spatialNorm n T 0 u₂
    have hP_nn : 0 ≤ P :=
      add_nonneg (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialHolderNorm_nonneg _ _ _ _ _))
        (mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) (spatialNorm_nonneg _ _ _ _))
    have hsup_k : ∀ {k : ℕ}, k ≤ s →
        spatialNorm n T k u₁ * spatialNorm n T (s - k) u₂ ≤ K_sup * P := fun {k} hk ↦ by
      have hterm := (sup_cross_pair_le.{u₁, u₂} n k s (σ := σ) hs hk).choose_spec.2 T hu₁ hu₂
      have hle_sum :
          (sup_cross_pair_le.{u₁, u₂} n k s (σ := σ) hs hk).choose ≤ K_sup := by
        have hmem := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
        have hle := Finset.single_le_sum
          (f := fun j ↦
            if hj : j ≤ s then (sup_cross_pair_le.{u₁, u₂} n j s (σ := σ) hs hj).choose else 0)
          (fun j _ ↦ by
            split_ifs with hj
            · exact (sup_cross_pair_le.{u₁, u₂} n j s (σ := σ) hs hj).choose_spec.1.le
            · exact le_rfl)
          hmem
        simpa only [hk, dite_true] using hle
      exact hterm.trans (mul_le_mul_of_nonneg_right hle_sum hP_nn)
    have hcr_k : ∀ {k : ℕ}, k ≤ s →
        spatialHolderNorm n T k σ u₁ * spatialNorm n T (s - k) u₂ ≤ K_cr * P := fun {k} hk ↦ by
      have hterm := (interp_cross_pair_le.{u₁, u₂} n k s hσ0 hσ1 hs hk).choose_spec.2 T hu₁ hu₂
      have hle_sum :
          (interp_cross_pair_le.{u₁, u₂} n k s hσ0 hσ1 hs hk).choose ≤ K_cr := by
        have hmem := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
        have hle := Finset.single_le_sum
          (f := fun j ↦
            if hj : j ≤ s then (interp_cross_pair_le.{u₁, u₂} n j s hσ0 hσ1 hs hj).choose else 0)
          (fun j _ ↦ by
            split_ifs with hj
            · exact (interp_cross_pair_le.{u₁, u₂} n j s hσ0 hσ1 hs hj).choose_spec.1.le
            · exact le_rfl) hmem
        have h1 : (interp_cross_pair_le.{u₁, u₂} n k s hσ0 hσ1 hs hk).choose ≤ K_cr₁ := by
          simpa only [hk, dite_true] using hle
        exact h1.trans (le_add_of_nonneg_right hKcr₂_nn)
      exact hterm.trans (mul_le_mul_of_nonneg_right hle_sum hP_nn)
    have hcr_k' : ∀ {k : ℕ}, k ≤ s →
        spatialNorm n T k u₁ * spatialHolderNorm n T (s - k) σ u₂ ≤ K_cr * P := fun {k} hk ↦ by
      have hk' : s - k ≤ s := Nat.sub_le s k
      let C_k : ℝ := (interp_cross_pair_le.{u₂, u₁} n (s - k) s hσ0 hσ1 hs hk').choose
      have hterm0 : spatialHolderNorm n T (s - k) σ u₂ * spatialNorm n T (s - (s - k)) u₁ ≤
          C_k * (spatialNorm n T 0 u₂ * spatialHolderNorm n T s σ u₁ +
            spatialHolderNorm n T s σ u₂ * spatialNorm n T 0 u₁) :=
        (interp_cross_pair_le.{u₂, u₁} n (s - k) s hσ0 hσ1 hs hk').choose_spec.2 T hu₂ hu₁
      have hP_sym : spatialNorm n T 0 u₂ * spatialHolderNorm n T s σ u₁ +
          spatialHolderNorm n T s σ u₂ * spatialNorm n T 0 u₁ = P := by
        dsimp only [P]; ring
      rw [Nat.sub_sub_self hk, hP_sym, mul_comm (spatialHolderNorm n T (s - k) σ u₂)] at hterm0
      have hle_sum : C_k ≤ K_cr := by
        have hmem := Finset.mem_range.mpr (Nat.lt_succ_of_le hk')
        have hle := Finset.single_le_sum
          (f := fun j ↦
            if hj : j ≤ s then (interp_cross_pair_le.{u₂, u₁} n j s hσ0 hσ1 hs hj).choose else 0)
          (fun j _ ↦ by
            split_ifs with hj
            · exact (interp_cross_pair_le.{u₂, u₁} n j s hσ0 hσ1 hs hj).choose_spec.1.le
            · exact le_rfl) hmem
        have h2 : C_k ≤ K_cr₂ := by simpa only [hk', dite_true] using hle
        exact h2.trans (le_add_of_nonneg_left hKcr₁_nn)
      exact hterm0.trans (mul_le_mul_of_nonneg_right hle_sum hP_nn)
    have hchoose_le : ∀ α ∈ MultiIndex.degreeLeFinset n s,
        (∑ γ ∈ α.iicFinset, (α.choose γ : ℝ)) ≤ C_ch := fun α hα ↦
      Finset.single_le_sum (f := fun β : MultiIndex n ↦ ∑ γ ∈ β.iicFinset, (β.choose γ : ℝ))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hα
    have hS : spatialNorm n T s (fun x t ↦ B (u₁ x t) (u₂ x t)) ≤
        C_ch * K_sup * ‖B‖ * P := by
      refine spatialNorm_le
        (mul_nonneg (mul_nonneg (mul_nonneg hCch_nn hKsup_nn) (norm_nonneg B)) hP_nn)
        fun α hα x t ht ↦ ?_
      have hα_deg := MultiIndex.mem_degreeLeFinset_iff.mp hα
      rw [spatialPartial_bilinear B α
        ((bd_contDiff_ns hu₁.bounded ht).of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr hα_deg))
        ((bd_contDiff_ns hu₂.bounded ht).of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr hα_deg)) x]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ γ ∈ α.iicFinset,
              ‖(α.choose γ : ℝ) • B (spatialPartial γ u₁ x t) (spatialPartial (α - γ) u₂ x t)‖
          ≤ ∑ γ ∈ α.iicFinset, (α.choose γ : ℝ) * (‖B‖ * (K_sup * P)) := by
            refine Finset.sum_le_sum fun γ hγ ↦ ?_
            have hle := MultiIndex.mem_iicFinset_iff.mp hγ
            have hγ_le : γ.degree ≤ s := (degree_mono_le' hle).trans hα_deg
            have hsub_le : (α - γ).degree ≤ s - γ.degree := by
              rw [degree_sub_of_le hle]; exact Nat.sub_le_sub_right hα_deg _
            rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ‖B (spatialPartial γ u₁ x t) (spatialPartial (α - γ) u₂ x t)‖
                ≤ ‖B‖ * ‖spatialPartial γ u₁ x t‖ * ‖spatialPartial (α - γ) u₂ x t‖ :=
                  B.le_opNorm₂ _ _
              _ = ‖B‖ * (‖spatialPartial γ u₁ x t‖ * ‖spatialPartial (α - γ) u₂ x t‖) := by ring
              _ ≤ ‖B‖ * (spatialNorm n T γ.degree u₁ * spatialNorm n T (s - γ.degree) u₂) := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _)
                    (spatialNorm_nonneg _ _ _ _)) (norm_nonneg B)
                  · exact norm_spatialPartial_le (hu₁.bounded.mono hγ_le)
                      (MultiIndex.mem_degreeLeFinset_iff.mpr le_rfl) x ht
                  · exact norm_spatialPartial_le (hu₂.bounded.mono (by omega : s - γ.degree ≤ s))
                      (MultiIndex.mem_degreeLeFinset_iff.mpr hsub_le) x ht
              _ ≤ ‖B‖ * (K_sup * P) := mul_le_mul_of_nonneg_left (hsup_k hγ_le) (norm_nonneg B)
        _ = (∑ γ ∈ α.iicFinset, (α.choose γ : ℝ)) * (‖B‖ * (K_sup * P)) := by
            rw [← Finset.sum_mul]
        _ ≤ C_ch * (‖B‖ * (K_sup * P)) :=
            mul_le_mul_of_nonneg_right (hchoose_le α hα)
              (mul_nonneg (norm_nonneg B) (mul_nonneg hKsup_nn hP_nn))
        _ = C_ch * K_sup * ‖B‖ * P := by ring
    have hH : σ ≠ 0 → ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x y : Euc n, ∀ t ∈ Set.Icc 0 T,
        x ≠ y → ‖x - y‖ ≤ 1 →
          ‖spatialPartial α (fun x' t' ↦ B (u₁ x' t') (u₂ x' t')) x t -
            spatialPartial α (fun x' t' ↦ B (u₁ x' t') (u₂ x' t')) y t‖ ≤
              (2 * C_ch * K_cr * ‖B‖ * P) * ‖x - y‖ ^ σ := by
      intro hσ α hα x y t ht _ hle
      have hα_deg := MultiIndex.mem_degreeLeFinset_iff.mp hα
      rw [spatialPartial_bilinear B α
        ((bd_contDiff_ns hu₁.bounded ht).of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr hα_deg))
        ((bd_contDiff_ns hu₂.bounded ht).of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr hα_deg)) x,
        spatialPartial_bilinear B α
        ((bd_contDiff_ns hu₁.bounded ht).of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr hα_deg))
        ((bd_contDiff_ns hu₂.bounded ht).of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr hα_deg)) y,
        ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ γ ∈ α.iicFinset,
              ‖(α.choose γ : ℝ) • B (spatialPartial γ u₁ x t) (spatialPartial (α - γ) u₂ x t) -
                (α.choose γ : ℝ) • B (spatialPartial γ u₁ y t) (spatialPartial (α - γ) u₂ y t)‖
          ≤ ∑ γ ∈ α.iicFinset, (α.choose γ : ℝ) * (2 * ‖B‖ * (K_cr * P) * ‖x - y‖ ^ σ) := by
            refine Finset.sum_le_sum fun γ hγ ↦ ?_
            have hle_i := MultiIndex.mem_iicFinset_iff.mp hγ
            have hγ_le : γ.degree ≤ s := (degree_mono_le' hle_i).trans hα_deg
            have hsub_le : (α - γ).degree ≤ s - γ.degree := by
              rw [degree_sub_of_le hle_i]; exact Nat.sub_le_sub_right hα_deg _
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, Nat.abs_cast]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsplit : B (spatialPartial γ u₁ x t) (spatialPartial (α - γ) u₂ x t) -
                B (spatialPartial γ u₁ y t) (spatialPartial (α - γ) u₂ y t) =
                B (spatialPartial γ u₁ x t)
                  (spatialPartial (α - γ) u₂ x t - spatialPartial (α - γ) u₂ y t) +
                B (spatialPartial γ u₁ x t - spatialPartial γ u₁ y t)
                  (spatialPartial (α - γ) u₂ y t) := by
              rw [map_sub (B (spatialPartial γ u₁ x t)), map_sub B, sub_apply]; abel
            rw [hsplit]
            have h1 := norm_spatialPartial_diff_le_spatialHolderNorm (hu₁.mono hγ_le) hσ
              (MultiIndex.mem_degreeLeFinset_iff.mpr le_rfl) x y ht hle
            have h1' : ‖spatialPartial γ u₁ x t - spatialPartial γ u₁ y t‖ ≤
                spatialHolderNorm n T γ.degree σ u₁ * ‖x - y‖ ^ σ :=
              h1.trans (mul_le_mul_of_nonneg_right
                (sub_le_self _ (spatialNorm_nonneg _ _ _ _)) (Real.rpow_nonneg (norm_nonneg _) σ))
            have h2 := norm_spatialPartial_diff_le_spatialHolderNorm
              (hu₂.mono (by omega : s - γ.degree ≤ s)) hσ
              (MultiIndex.mem_degreeLeFinset_iff.mpr hsub_le) x y ht hle
            have h2' : ‖spatialPartial (α - γ) u₂ x t - spatialPartial (α - γ) u₂ y t‖ ≤
                spatialHolderNorm n T (s - γ.degree) σ u₂ * ‖x - y‖ ^ σ :=
              h2.trans (mul_le_mul_of_nonneg_right
                (sub_le_self _ (spatialNorm_nonneg _ _ _ _)) (Real.rpow_nonneg (norm_nonneg _) σ))
            have h1_s := norm_spatialPartial_le (hu₁.bounded.mono hγ_le)
              (MultiIndex.mem_degreeLeFinset_iff.mpr le_rfl) x ht
            have h2_s := norm_spatialPartial_le (hu₂.bounded.mono (by omega : s - γ.degree ≤ s))
              (MultiIndex.mem_degreeLeFinset_iff.mpr hsub_le) y ht
            calc ‖B _ _ + B _ _‖ ≤ ‖B _ _‖ + ‖B _ _‖ := norm_add_le _ _
              _ ≤ ‖B‖ * ‖spatialPartial γ u₁ x t‖ *
                    ‖spatialPartial (α - γ) u₂ x t - spatialPartial (α - γ) u₂ y t‖ +
                  ‖B‖ * ‖spatialPartial γ u₁ x t - spatialPartial γ u₁ y t‖ *
                    ‖spatialPartial (α - γ) u₂ y t‖ :=
                  add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
              _ ≤ ‖B‖ * spatialNorm n T γ.degree u₁ *
                    (spatialHolderNorm n T (s - γ.degree) σ u₂ * ‖x - y‖ ^ σ) +
                  ‖B‖ * (spatialHolderNorm n T γ.degree σ u₁ * ‖x - y‖ ^ σ) *
                    spatialNorm n T (s - γ.degree) u₂ := by
                  refine add_le_add ?_ ?_
                  · exact mul_le_mul (mul_le_mul_of_nonneg_left h1_s (norm_nonneg B)) h2'
                      (norm_nonneg _) (mul_nonneg (norm_nonneg B) (spatialNorm_nonneg _ _ _ _))
                  · exact mul_le_mul (mul_le_mul_of_nonneg_left h1' (norm_nonneg B)) h2_s
                      (norm_nonneg _) (mul_nonneg (norm_nonneg B)
                        (mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _)
                          (Real.rpow_nonneg (norm_nonneg _) σ)))
              _ = ‖B‖ * (spatialNorm n T γ.degree u₁ * spatialHolderNorm n T (s - γ.degree) σ u₂ +
                    spatialHolderNorm n T γ.degree σ u₁ * spatialNorm n T (s - γ.degree) u₂) *
                    ‖x - y‖ ^ σ := by ring
              _ ≤ ‖B‖ * (K_cr * P + K_cr * P) * ‖x - y‖ ^ σ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (add_le_add (hcr_k' hγ_le) (hcr_k hγ_le))
                      (norm_nonneg B))
                    (Real.rpow_nonneg (norm_nonneg _) σ)
              _ = 2 * ‖B‖ * (K_cr * P) * ‖x - y‖ ^ σ := by ring
        _ = (∑ γ ∈ α.iicFinset, (α.choose γ : ℝ)) * (2 * ‖B‖ * (K_cr * P) * ‖x - y‖ ^ σ) := by
            rw [← Finset.sum_mul]
        _ ≤ C_ch * (2 * ‖B‖ * (K_cr * P) * ‖x - y‖ ^ σ) :=
            mul_le_mul_of_nonneg_right (hchoose_le α hα)
              (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hKcr_nn hP_nn))
                (Real.rpow_nonneg (norm_nonneg _) σ))
        _ = (2 * C_ch * K_cr * ‖B‖ * P) * ‖x - y‖ ^ σ := by ring
    have hfin := spatialHolderNorm_le_of_bounds
      (mul_nonneg (mul_nonneg (mul_nonneg hCch_nn hKsup_nn) (norm_nonneg B)) hP_nn)
      (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * C_ch * K_cr) (norm_nonneg B)) hP_nn)
      hbd_bi hS hH
    refine ⟨hfin.1, hfin.2.trans ?_⟩
    have hle1 : C_ch * K_sup * ‖B‖ * P + 2 * C_ch * K_cr * ‖B‖ * P =
        (C_ch * (K_sup + 2 * K_cr)) * ‖B‖ * P := by ring
    rw [hle1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) (norm_nonneg B)) hP_nn

end BilinearZero

theorem spatialHolderNorm_mul_zero_le (n s : ℕ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ (T : ℝ) {u₁ u₂ : Euc n → ℝ → ℝ},
      HasFiniteSpatialHolder n T s σ u₁ →
      HasFiniteSpatialHolder n T s σ u₂ →
      HasFiniteSpatialHolder n T s σ (fun x t ↦ u₁ x t * u₂ x t) ∧
        spatialHolderNorm n T s σ (fun x t ↦ u₁ x t * u₂ x t) ≤
          C * (spatialNorm n T 0 u₁ * spatialHolderNorm n T s σ u₂ +
            spatialHolderNorm n T s σ u₁ * spatialNorm n T 0 u₂) := by
  obtain ⟨C, hC, hbi⟩ := spatialHolderNorm_bilinear_zero_le n s hσ0 hσ1
  refine ⟨C, hC, fun T {u₁ u₂} hu₁ hu₂ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hbi T (ContinuousLinearMap.mul ℝ ℝ) hu₁ hu₂
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) hC.le).trans_eq
      (mul_one C)
  · exact add_nonneg (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialHolderNorm_nonneg _ _ _ _ _))
      (mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) (spatialNorm_nonneg _ _ _ _))

theorem spatialHolderNorm_inner_zero_le (n s : ℕ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ (T : ℝ) {u₁ u₂ : Euc n → ℝ → Euc n},
      HasFiniteSpatialHolder n T s σ u₁ →
      HasFiniteSpatialHolder n T s σ u₂ →
      HasFiniteSpatialHolder n T s σ (fun x t ↦ inner ℝ (u₁ x t) (u₂ x t)) ∧
        spatialHolderNorm n T s σ (fun x t ↦ inner ℝ (u₁ x t) (u₂ x t)) ≤
          C * (spatialNorm n T 0 u₁ * spatialHolderNorm n T s σ u₂ +
            spatialHolderNorm n T s σ u₁ * spatialNorm n T 0 u₂) := by
  obtain ⟨C, hC, hbi⟩ := spatialHolderNorm_bilinear_zero_le n s hσ0 hσ1
  refine ⟨C, hC, fun T {u₁ u₂} hu₁ hu₂ ↦ ?_⟩
  have hfun : (fun x t ↦ inner ℝ (u₁ x t) (u₂ x t)) =
      fun x t ↦ (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ) (u₁ x t) (u₂ x t) :=
    funext fun _ ↦ funext fun _ ↦ by simp [innerSL_apply_apply]
  rw [hfun]
  obtain ⟨h1, h2⟩ := hbi T (innerSL ℝ) hu₁ hu₂
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left (opNorm_innerSL_le_one n) hC.le
  · exact add_nonneg (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialHolderNorm_nonneg _ _ _ _ _))
      (mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) (spatialNorm_nonneg _ _ _ _))

theorem spatialHolderNorm_spatialGradVec_le {n k : ℕ} {T σ : ℝ}
    {w : Euc n → ℝ → ℝ} (hw : HasFiniteSpatialHolder n T (k + 1) σ w) :
    HasFiniteSpatialHolder n T k σ (spatialGradVec w) ∧
      spatialHolderNorm n T k σ (spatialGradVec w) ≤
        (n : ℝ) * spatialHolderNorm n T (k + 1) σ w := by
  have hbd := hw.bounded.spatialGradVec
  have hS := spatialNorm_spatialGradVec_le hw.bounded
  have hH : σ ≠ 0 → ∀ α ∈ MultiIndex.degreeLeFinset n k, ∀ x y : Euc n, ∀ t ∈ Set.Icc 0 T,
      x ≠ y → ‖x - y‖ ≤ 1 →
        ‖spatialPartial α (spatialGradVec w) x t - spatialPartial α (spatialGradVec w) y t‖ ≤
          ((n : ℝ) * (spatialHolderNorm n T (k + 1) σ w - spatialNorm n T (k + 1) w)) *
            ‖x - y‖ ^ σ := by
    intro hσ α hα x y t ht _ hle
    have hα_deg := MultiIndex.mem_degreeLeFinset_iff.mp hα
    have hcd := (bd_contDiff_ns hw.bounded ht).of_le
      ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega : α.degree + 1 ≤ k + 1))
    rw [spatialPartial_spatialGradVec α hcd x, spatialPartial_spatialGradVec α hcd y]
    let vec : Euc n := WithLp.toLp 2 fun i : Fin n ↦
      spatialPartial (α + Pi.single i 1) w x t - spatialPartial (α + Pi.single i 1) w y t
    have hdiff_eq : (WithLp.toLp 2 fun i : Fin n ↦ spatialPartial (α + Pi.single i 1) w x t) -
        (WithLp.toLp 2 fun i : Fin n ↦ spatialPartial (α + Pi.single i 1) w y t) = vec := by
      ext i; rfl
    rw [hdiff_eq]
    change ‖vec‖ ≤ _
    rw [euc_eq_sum_single vec]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin n, ‖(spatialPartial (α + Pi.single i 1) w x t -
              spatialPartial (α + Pi.single i 1) w y t) •
            (EuclideanSpace.single i (1 : ℝ) : Euc n)‖
        ≤ ∑ _i : Fin n, (spatialHolderNorm n T (k + 1) σ w - spatialNorm n T (k + 1) w) *
            ‖x - y‖ ^ σ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, norm_single_one, mul_one]
          have hmem : α + Pi.single i 1 ∈ MultiIndex.degreeLeFinset n (k + 1) :=
            MultiIndex.mem_degreeLeFinset_iff.mpr
              (by rw [degree_add_eq, degree_single_one (d := n) i]; omega)
          exact norm_spatialPartial_diff_le_spatialHolderNorm hw hσ hmem x y ht hle
      _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hfin := spatialHolderNorm_le_of_bounds
    (mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg _ _ _ _))
    (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (spatialNorm_le_spatialHolderNorm _ _ _ _ _)))
    hbd hS (by intro hσ; exact hH hσ)
  refine ⟨hfin.1, hfin.2.trans_eq (by ring)⟩

theorem spatialHolderNorm_le_spatialNorm_succ {n s : ℕ} {T σ : ℝ} (_hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasBoundedSpatialDerivs n T (s + 1) w) :
    HasFiniteSpatialHolder n T s σ w ∧
      spatialHolderNorm n T s σ w ≤ ((n : ℝ) + 1) * spatialNorm n T (s + 1) w := by
  have hbd_s : HasBoundedSpatialDerivs n T s w := hw.mono (Nat.le_succ s)
  have hS : spatialNorm n T s w ≤ spatialNorm n T (s + 1) w :=
    spatialNorm_mono hw (Nat.le_succ s)
  have hH : σ ≠ 0 → ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x y : Euc n, ∀ t ∈ Set.Icc 0 T,
      x ≠ y → ‖x - y‖ ≤ 1 →
        ‖spatialPartial α w x t - spatialPartial α w y t‖ ≤
          ((n : ℝ) * spatialNorm n T (s + 1) w) * ‖x - y‖ ^ σ := by
    intro _ α hα x y t ht hxy hle
    have hα_deg := MultiIndex.mem_degreeLeFinset_iff.mp hα
    let φ : Euc n → F := fun z ↦ spatialPartial α w z t
    have hφ_cd : ContDiff ℝ (1 : ℕ) φ := by
      have hcd := (bd_contDiff_ns hw ht).of_le
        ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega : 1 + α.degree ≤ s + 1))
      have heq : φ = α.partialDerivAlpha (fun z ↦ w z t) :=
        funext fun z ↦ spatialPartial_def α w z t
      rw [heq]
      exact MultiIndex.ContDiff.partialDerivAlpha (m := (1 : WithTop ℕ∞)) hcd α
        ((Nat.cast_le (α := WithTop ℕ∞)).mpr le_rfl)
    have hmvt : ‖φ x - φ y‖ ≤ ((n : ℝ) * spatialNorm n T (s + 1) w) * ‖x - y‖ := by
      refine Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hφ_cd.differentiable (by norm_num) z)
        (fun z _ ↦ norm_fderiv_le_of_partialDeriv_le (spatialNorm_nonneg _ _ _ _) fun i ↦ ?_)
        convex_univ (mem_univ y) (mem_univ x)
      have heq : φ = α.partialDerivAlpha (fun q ↦ w q t) :=
        funext fun q ↦ spatialPartial_def α w q t
      rw [PaperLib.Analysis.PDE.partialDeriv_apply, heq, ← PaperLib.Analysis.PDE.partialDeriv_apply,
        ← MultiIndex.partialDerivAlpha_add_single α i ((bd_contDiff_ns hw ht).of_le
          ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega : α.degree + 1 ≤ s + 1))).contDiffAt,
        ← spatialPartial_def]
      exact norm_spatialPartial_le hw (MultiIndex.mem_degreeLeFinset_iff.mpr
        (by rw [degree_add_eq, degree_single_one (d := n) i]; omega)) z ht
    have hrpow : ‖x - y‖ ≤ ‖x - y‖ ^ σ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (norm_sub_pos_iff.mpr hxy) hle hσ1
    exact hmvt.trans (mul_le_mul_of_nonneg_left hrpow (mul_nonneg (Nat.cast_nonneg n)
      (spatialNorm_nonneg _ _ _ _)))
  have hfin := spatialHolderNorm_le_of_bounds (spatialNorm_nonneg n T (s + 1) w)
    (mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg _ _ _ _)) hbd_s hS hH
  exact ⟨hfin.1, hfin.2.trans_eq (by ring)⟩


/-! ### Parametric Interval-Integral Spatial Estimates -/

theorem fderiv_apply_eq_sum_partialDeriv {n : ℕ} {φ : Euc n → ℝ} {p v : Euc n} :
    fderiv ℝ φ p v = ∑ i : Fin n, v.ofLp i * PaperLib.Analysis.PDE.partialDeriv i φ p := by
  have hv := euc_eq_sum_single v
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, PaperLib.Analysis.PDE.partialDeriv_apply]

private lemma contDiff_prod_partialDeriv {n : ℕ} (k : ℕ) {Φ : ℝ × Euc n → ℝ}
    (hΦ : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) Φ) (i : Fin n) :
    ContDiff ℝ (k : ℕ)
      (fun q : ℝ × Euc n ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ Φ (q.1, y)) q.2) := by
  have heq : (fun q : ℝ × Euc n ↦
      PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ Φ (q.1, y)) q.2) =
      fun q : ℝ × Euc n ↦ fderiv ℝ Φ q (0, EuclideanSpace.single i (1 : ℝ)) := by
    funext q
    have hcomp : HasFDerivAt (fun y ↦ Φ (q.1, y))
        ((fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ ℝ (Euc n))) q.2 :=
      ((hΦ.differentiable (by norm_num) q).hasFDerivAt).comp q.2
        ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))
    rw [PaperLib.Analysis.PDE.partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]
  rw [heq]
  exact (hΦ.fderiv_right ((Nat.cast_le (α := WithTop ℕ∞)).mpr le_rfl)).clm_apply contDiff_const

private lemma contDiff_prod_partialDerivAlpha {n : ℕ} :
    ∀ (k : ℕ) (α : MultiIndex n), α.degree = k → ∀ {r : ℕ} {Φ : ℝ × Euc n → ℝ},
      ContDiff ℝ ((r + k : ℕ) : WithTop ℕ∞) Φ →
      ContDiff ℝ (r : ℕ) (fun q : ℝ × Euc n ↦ α.partialDerivAlpha (fun y ↦ Φ (q.1, y)) q.2)
  | 0, α, hα, r, Φ, hΦ => by
    have hα0 := multiIndex_eq_zero_of_degree_eq_zero hα
    subst hα0
    simpa only [MultiIndex.partialDerivAlpha_zero, Nat.add_zero] using hΦ
  | k + 1, α, hα, r, Φ, hΦ => by
    obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ α.degree)
    let α' : MultiIndex n := α - Pi.single i 1
    have hα_eq : α' + Pi.single i 1 = α := sub_single_add_single hi
    have hα'_deg : α'.degree = k := by
      have hs := congrArg MultiIndex.degree hα_eq
      rw [degree_add_eq, degree_single_one (d := n) i] at hs; omega
    have hΦ' : ContDiff ℝ ((r + 1 + k : ℕ) : WithTop ℕ∞) Φ := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hΦ
    have hind := contDiff_prod_partialDerivAlpha k α' hα'_deg hΦ'
    have hpart := contDiff_prod_partialDeriv r hind i
    have heq : (fun q : ℝ × Euc n ↦ α.partialDerivAlpha (fun y ↦ Φ (q.1, y)) q.2) =
        fun q : ℝ × Euc n ↦
          PaperLib.Analysis.PDE.partialDeriv i
            (fun y ↦ α'.partialDerivAlpha (fun z ↦ Φ (q.1, z)) y) q.2 := by
      funext q
      have hcd_q :
          ContDiffAt ℝ ((α'.degree + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ Φ (q.1, y)) q.2 := by
        rw [hα'_deg]
        have hslice : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ Φ (q.1, y)) :=
          (hΦ.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega))).comp
            (contDiff_const.prodMk contDiff_id)
        exact hslice.contDiffAt
      rw [← MultiIndex.partialDerivAlpha_add_single α' i hcd_q, hα_eq]
    rwa [heq]

private lemma integral_contDiff_and_partialDeriv {n : ℕ} :
    ∀ (k : ℕ) {Φ : ℝ × Euc n → ℝ},
      (∀ x : Euc n, ContinuousOn (fun r ↦ Φ (r, x)) (Set.Icc 0 1)) →
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ (k : ℕ) (fun x ↦ Φ (r, x))) →
      (∀ α ∈ MultiIndex.degreeLeFinset n k,
        ContinuousOn (fun q : ℝ × Euc n ↦ α.partialDerivAlpha (fun y ↦ Φ (q.1, y)) q.2)
          (Set.Icc 0 1 ×ˢ Set.univ) ∧
        ∃ B : ℝ, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc n,
          |α.partialDerivAlpha (fun y ↦ Φ (r, y)) x| ≤ B) →
      ContDiff ℝ (k : ℕ) (fun x ↦ ∫ r in (0 : ℝ)..1, Φ (r, x)) ∧
        ∀ α ∈ MultiIndex.degreeLeFinset n k, ∀ x : Euc n,
          α.partialDerivAlpha (fun y ↦ ∫ r in (0 : ℝ)..1, Φ (r, y)) x =
            ∫ r in (0 : ℝ)..1, α.partialDerivAlpha (fun y ↦ Φ (r, y)) x
  | 0, Φ, hcont_r, _, hα => by
    obtain ⟨hcont0, B, hB⟩ := hα 0 (MultiIndex.zero_mem_degreeLeFinset n 0)
    have hcont_int : Continuous (fun x ↦ ∫ r in (0 : ℝ)..1, Φ (r, x)) := by
      rw [continuous_iff_continuousAt]; intro x₀
      refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ max B 0)
        (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ae_of_all _ fun r hr ↦ ?_)
        intervalIntegrable_const (ae_of_all _ fun r hr ↦ ?_)
      · rw [Set.uIoc_of_le zero_le_one]
        exact ((hcont_r x).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · rw [Set.uIoc_of_le zero_le_one] at hr
        have := hB r (Set.Ioc_subset_Icc_self hr) x
        rw [MultiIndex.partialDerivAlpha_zero] at this
        rw [Real.norm_eq_abs]; exact this.trans (le_max_left B 0)
      · rw [Set.uIoc_of_le zero_le_one] at hr
        have hcr : Continuous (fun y : Euc n ↦
            MultiIndex.partialDerivAlpha 0 (fun z ↦ Φ (r, z)) y) :=
          continuousOn_univ.mp (hcont0.comp (continuousOn_const.prodMk continuousOn_id)
            fun y _ ↦ ⟨Set.Ioc_subset_Icc_self hr, trivial⟩)
        simpa [MultiIndex.partialDerivAlpha_zero] using hcr.continuousAt
    refine ⟨contDiff_zero.mpr hcont_int, fun α hα' x ↦ ?_⟩
    have hα0 := multiIndex_eq_zero_of_degree_eq_zero
      (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hα'))
    subst hα0; simp
  | k + 1, Φ, hcont_r, hcd_k1, hα => by
    have hpi_mem : ∀ i : Fin n,
        (Pi.single i 1 : MultiIndex n) ∈ MultiIndex.degreeLeFinset n (k + 1) :=
      fun i ↦ MultiIndex.mem_degreeLeFinset_iff.mpr (by rw [degree_single_one (d := n) i]; omega)
    let B₁ : ℝ := ∑ i : Fin n, max (hα (Pi.single i 1) (hpi_mem i)).2.choose 0
    have hB₁_bd : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc n, ∀ i : Fin n,
        |PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ Φ (r, y)) x| ≤ B₁ := fun r hr x i ↦ by
      have hb := (hα (Pi.single i 1) (hpi_mem i)).2.choose_spec r hr x
      rw [MultiIndex.partialDerivAlpha_single_one] at hb
      exact hb.trans ((le_max_left _ _).trans (Finset.single_le_sum
        (f := fun j ↦ max (hα (Pi.single j 1) (hpi_mem j)).2.choose 0)
        (fun j _ ↦ le_max_right _ 0) (Finset.mem_univ i)))
    have hB₁_nn : 0 ≤ B₁ := Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0
    have hfderiv_pt : ∀ x₀ : Euc n,
        HasFDerivAt (fun x ↦ ∫ r in (0 : ℝ)..1, Φ (r, x))
          (∫ r in (0 : ℝ)..1, fderiv ℝ (fun y ↦ Φ (r, y)) x₀) x₀ := fun x₀ ↦ by
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun x r ↦ Φ (r, x)) (F' := fun x r ↦ fderiv ℝ (fun y ↦ Φ (r, y)) x)
        (bound := fun _ ↦ (n : ℝ) * B₁) (a := (0 : ℝ)) (b := (1 : ℝ))
        (s := Set.univ) Filter.univ_mem (Eventually.of_forall fun x ↦ ?_) ?_ ?_
        (ae_of_all _ fun r hr x _ ↦ ?_) intervalIntegrable_const
        (ae_of_all _ fun r hr x _ ↦ ?_)
      · rw [Set.uIoc_of_le zero_le_one]
        exact ((hcont_r x).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
        exact (hcont_r x₀).integrableOn_Icc
      · rw [Set.uIoc_of_le zero_le_one]
        let G_r : ℝ → (Euc n →L[ℝ] ℝ) := fun r ↦ ∑ i : Fin n,
          PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ Φ (r, y)) x₀ •
            (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ)
        have hG_cont : ContinuousOn G_r (Set.Icc 0 1) := by
          have hsum_fn : ∀ (s : Finset (Fin n)), ContinuousOn (fun r ↦ ∑ i ∈ s,
              PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ Φ (r, y)) x₀ •
                (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ)) (Set.Icc 0 1) := by
            intro s; classical
            induction s using Finset.induction_on with
            | empty => simp [continuousOn_const]
            | @insert i s hi ih =>
              have hc_i : ContinuousOn
                  (fun r ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ Φ (r, y)) x₀)
                  (Set.Icc 0 1) := ((hα (Pi.single i 1) (hpi_mem i)).1.comp
                (continuousOn_id.prodMk (continuousOn_const (c := x₀)))
                fun r hr ↦ ⟨hr, trivial⟩).congr
                fun r _ ↦ by simp [MultiIndex.partialDerivAlpha_single_one]
              refine ((hc_i.smul
                (continuousOn_const (c := (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ)))).add
                ih).congr fun r _ ↦ ?_
              simp only [Finset.sum_insert hi, Pi.add_apply]; rfl
          exact hsum_fn Finset.univ
        have hcont_fd : ContinuousOn (fun r : ℝ ↦ fderiv ℝ (fun y ↦ Φ (r, y)) x₀) (Set.Icc 0 1) :=
          hG_cont.congr fun r _ ↦ by
            ext v; rw [sum_apply, fderiv_apply_eq_sum_partialDeriv]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [smul_apply, smul_eq_mul, PiLp.proj_apply]; ring
        exact (hcont_fd.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · rw [Set.uIoc_of_le zero_le_one] at hr
        exact norm_fderiv_le_of_partialDeriv_le hB₁_nn fun i ↦ by
          simpa only [Real.norm_eq_abs] using hB₁_bd r (Set.Ioc_subset_Icc_self hr) x i
      · rw [Set.uIoc_of_le zero_le_one] at hr
        exact ((hcd_k1 r (Set.Ioc_subset_Icc_self hr)).differentiable (by norm_num) x).hasFDerivAt
    have hfd_eq : ∀ x₀ : Euc n, fderiv ℝ (fun x ↦ ∫ r in (0 : ℝ)..1, Φ (r, x)) x₀ =
        ∑ i : Fin n, (∫ r in (0 : ℝ)..1,
            PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ Φ (r, y)) x₀) •
          (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ) := fun x₀ ↦ by
      rw [(hfderiv_pt x₀).fderiv]
      let G_r : ℝ → (Euc n →L[ℝ] ℝ) := fun r ↦ ∑ i : Fin n,
        PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ Φ (r, y)) x₀ •
          (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ)
      have hcongr_i :
          (∫ r in (0 : ℝ)..1, fderiv ℝ (fun y ↦ Φ (r, y)) x₀) = ∫ r in (0 : ℝ)..1, G_r r :=
        intervalIntegral.integral_congr fun r _ ↦ by
          ext v; rw [sum_apply, fderiv_apply_eq_sum_partialDeriv]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [smul_apply, smul_eq_mul, PiLp.proj_apply]; ring
      have hint_i : ∀ i ∈ Finset.univ, IntervalIntegrable
          (fun r ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ Φ (r, y)) x₀ •
            (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ)) volume 0 1 := fun i _ ↦ by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
        have hc_i : ContinuousOn
            (fun r ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ Φ (r, y)) x₀)
            (Set.Icc 0 1) := ((hα (Pi.single i 1) (hpi_mem i)).1.comp
          (continuousOn_id.prodMk (continuousOn_const (c := x₀)))
          fun r hr ↦ ⟨hr, trivial⟩).congr
          fun r _ ↦ by simp [MultiIndex.partialDerivAlpha_single_one]
        exact (hc_i.smul continuousOn_const).integrableOn_Icc
      rw [hcongr_i, intervalIntegral_sum' Finset.univ _ hint_i]
      exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_smul_const _ _
    have hIH : ∀ i : Fin n, ContDiff ℝ (k : ℕ)
          (fun x ↦ ∫ r in (0 : ℝ)..1,
            PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ Φ (r, y)) x) ∧
        ∀ α ∈ MultiIndex.degreeLeFinset n k, ∀ x : Euc n,
          α.partialDerivAlpha (fun y ↦ ∫ r in (0 : ℝ)..1,
              PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ Φ (r, z)) y) x =
            ∫ r in (0 : ℝ)..1, α.partialDerivAlpha
              (fun y ↦ PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ Φ (r, z)) y) x := fun i ↦ by
      let Φ_i : ℝ × Euc n → ℝ := fun q ↦
        PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ Φ (q.1, y)) q.2
      refine integral_contDiff_and_partialDeriv k (Φ := Φ_i) (fun x ↦ ?_) (fun r hr ↦ ?_)
        fun α hα_mem ↦ ?_
      · exact ((hα (Pi.single i 1) (hpi_mem i)).1.comp
          (continuousOn_id.prodMk (continuousOn_const (c := x)))
          fun r hr ↦ ⟨hr, trivial⟩).congr
          fun r _ ↦ by simp [Φ_i, MultiIndex.partialDerivAlpha_single_one]
      · have hfun : (fun x ↦ Φ_i (r, x)) =
            MultiIndex.partialDerivAlpha (Pi.single i 1) (fun x ↦ Φ (r, x)) :=
          funext fun x ↦ (MultiIndex.partialDerivAlpha_single_one i (fun z ↦ Φ (r, z)) x).symm
        rw [hfun]
        exact MultiIndex.ContDiff.partialDerivAlpha (m := (k : WithTop ℕ∞)) (hcd_k1 r hr)
          (Pi.single i 1 : MultiIndex n) (by
            rw [degree_single_one (d := n) i]; exact (Nat.cast_le (α := WithTop ℕ∞)).mpr le_rfl)
      · have hα_deg := MultiIndex.mem_degreeLeFinset_iff.mp hα_mem
        have hmem' : α + Pi.single i 1 ∈ MultiIndex.degreeLeFinset n (k + 1) :=
          MultiIndex.mem_degreeLeFinset_iff.mpr
            (by rw [degree_add_eq, degree_single_one (d := n) i]; omega)
        have heq_p : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ y : Euc n,
            α.partialDerivAlpha (fun z ↦ Φ_i (r, z)) y =
              (α + Pi.single i 1).partialDerivAlpha (fun z ↦ Φ (r, z)) y := fun r hr y ↦ by
          have hcd_y := ((hcd_k1 r hr).of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr
            (by omega : α.degree + 1 ≤ k + 1))).contDiffAt (x := y)
          exact (MultiIndex.partialDerivAlpha_add_single_inner α i hcd_y).symm
        refine ⟨(hα (α + Pi.single i 1) hmem').1.congr fun ⟨r, y⟩ ⟨hr, _⟩ ↦ heq_p r hr y,
          (hα (α + Pi.single i 1) hmem').2.choose, fun r hr y ↦ ?_⟩
        rw [heq_p r hr y]
        exact (hα (α + Pi.single i 1) hmem').2.choose_spec r hr y
    have hcd_all : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun x ↦ ∫ r in (0 : ℝ)..1, Φ (r, x)) := by
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun x ↦ (hfderiv_pt x).differentiableAt, fun htop ↦ absurd htop (by simp), ?_⟩
      rw [show fderiv ℝ (fun x ↦ ∫ r in (0 : ℝ)..1, Φ (r, x)) = fun x₀ ↦ ∑ i : Fin n,
          (∫ r in (0 : ℝ)..1, PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ Φ (r, y)) x₀) •
            (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ) from funext hfd_eq]
      exact ContDiff.sum fun i _ ↦ (hIH i).1.smul contDiff_const
    refine ⟨hcd_all, fun β hβ x ↦ ?_⟩
    have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
    by_cases h0 : β.degree = 0
    · have hβ0 := multiIndex_eq_zero_of_degree_eq_zero h0
      subst hβ0; simp
    · obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ β.degree)
      let α' : MultiIndex n := β - Pi.single i 1
      have hα_eq : α' + Pi.single i 1 = β := sub_single_add_single hi
      have hα'_deg : α'.degree ≤ k := by
        have hs := congrArg MultiIndex.degree hα_eq
        rw [degree_add_eq, degree_single_one (d := n) i] at hs; omega
      have hα'_mem := MultiIndex.mem_degreeLeFinset_iff.mpr hα'_deg
      have hcd_int := ((hcd_all).of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr
        (by omega : α'.degree + 1 ≤ k + 1))).contDiffAt (x := x)
      have hpart_eq : (fun y ↦ PaperLib.Analysis.PDE.partialDeriv i
          (fun z ↦ ∫ r in (0 : ℝ)..1, Φ (r, z)) y) =
          fun y ↦ ∫ r in (0 : ℝ)..1, PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ Φ (r, z)) y := by
        funext y
        rw [PaperLib.Analysis.PDE.partialDeriv_apply, hfd_eq y, sum_apply]
        simp only [smul_apply, smul_eq_mul, PiLp.proj_apply]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by
          have : (EuclideanSpace.single i (1 : ℝ) : Euc n).ofLp j = 0 := by
            simp [EuclideanSpace.single, Ne.symm hji]
          rw [this, mul_zero]) (fun hi' ↦ absurd (Finset.mem_univ i) hi')]
        have hii : (EuclideanSpace.single i (1 : ℝ) : Euc n).ofLp i = 1 := by
          simp [EuclideanSpace.single]
        rw [hii, mul_one]
      rw [← hα_eq, MultiIndex.partialDerivAlpha_add_single_inner α' i hcd_int]
      rw [show PaperLib.Analysis.PDE.partialDeriv i (fun x ↦ ∫ r in (0 : ℝ)..1, Φ (r, x)) =
          fun y ↦ ∫ r in (0 : ℝ)..1, PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ Φ (r, z)) y from
        hpart_eq, (hIH i).2 α' hα'_mem x]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hr
      have hcd_r := ((hcd_k1 r hr).of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr
        (by omega : α'.degree + 1 ≤ k + 1))).contDiffAt (x := x)
      exact (MultiIndex.partialDerivAlpha_add_single_inner α' i hcd_r).symm

private lemma continuousOn_param_partial {n m s : ℕ} {T R M : ℝ}
    {F : Euc n → Euc m → ℝ} (hF : HasBoundedJointDerivsOnBall n m s R M F)
    {u v : Euc n → ℝ → Euc m}
    (hu : HasBoundedSpatialDerivs n T s u) (hv : HasBoundedSpatialDerivs n T s v)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {α : MultiIndex n}
    (hα : α ∈ MultiIndex.degreeLeFinset n s) :
    ContinuousOn
      (fun q : ℝ × Euc n ↦
        α.partialDerivAlpha (fun y ↦ F y (u y t + q.1 • v y t)) q.2)
      (Set.Icc 0 1 ×ˢ Set.univ) := by
  let Ψ : ℝ × Euc n → ℝ := fun q ↦ F q.2 (u q.2 t + q.1 • v q.2 t)
  have hF_cd := ((hasBoundedJointDerivsOnBall_iff n m s R M F).mp hF).2.1
  have hΨ_cd : ContDiff ℝ (s : ℕ) Ψ := by
    refine hF_cd.comp (contDiff_snd.prodMk ?_)
    exact ((bd_contDiff_ns hu ht).comp contDiff_snd).add
      (contDiff_fst.smul ((bd_contDiff_ns hv ht).comp contDiff_snd))
  have hα_deg := MultiIndex.mem_degreeLeFinset_iff.mp hα
  have hΨ_deg : ContDiff ℝ ((0 + α.degree : ℕ) : WithTop ℕ∞) Ψ :=
    hΨ_cd.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega))
  exact (contDiff_zero.mp (contDiff_prod_partialDerivAlpha α.degree α rfl hΨ_deg)).continuousOn

/-- Differentiability under the integral sign and derivative commutation for parametric families
`x ↦ ∫ r in 0..1, w_r r * F x (u x t + r • v x t)`. -/
theorem param_integral_contDiff_and_eq {n m s : ℕ} {T R M : ℝ}
    {w_r : ℝ → ℝ} (hw_cont : ContinuousOn w_r (Set.Icc 0 1))
    {F : Euc n → Euc m → ℝ} (hF : HasBoundedJointDerivsOnBall n m s R M F)
    {u v : Euc n → ℝ → Euc m}
    (hu : HasBoundedSpatialDerivs n T s u) (hv : HasBoundedSpatialDerivs n T s v)
    (hball : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖u x t + r • v x t‖ ≤ R)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ContDiff ℝ (s : ℕ) (fun x ↦ ∫ r in (0 : ℝ)..1, w_r r * F x (u x t + r • v x t)) ∧
      ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x : Euc n,
        spatialPartial α
            (fun y τ ↦ ∫ r in (0 : ℝ)..1, w_r r * F y (u y τ + r • v y τ)) x t =
          ∫ r in (0 : ℝ)..1,
            w_r r * spatialPartial α (fun y τ ↦ F y (u y τ + r • v y τ)) x t := by
  let Φ : ℝ × Euc n → ℝ := fun q ↦ w_r q.1 * F q.2 (u q.2 t + q.1 • v q.2 t)
  let Ψ : ℝ × Euc n → ℝ := fun q ↦ F q.2 (u q.2 t + q.1 • v q.2 t)
  have hF_M0 := ((hasBoundedJointDerivsOnBall_iff n m s R M F).mp hF).1
  have hF_cd := ((hasBoundedJointDerivsOnBall_iff n m s R M F).mp hF).2.1
  have hΨ_cd : ContDiff ℝ (s : ℕ) Ψ := by
    refine hF_cd.comp (contDiff_snd.prodMk ?_)
    exact ((bd_contDiff_ns hu ht).comp contDiff_snd).add
      (contDiff_fst.smul ((bd_contDiff_ns hv ht).comp contDiff_snd))
  have hcomp_s := (spatialNorm_comp_le n m s).choose_spec
  let C_c := (spatialNorm_comp_le n m s).choose
  let M_uv : ℝ := C_c * M * (1 + spatialNorm n T 0 u + spatialNorm n T 0 v) ^ s *
    (1 + spatialNorm n T s u + spatialNorm n T s v)
  let S_w : Set ℝ := (fun r ↦ |w_r r|) '' Set.Icc (0 : ℝ) 1
  have hSw_bdd : BddAbove S_w := (isCompact_Icc.image_of_continuousOn hw_cont.abs).bddAbove
  let B_w : ℝ := sSup S_w
  have hBw_nn : 0 ≤ B_w :=
    (abs_nonneg (w_r 0)).trans (le_csSup hSw_bdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hwr_le : ∀ r ∈ Set.Icc (0 : ℝ) 1, |w_r r| ≤ B_w := fun r hr ↦
    le_csSup hSw_bdd ⟨r, hr, rfl⟩
  have heq_α : ∀ (α : MultiIndex n), α ∈ MultiIndex.degreeLeFinset n s → ∀ (r : ℝ) (x : Euc n),
      α.partialDerivAlpha (fun y ↦ Φ (r, y)) x =
        w_r r * α.partialDerivAlpha (fun y ↦ Ψ (r, y)) x := fun α hα r x ↦ by
    have hα_deg := MultiIndex.mem_degreeLeFinset_iff.mp hα
    have hcd_ψ : ContDiff ℝ (α.degree : ℕ) (fun y ↦ Ψ (r, y)) :=
      (hΨ_cd.comp (contDiff_const.prodMk contDiff_id)).of_le
        ((Nat.cast_le (α := WithTop ℕ∞)).mpr hα_deg)
    have hclm := partialDerivAlpha_clm (ContinuousLinearMap.lsmul ℝ ℝ (w_r r)) α hcd_ψ x
    simpa only [Φ, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hclm
  have hMuv_nn : 0 ≤ M_uv := by
    dsimp only [M_uv]
    exact mul_nonneg (mul_nonneg (mul_nonneg hcomp_s.1.le hF_M0) (pow_nonneg
      (add_nonneg (add_nonneg zero_le_one (spatialNorm_nonneg _ _ _ _))
        (spatialNorm_nonneg _ _ _ _)) _))
      (add_nonneg (add_nonneg zero_le_one (spatialNorm_nonneg _ _ _ _))
        (spatialNorm_nonneg _ _ _ _))
  have hint := integral_contDiff_and_partialDeriv s (Φ := Φ)
    (fun x ↦ hw_cont.mul
      ((hΨ_cd.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn))
    (fun r _ ↦ by
      dsimp only [Φ]
      exact contDiff_const.mul (hΨ_cd.comp (contDiff_const.prodMk contDiff_id)))
    (fun α hα ↦ by
      have hΨ_cont_α := continuousOn_param_partial hF hu hv ht hα
      refine ⟨((hw_cont.comp continuousOn_fst (fun q (hq : q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ↦
        hq.1)).mul hΨ_cont_α).congr (fun q _ ↦ heq_α α hα q.1 q.2), B_w * M_uv, fun r hr x ↦ ?_⟩
      let u_r : Euc n → ℝ → Euc m := fun y τ ↦ u y τ + r • v y τ
      have hu_r : HasBoundedSpatialDerivs n T s u_r := hu.add (hv.const_smul r)
      have hcomp := hcomp_s.2 T R M F u_r hF hu_r (hball r hr)
      have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
      have hsn_le : ∀ k : ℕ, k ≤ s →
          spatialNorm n T k u_r ≤ spatialNorm n T k u + spatialNorm n T k v := fun k hk ↦ by
        have h1 := spatialNorm_add_le (hu.mono hk) ((hv.mono hk).const_smul r)
        have h2 := spatialNorm_smul_le r (hv.mono hk)
        have h3 := mul_le_mul_of_nonneg_right hr_abs (spatialNorm_nonneg n T k v)
        rw [one_mul] at h3
        exact h1.trans (add_le_add le_rfl (h2.trans h3))
      have hcomp_bd : spatialNorm n T s (fun y τ ↦ F y (u_r y τ)) ≤ M_uv := by
        refine hcomp.2.trans ?_
        dsimp only [M_uv]
        refine mul_le_mul ?_ ?_ (add_nonneg zero_le_one (spatialNorm_nonneg _ _ _ _))
          (mul_nonneg (mul_nonneg hcomp_s.1.le hF_M0)
            (pow_nonneg (add_nonneg (add_nonneg zero_le_one (spatialNorm_nonneg _ _ _ _))
              (spatialNorm_nonneg _ _ _ _)) _))
        · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hcomp_s.1.le hF_M0)
          exact pow_le_pow_left₀
            (add_nonneg zero_le_one (spatialNorm_nonneg _ _ _ _))
            (by linarith [hsn_le 0 (Nat.zero_le s)]) s
        · linarith [hsn_le s le_rfl]
      have hψ_pt : |α.partialDerivAlpha (fun y ↦ Ψ (r, y)) x| ≤ M_uv := by
        have hn := norm_spatialPartial_le hcomp.1 hα x ht
        rw [spatialPartial_def, Real.norm_eq_abs] at hn
        exact hn.trans hcomp_bd
      rw [heq_α α hα r x, abs_mul]
      exact mul_le_mul (hwr_le r hr) hψ_pt (abs_nonneg _) hBw_nn)
  refine ⟨hint.1, fun α hα x ↦ ?_⟩
  rw [spatialPartial_def]
  change α.partialDerivAlpha (fun y ↦ ∫ r in (0 : ℝ)..1, Φ (r, y)) x = _
  rw [hint.2 α hα x]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [heq_α α hα r x, spatialPartial_def]

/-- `C^s` bound for parametric integrals `∫_0^1 w_r(r) F(x, u + r v) dr` with `|w_r| ≤ 1`. -/
theorem spatialNorm_param_integral_le (n m s : ℕ) :
    ∃ C > 0, ∀ (T R M : ℝ) {w_r : ℝ → ℝ} {F : Euc n → Euc m → ℝ} {u v : Euc n → ℝ → Euc m},
      ContinuousOn w_r (Set.Icc 0 1) →
      (∀ r ∈ Set.Icc (0 : ℝ) 1, |w_r r| ≤ 1) →
      HasBoundedJointDerivsOnBall n m s R M F →
      HasBoundedSpatialDerivs n T s u →
      HasBoundedSpatialDerivs n T s v →
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖u x t + r • v x t‖ ≤ R) →
      HasBoundedSpatialDerivs n T s
          (fun x t ↦ ∫ r in (0 : ℝ)..1, w_r r * F x (u x t + r • v x t)) ∧
        spatialNorm n T s
            (fun x t ↦ ∫ r in (0 : ℝ)..1, w_r r * F x (u x t + r • v x t)) ≤
          C * M * (1 + spatialNorm n T 0 u + spatialNorm n T 0 v) ^ s *
            (1 + spatialNorm n T s u + spatialNorm n T s v) := by
  obtain ⟨C, hC, hcomp⟩ := spatialNorm_comp_le n m s
  refine ⟨C, hC, fun T R M {w_r F u v} hw_cont hw_bd hF hu hv hball ↦ ?_⟩
  have hF_M0 := ((hasBoundedJointDerivsOnBall_iff n m s R M F).mp hF).1
  let B : ℝ := C * M * (1 + spatialNorm n T 0 u + spatialNorm n T 0 v) ^ s *
    (1 + spatialNorm n T s u + spatialNorm n T s v)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC.le hF_M0) (pow_nonneg
      (add_nonneg (add_nonneg zero_le_one (spatialNorm_nonneg _ _ _ _))
        (spatialNorm_nonneg _ _ _ _)) _))
      (add_nonneg (add_nonneg zero_le_one (spatialNorm_nonneg _ _ _ _))
        (spatialNorm_nonneg _ _ _ _))
  let I : Euc n → ℝ → ℝ := fun x t ↦ ∫ r in (0 : ℝ)..1, w_r r * F x (u x t + r • v x t)
  have hpt : ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialPartial α I x t‖ ≤ B := fun α hα x t ht ↦ by
    rw [(param_integral_contDiff_and_eq hw_cont hF hu hv hball ht).2 α hα x]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := B) (a := (0 : ℝ))
      (b := (1 : ℝ)) fun r hr ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hr
        have hr_cc := Set.Ioc_subset_Icc_self hr
        let u_r : Euc n → ℝ → Euc m := fun y τ ↦ u y τ + r • v y τ
        have hu_r : HasBoundedSpatialDerivs n T s u_r := hu.add (hv.const_smul r)
        have hcr := hcomp T R M F u_r hF hu_r (hball r hr_cc)
        have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨by linarith [hr_cc.1], hr_cc.2⟩
        have hsn_le : ∀ k : ℕ, k ≤ s →
            spatialNorm n T k u_r ≤ spatialNorm n T k u + spatialNorm n T k v := fun k hk ↦ by
          have h1 := spatialNorm_add_le (hu.mono hk) ((hv.mono hk).const_smul r)
          have h2 := spatialNorm_smul_le r (hv.mono hk)
          have h3 := mul_le_mul_of_nonneg_right hr_abs (spatialNorm_nonneg n T k v)
          rw [one_mul] at h3
          exact h1.trans (add_le_add le_rfl (h2.trans h3))
        have hcr_B : spatialNorm n T s (fun y τ ↦ F y (u_r y τ)) ≤ B := by
          refine hcr.2.trans ?_
          dsimp only [B]
          refine mul_le_mul ?_ ?_ (add_nonneg zero_le_one (spatialNorm_nonneg _ _ _ _))
            (mul_nonneg (mul_nonneg hC.le hF_M0)
              (pow_nonneg (add_nonneg (add_nonneg zero_le_one (spatialNorm_nonneg _ _ _ _))
                (spatialNorm_nonneg _ _ _ _)) _))
          · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le hF_M0)
            exact pow_le_pow_left₀
              (add_nonneg zero_le_one (spatialNorm_nonneg _ _ _ _))
              (by linarith [hsn_le 0 (Nat.zero_le s)]) s
          · linarith [hsn_le s le_rfl]
        have hsp_le : ‖spatialPartial α (fun y τ ↦ F y (u_r y τ)) x t‖ ≤ B :=
          (norm_spatialPartial_le hcr.1 hα x ht).trans hcr_B
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hw_bd r hr_cc) hsp_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    simpa only [sub_zero, abs_one, mul_one] using hint
  have hbd : HasBoundedSpatialDerivs n T s I :=
    (hasBoundedSpatialDerivs_iff _).mpr ⟨fun t ht ↦
      (param_integral_contDiff_and_eq hw_cont hF hu hv hball ht).1, B, hpt⟩
  exact ⟨hbd, spatialNorm_le hB_nn hpt⟩

private lemma hasBoundedJointDerivsOnBall_mono {n m s : ℕ} {R M : ℝ} {F : Euc n → Euc m → ℝ}
    (hF : HasBoundedJointDerivsOnBall n m (s + 1) R M F) :
    HasBoundedJointDerivsOnBall n m s R M F := by
  obtain ⟨hM0, hcd, hbd⟩ := (hasBoundedJointDerivsOnBall_iff n m (s + 1) R M F).mp hF
  exact (hasBoundedJointDerivsOnBall_iff n m s R M F).mpr
    ⟨hM0, hcd.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr (Nat.le_succ s)),
      fun α β hdeg ↦ hbd α β (hdeg.trans (Nat.le_succ s))⟩

/-- `C^{s, σ}` Hölder bound for parametric integrals `∫_0^1 w_r(r) F(x, u + r v) dr` with
`|w_r| ≤ 1`. -/
theorem spatialHolderNorm_param_integral_le (n m s : ℕ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ (T R M : ℝ) {w_r : ℝ → ℝ} {F : Euc n → Euc m → ℝ} {u v : Euc n → ℝ → Euc m},
      ContinuousOn w_r (Set.Icc 0 1) →
      (∀ r ∈ Set.Icc (0 : ℝ) 1, |w_r r| ≤ 1) →
      HasBoundedJointDerivsOnBall n m (s + 1) R M F →
      HasFiniteSpatialHolder n T s σ u →
      HasFiniteSpatialHolder n T s σ v →
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖u x t + r • v x t‖ ≤ R) →
      HasFiniteSpatialHolder n T s σ
          (fun x t ↦ ∫ r in (0 : ℝ)..1, w_r r * F x (u x t + r • v x t)) ∧
        spatialHolderNorm n T s σ
            (fun x t ↦ ∫ r in (0 : ℝ)..1, w_r r * F x (u x t + r • v x t)) ≤
          C * M * (1 + spatialHolderNorm n T 0 σ u + spatialHolderNorm n T 0 σ v) ^ s *
            (1 + spatialHolderNorm n T s σ u + spatialHolderNorm n T s σ v) := by
  obtain ⟨C₁, hC₁, hsn_p⟩ := spatialNorm_param_integral_le n m s
  obtain ⟨C₂, hC₂, hhc_p⟩ := spatialHolderNorm_comp_le n m s hσ0 hσ1
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun T R M {w_r F u v} hw_cont hw_bd hF hu hv hball ↦ ?_⟩
  have hF_s := hasBoundedJointDerivsOnBall_mono hF
  have hF_M0 := ((hasBoundedJointDerivsOnBall_iff n m s R M F).mp hF_s).1
  obtain ⟨hbd_I, hsn_I⟩ := hsn_p T R M hw_cont hw_bd hF_s hu.bounded hv.bounded hball
  let S : ℝ := C₁ * M * (1 + spatialHolderNorm n T 0 σ u + spatialHolderNorm n T 0 σ v) ^ s *
    (1 + spatialHolderNorm n T s σ u + spatialHolderNorm n T s σ v)
  let H : ℝ := C₂ * M * (1 + spatialHolderNorm n T 0 σ u + spatialHolderNorm n T 0 σ v) ^ s *
    (1 + spatialHolderNorm n T s σ u + spatialHolderNorm n T s σ v)
  have hS_nn : 0 ≤ S := by
    dsimp only [S]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC₁.le hF_M0) (pow_nonneg
      (add_nonneg (add_nonneg zero_le_one (spatialHolderNorm_nonneg _ _ _ _ _))
        (spatialHolderNorm_nonneg _ _ _ _ _)) _))
      (add_nonneg (add_nonneg zero_le_one (spatialHolderNorm_nonneg _ _ _ _ _))
        (spatialHolderNorm_nonneg _ _ _ _ _))
  have hH_nn : 0 ≤ H := by
    dsimp only [H]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC₂.le hF_M0) (pow_nonneg
      (add_nonneg (add_nonneg zero_le_one (spatialHolderNorm_nonneg _ _ _ _ _))
        (spatialHolderNorm_nonneg _ _ _ _ _)) _))
      (add_nonneg (add_nonneg zero_le_one (spatialHolderNorm_nonneg _ _ _ _ _))
        (spatialHolderNorm_nonneg _ _ _ _ _))
  have hS_le : spatialNorm n T s
      (fun x t ↦ ∫ r in (0 : ℝ)..1, w_r r * F x (u x t + r • v x t)) ≤ S := by
    refine hsn_I.trans ?_
    dsimp only [S]
    refine mul_le_mul ?_ ?_
      (add_nonneg (add_nonneg zero_le_one (spatialNorm_nonneg _ _ _ _))
        (spatialNorm_nonneg _ _ _ _))
      (mul_nonneg (mul_nonneg hC₁.le hF_M0)
        (pow_nonneg (add_nonneg (add_nonneg zero_le_one
          (spatialHolderNorm_nonneg _ _ _ _ _)) (spatialHolderNorm_nonneg _ _ _ _ _)) _))
    · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₁.le hF_M0)
      exact pow_le_pow_left₀
        (add_nonneg (add_nonneg zero_le_one (spatialNorm_nonneg _ _ _ _))
          (spatialNorm_nonneg _ _ _ _))
        (by linarith [spatialNorm_le_spatialHolderNorm n T 0 σ u,
          spatialNorm_le_spatialHolderNorm n T 0 σ v]) s
    · linarith [spatialNorm_le_spatialHolderNorm n T s σ u,
        spatialNorm_le_spatialHolderNorm n T s σ v]
  have hH_le : σ ≠ 0 → ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x y : Euc n, ∀ t ∈ Set.Icc 0 T,
      x ≠ y → ‖x - y‖ ≤ 1 →
        ‖spatialPartial α (fun x t ↦ ∫ r in (0 : ℝ)..1, w_r r * F x (u x t + r • v x t)) x t -
          spatialPartial α (fun x t ↦ ∫ r in (0 : ℝ)..1, w_r r * F x (u x t + r • v x t)) y t‖ ≤
            H * ‖x - y‖ ^ σ := by
    intro hσ α hα x y t ht _ hle
    have hσ_pos : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm hσ)
    have hpeq := (param_integral_contDiff_and_eq hw_cont hF_s hu.bounded hv.bounded hball ht).2 α hα
    rw [hpeq x, hpeq y]
    have hint : ∀ z : Euc n, IntervalIntegrable
        (fun r ↦ w_r r * spatialPartial α (fun y' τ ↦ F y' (u y' τ + r • v y' τ)) z t)
        volume 0 1 := fun z ↦ by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      have hc := (continuousOn_param_partial hF_s hu.bounded hv.bounded ht hα).comp
        (continuousOn_id.prodMk (continuousOn_const (c := z))) (fun r hr ↦ ⟨hr, trivial⟩)
      have hc' : ContinuousOn
          (fun r ↦ w_r r * spatialPartial α (fun y' τ ↦ F y' (u y' τ + r • v y' τ)) z t)
          (Set.Icc 0 1) :=
        hw_cont.mul (hc.congr fun r _ ↦ by
          dsimp only [Function.comp_def, id_eq]; rw [spatialPartial_def])
      exact hc'.integrableOn_Icc
    rw [← intervalIntegral.integral_sub (hint x) (hint y)]
    have hcongr_sub :
        (∫ r in (0 : ℝ)..1,
          w_r r * spatialPartial α (fun y' τ ↦ F y' (u y' τ + r • v y' τ)) x t -
          w_r r * spatialPartial α (fun y' τ ↦ F y' (u y' τ + r • v y' τ)) y t) =
        ∫ r in (0 : ℝ)..1, w_r r *
          (spatialPartial α (fun y' τ ↦ F y' (u y' τ + r • v y' τ)) x t -
           spatialPartial α (fun y' τ ↦ F y' (u y' τ + r • v y' τ)) y t) :=
      intervalIntegral.integral_congr fun r _ ↦ by ring
    rw [hcongr_sub]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := H * ‖x - y‖ ^ σ)
      (a := (0 : ℝ)) (b := (1 : ℝ)) fun r hr ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hr
        have hr_cc := Set.Ioc_subset_Icc_self hr
        let u_r : Euc n → ℝ → Euc m := fun y' τ ↦ u y' τ + r • v y' τ
        have hu_r : HasFiniteSpatialHolder n T s σ u_r := hu.add (hv.const_smul r)
        have hcr := hhc_p T R M F u_r hF hu_r (hball r hr_cc)
        have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨by linarith [hr_cc.1], hr_cc.2⟩
        have hsh_le : ∀ k : ℕ, k ≤ s →
            spatialHolderNorm n T k σ u_r ≤
              spatialHolderNorm n T k σ u + spatialHolderNorm n T k σ v := fun k hk ↦ by
          have h1 := spatialHolderNorm_add_le (hu.mono hk) ((hv.mono hk).const_smul r)
          have h2 := spatialHolderNorm_smul_le_const r (hv.mono hk)
          have h3 := mul_le_mul_of_nonneg_right hr_abs (spatialHolderNorm_nonneg n T k σ v)
          rw [one_mul] at h3
          exact h1.trans (add_le_add le_rfl (h2.trans h3))
        have hcr_H : spatialHolderNorm n T s σ (fun y' τ ↦ F y' (u_r y' τ)) ≤ H := by
          refine hcr.2.trans ?_
          dsimp only [H]
          refine mul_le_mul ?_ ?_
            (add_nonneg zero_le_one (spatialHolderNorm_nonneg _ _ _ _ _))
            (mul_nonneg (mul_nonneg hC₂.le hF_M0)
              (pow_nonneg (add_nonneg (add_nonneg zero_le_one
                (spatialHolderNorm_nonneg _ _ _ _ _))
                (spatialHolderNorm_nonneg _ _ _ _ _)) _))
          · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₂.le hF_M0)
            exact pow_le_pow_left₀
              (add_nonneg zero_le_one (spatialHolderNorm_nonneg _ _ _ _ _))
              (by linarith [hsh_le 0 (Nat.zero_le s)]) s
          · linarith [hsh_le s le_rfl]
        have hsub := norm_partial_sub_le_of_pos hcr.1 hσ_pos hα ht hle
        rw [Real.norm_eq_abs, abs_mul]
        calc |w_r r| * |spatialPartial α (fun y' τ ↦ F y' (u_r y' τ)) x t -
                spatialPartial α (fun y' τ ↦ F y' (u_r y' τ)) y t|
            ≤ 1 * (H * ‖x - y‖ ^ σ) := mul_le_mul (hw_bd r hr_cc)
                (hsub.trans (mul_le_mul_of_nonneg_right hcr_H
                  (Real.rpow_nonneg (norm_nonneg _) σ)))
                (abs_nonneg _) zero_le_one
          _ = H * ‖x - y‖ ^ σ := one_mul _
    simpa only [sub_zero, abs_one, mul_one] using hnorm
  have hfin := spatialHolderNorm_le_of_bounds hS_nn hH_nn hbd_I hS_le hH_le
  exact ⟨hfin.1, hfin.2.trans_eq (by dsimp only [S, H]; ring)⟩

/-! ### Generic Algebraic, Continuity, and Finset-Sum Spatial Helpers -/

/-- The `i`-th coordinate projection on `Euc n` has operator norm at most `1`. -/
theorem norm_proj_le_one' (n : ℕ) (i : Fin n) :
    ‖(EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [PiLp.proj_apply, one_mul]
  exact PiLp.norm_apply_le v i

/-- Positivity helper `0 ≤ 1 + a + b` when `0 ≤ a` and `0 ≤ b`. -/
theorem one_add_two_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ 1 + a + b := by linarith

/-- Continuity of `r ↦ 1 - r` on `[0, 1]`. -/
theorem unit_one_sub_contOn : ContinuousOn (fun r : ℝ ↦ 1 - r) (Set.Icc 0 1) :=
  (continuous_const.sub continuous_id).continuousOn

/-- Pointwise bound `|1 - r| ≤ 1` for `r ∈ [0, 1]`. -/
theorem unit_one_sub_abs_le : ∀ r ∈ Set.Icc (0 : ℝ) 1, |1 - r| ≤ 1 := fun r hr ↦
  abs_le.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩

/-- Zero-order Hölder bound on `spatialGradVec w` in terms of `|w|_2`. -/
theorem spatialHolderNorm_gradVec_zero_le {n s : ℕ} {T σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    {w : Euc n → ℝ → ℝ} (hw : HasBoundedSpatialDerivs n T (s + 1) w) (hs : 1 ≤ s) :
    spatialHolderNorm n T 0 σ (spatialGradVec w) ≤
      (1 + (n : ℝ)) * (n : ℝ) * spatialNorm n T 2 w :=
  ((spatialHolderNorm_le_of_bounded_succ (hw.mono (by omega : 2 ≤ s + 1)).spatialGradVec hσ0
    hσ1.le).trans (mul_le_mul_of_nonneg_left (spatialNorm_spatialGradVec_le
      (hw.mono (by omega : 2 ≤ s + 1))) (by positivity))).trans_eq (by ring)

/-- Upgrade `HasBoundedSpatialDerivs n T 0 w` with joint continuity to order-`0` `C_b^0`. -/
theorem hasContBoundedSpatialDerivs_zero_of_cont {n : ℕ} {T : ℝ} {w : Euc n → ℝ → ℝ}
    (hw : HasBoundedSpatialDerivs n T 0 w)
    (hc : ContinuousOn (Function.uncurry w) (Set.univ ×ˢ Set.Icc 0 T)) :
    HasContBoundedSpatialDerivs n T 0 w := by
  refine (hasContBoundedSpatialDerivs_iff _).mpr ⟨hw, fun α hα ↦ ?_⟩
  have hα0 := multiIndex_eq_zero_of_degree_eq_zero
    (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hα))
  subst hα0
  exact hc.congr fun ⟨_, _⟩ _ ↦ by
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, spatialPartial_zero]

/-- Any classical parabolic solution satisfies `HasContBoundedSpatialDerivs n T 0 u`. -/
theorem hasContBoundedSpatialDerivs_of_classical {n : ℕ} {T : ℝ} {u : Euc n → ℝ → ℝ}
    (hu : IsClassicalParabolicSol n T u) : HasContBoundedSpatialDerivs n T 0 u :=
  hasContBoundedSpatialDerivs_zero_of_cont (hu.spatial_bd.mono (Nat.zero_le 2)) hu.cont

/-- Spatial `C_b^m` regularity and norm bound for a finite sum. -/
theorem hasBoundedSpatialDerivs_finset_sum {ι : Type*} (S : Finset ι) {n m : ℕ} {T : ℝ}
    (f : ι → Euc n → ℝ → ℝ) (hf : ∀ a ∈ S, HasBoundedSpatialDerivs n T m (f a))
    (B : ℝ) (_hB : 0 ≤ B) (hbd : ∀ a ∈ S, spatialNorm n T m (f a) ≤ B) :
    HasBoundedSpatialDerivs n T m (fun x t ↦ ∑ a ∈ S, f a x t) ∧
      spatialNorm n T m (fun x t ↦ ∑ a ∈ S, f a x t) ≤ (S.card : ℝ) * B := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨HasBoundedSpatialDerivs.zero_fun n T m, by
      simpa using spatialNorm_smul_le (0 : ℝ) (HasBoundedSpatialDerivs.zero_fun n T m (F := ℝ))⟩
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_bd, hs_norm⟩ := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ hbd b (Finset.mem_insert_of_mem hb))
    have hadd_norm : spatialNorm n T m (fun x t ↦ f a x t + ∑ b ∈ s, f b x t) ≤
        ((insert a s).card : ℝ) * B := by
      refine (spatialNorm_add_le hfa hs_bd).trans ?_
      rw [Finset.card_insert_of_notMem ha, Nat.cast_succ]
      linarith [hbd a (Finset.mem_insert_self a s), hs_norm]
    have hcongr : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
        f a x t + ∑ b ∈ s, f b x t = ∑ b ∈ insert a s, f b x t := fun x t _ ↦
      (Finset.sum_insert (f := fun b ↦ f b x t) ha).symm
    exact ⟨(hfa.add hs_bd).congr hcongr, (spatialNorm_congr hcongr).symm.trans_le hadd_norm⟩

/-- Spatial `C^{s, σ}` Hölder regularity and norm bound for a finite sum. -/
theorem hasFiniteSpatialHolder_finset_sum {ι : Type*} (S : Finset ι) {n s : ℕ} {T σ : ℝ}
    (f : ι → Euc n → ℝ → ℝ) (hf : ∀ a ∈ S, HasFiniteSpatialHolder n T s σ (f a))
    (B : ℝ) (_hB : 0 ≤ B) (hbd : ∀ a ∈ S, spatialHolderNorm n T s σ (f a) ≤ B) :
    HasFiniteSpatialHolder n T s σ (fun x t ↦ ∑ a ∈ S, f a x t) ∧
      spatialHolderNorm n T s σ (fun x t ↦ ∑ a ∈ S, f a x t) ≤ (S.card : ℝ) * B := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    have h0_fin : HasFiniteSpatialHolder n T s σ (fun _ _ ↦ (0 : ℝ)) :=
      (hasFiniteSpatialHolder_iff _).mpr ⟨HasBoundedSpatialDerivs.zero_fun n T s, fun _ ↦ ⟨0,
        fun α _ x y _ _ _ _ ↦ by
          simp only [spatialPartial_def]
          change ‖α.partialDerivAlpha (0 : Euc n → ℝ) x - α.partialDerivAlpha 0 y‖ ≤ _
          simp only [MultiIndex.partialDerivAlpha_zero_fun, sub_self, norm_zero]
          positivity⟩⟩
    exact ⟨h0_fin, by simpa using spatialHolderNorm_smul_le_const (0 : ℝ) h0_fin⟩
  | @insert a t ha ih =>
    have hfa := hf a (Finset.mem_insert_self a t)
    obtain ⟨ht_bd, ht_norm⟩ := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ hbd b (Finset.mem_insert_of_mem hb))
    have hadd_norm : spatialHolderNorm n T s σ (fun x τ ↦ f a x τ + ∑ b ∈ t, f b x τ) ≤
        ((insert a t).card : ℝ) * B := by
      refine (spatialHolderNorm_add_le hfa ht_bd).trans ?_
      rw [Finset.card_insert_of_notMem ha, Nat.cast_succ]
      linarith [hbd a (Finset.mem_insert_self a t), ht_norm]
    have hcongr : ∀ x : Euc n, ∀ τ ∈ Set.Icc 0 T,
        f a x τ + ∑ b ∈ t, f b x τ = ∑ b ∈ insert a t, f b x τ := fun x τ _ ↦
      (Finset.sum_insert (f := fun b ↦ f b x τ) ha).symm
    exact ⟨(hfa.add ht_bd).congr hcongr, (spatialHolderNorm_congr hcongr).symm.trans_le hadd_norm⟩

/-- Continuity of a finite sum of continuous real-valued functions. -/
theorem continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (S : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun x ↦ Finset.sum_insert (f := fun i ↦ f i x) ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

end

end

end Papers.arxiv_2611_15678
