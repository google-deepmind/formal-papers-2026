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

public import Papers.arxiv_2611_15678.NashMoserParams

/-!
# Nash--Moser Iteration, High-Norm Bootstrap, and Residual Decay (`Section 6`)

This module constructs the Nash--Moser iteration sequence for Theorem 6.1
(`GGKTZ_revised.tex:2100-2300`)
and establishes the supporting Step 2 drift and correction bounds:
- `InitGuessSmooth` and `.R0_reg_and_uniform_bound`: regularity and `ε`-uniform initial residual
  bounds for `u⁰`;
- `hamGradP_sub_spatialNorm_zero_le`: sharp `C⁰` gradient difference estimate for `D_p H`;
- `NMState`, `nmStep`, `nmStateSeq`, `nmSeq`, `nmCorr`, `nmRes`, and `nm_iterates_unique`:
  existence, `C_b^{m+4}` / `C^{m+3, σ}` propagation, and uniqueness of Newton iterates;
- `nm_drift_bounds` and `nm_corr_step_bounds`: Step 2 `C^s` / `C^{s, σ}` drift and correction
  estimates with constants independent of `ε`, `θ`, and iteration index.
-/

namespace Papers.arxiv_2611_15678

open Filter Finset InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Topology

public section

noncomputable section

/-! ### Generic Finite-Sum Norm Helpers and Threshold Construction -/

/-- Uniform bound on a finite sum in `spatialNorm`. -/
theorem spatialNorm_finset_sum_le {ι : Type*} (S : Finset ι) {n m : ℕ} {T : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ι → Euc n → ℝ → F)
    (hf : ∀ a ∈ S, HasBoundedSpatialDerivs n T m (f a)) :
    HasBoundedSpatialDerivs n T m (fun x t ↦ ∑ a ∈ S, f a x t) ∧
      spatialNorm n T m (fun x t ↦ ∑ a ∈ S, f a x t) ≤
        ∑ a ∈ S, spatialNorm n T m (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨HasBoundedSpatialDerivs.zero_fun n T m, by
      simpa using spatialNorm_smul_le (0 : ℝ) (HasBoundedSpatialDerivs.zero_fun n T m (F := F))⟩
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_bd, hs_norm⟩ := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    have hcongr : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
        f a x t + ∑ b ∈ s, f b x t = ∑ b ∈ insert a s, f b x t := fun x t _ ↦
      (Finset.sum_insert (f := fun b ↦ f b x t) ha).symm
    have hadd := (spatialNorm_add_le hfa hs_bd).trans (add_le_add_right hs_norm _)
    rw [Finset.sum_insert ha]
    exact ⟨(hfa.add hs_bd).congr hcongr, (spatialNorm_congr hcongr).symm.trans_le hadd⟩

/-- Non-uniform finset sum bound in `spatialHolderNorm`. -/
theorem spatialHolderNorm_finset_sum_le {ι : Type*} (S : Finset ι) {n s : ℕ} {T σ : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ι → Euc n → ℝ → F)
    (hf : ∀ a ∈ S, HasFiniteSpatialHolder n T s σ (f a)) :
    HasFiniteSpatialHolder n T s σ (fun x t ↦ ∑ a ∈ S, f a x t) ∧
      spatialHolderNorm n T s σ (fun x t ↦ ∑ a ∈ S, f a x t) ≤
        ∑ a ∈ S, spatialHolderNorm n T s σ (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0_fin : HasFiniteSpatialHolder n T s σ (fun _ _ ↦ (0 : F)) :=
      (hasFiniteSpatialHolder_iff _).mpr ⟨HasBoundedSpatialDerivs.zero_fun n T s, fun _ ↦ ⟨0,
        fun α _ x y _ _ _ _ ↦ by
          simp only [spatialPartial_def]
          change ‖α.partialDerivAlpha (0 : Euc n → F) x - α.partialDerivAlpha 0 y‖ ≤ _
          simp only [MultiIndex.partialDerivAlpha_zero_fun, sub_self, norm_zero]; positivity⟩⟩
    exact ⟨h0_fin, by simpa using spatialHolderNorm_smul_le_const (0 : ℝ) h0_fin⟩
  | @insert a t ha ih =>
    have hfa := hf a (Finset.mem_insert_self a t)
    obtain ⟨ht_bd, ht_norm⟩ := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    have hcongr : ∀ x : Euc n, ∀ τ ∈ Set.Icc 0 T,
        f a x τ + ∑ b ∈ t, f b x τ = ∑ b ∈ insert a t, f b x τ := fun x τ _ ↦
      (Finset.sum_insert (f := fun b ↦ f b x τ) ha).symm
    have hadd := (spatialHolderNorm_add_le hfa ht_bd).trans (add_le_add_right ht_norm _)
    rw [Finset.sum_insert ha]
    exact ⟨(hfa.add ht_bd).congr hcongr, (spatialHolderNorm_congr hcongr).symm.trans_le hadd⟩

/-- Construct a scale threshold `Θ ≥ 2` such that `C * θ ^ (-α) ≤ 1` for all `θ ≥ Θ`. -/
theorem exists_rpow_neg_mul_le_one {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    ∃ Θ : ℝ, 2 ≤ Θ ∧ ∀ {θ : ℝ}, Θ ≤ θ → C * θ ^ (-α) ≤ 1 := by
  let Θ : ℝ := max 2 (C ^ (1 / α))
  have hΘ2 : 2 ≤ Θ := le_max_left _ _
  have hΘ_c : C ^ (1 / α) ≤ Θ := le_max_right _ _
  have hΘ_pos : 0 < Θ := by linarith
  refine ⟨Θ, hΘ2, fun {θ} hθ ↦ ?_⟩
  have hθ_pos : 0 < θ := by linarith
  have hC_pow : C ≤ θ ^ α := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) (hΘ_c.trans hθ) hα.le
    rw [← Real.rpow_mul hC.le, one_div_mul_cancel hα.ne', Real.rpow_one] at hpow
    exact hpow
  rw [Real.rpow_neg hθ_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hθ_pos α)]
  exact hC_pow

/-! ### Initial Guess Regularity and `ε`-Uniform Initial Residual Bound -/

/-! ### Isotropic Space--Time Class `C_b^k(\overline Q_T)` (`GGKTZ_revised.tex:1068-1071`) -/

/-- Iterated time derivative `∂_t^j u` on `[0, T]`. -/
@[expose] def iterTimeDeriv {n : ℕ} (T : ℝ) : ℕ → (Euc n → ℝ → ℝ) → Euc n → ℝ → ℝ
  | 0, u => u
  | j + 1, u => timeDeriv T (iterTimeDeriv T j u)

@[simp]
theorem iterTimeDeriv_zero {n : ℕ} (T : ℝ) (u : Euc n → ℝ → ℝ) : iterTimeDeriv T 0 u = u := rfl

@[simp]
theorem iterTimeDeriv_one {n : ℕ} (T : ℝ) (u : Euc n → ℝ → ℝ) :
    iterTimeDeriv T 1 u = timeDeriv T u := rfl

/-- Isotropic space--time class `C_b^k(\overline Q_T)` (`GGKTZ_revised.tex:1068-1071`):
all mixed derivatives `D_x^β ∂_t^j u` with `|β| + j ≤ k` exist on `\overline Q_T`, are bounded,
and are jointly continuous on `ℝⁿ × [0, T]`. -/
structure IsotropicCb (n : ℕ) (T : ℝ) (k : ℕ) (u : Euc n → ℝ → ℝ) : Prop where
  spatial_cb : ∀ j ≤ k, HasContBoundedSpatialDerivs n T (k - j) (iterTimeDeriv T j u)
  diff_time : ∀ j < k, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt (iterTimeDeriv T j u x) (iterTimeDeriv T (j + 1) u x t) (Set.Icc 0 T) t

/-- Regularity assumptions on the initial guess `u0` and initial data `g` (`GGKTZ_revised.tex:1065`,
corresponding to `u⁰ ∈ C_b^{m+6}` with time derivative in `C_b^{m+4}` and `u⁰(·, 0) = g`). -/
structure InitGuessSmooth (n m : ℕ) (T : ℝ) (g : Euc n → ℝ) (u0 : Euc n → ℝ → ℝ) : Prop where
  spatial_cb : HasContBoundedSpatialDerivs n T (m + 6) u0
  diff_time : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt (u0 x) (timeDeriv T u0 x t) (Set.Icc 0 T) t
  timeDeriv_cb : HasContBoundedSpatialDerivs n T (m + 4) (timeDeriv T u0)
  init_eq : ∀ x : Euc n, u0 x 0 = g x

/-- Every function in the isotropic class `C_b^{m+6}(\overline Q_T)` matching `g` at `t = 0`
satisfies `InitGuessSmooth n m T g u0`. -/
theorem IsotropicCb.toInitGuessSmooth {n m : ℕ} {T : ℝ} {g : Euc n → ℝ} {u0 : Euc n → ℝ → ℝ}
    (hiso : IsotropicCb n T (m + 6) u0) (hinit : ∀ x : Euc n, u0 x 0 = g x) :
    InitGuessSmooth n m T g u0 where
  spatial_cb := by simpa using hiso.spatial_cb 0 (Nat.zero_le _)
  diff_time := hiso.diff_time 0 (by omega)
  timeDeriv_cb := (hiso.spatial_cb 1 (by omega)).mono (by omega)
  init_eq := hinit

/-- Every time-independent function in `C_b^k` belongs to `IsotropicCb n T k`. -/
theorem HasContBoundedSpatialDerivs.toIsotropicCb_of_time_indep {n k : ℕ} {T : ℝ} (hT : 0 < T)
    {g : Euc n → ℝ} (hg : HasContBoundedSpatialDerivs n T k (fun x _ ↦ g x)) :
    IsotropicCb n T k (fun x _ ↦ g x) := by
  have htd_zero : ∀ j : ℕ, 1 ≤ j → ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      iterTimeDeriv T j (fun y _ ↦ g y) x t = 0 := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      intro x t ht
      cases j with
      | zero =>
        exact timeDeriv_eq_of_hasDerivWithinAt hT ht (hasDerivWithinAt_const t (Set.Icc 0 T) (g x))
      | succ j' =>
        have hconst : EqOn (iterTimeDeriv T (j' + 1) (fun y _ ↦ g y) x) (fun _ ↦ 0) (Set.Icc 0 T) :=
          fun s hs ↦ ih (by omega) x s hs
        exact timeDeriv_eq_of_hasDerivWithinAt hT ht
          ((hasDerivWithinAt_const t (Set.Icc 0 T) (0 : ℝ)).congr hconst (hconst ht))
  refine ⟨fun j _ ↦ ?_, fun j _ x t ht ↦ ?_⟩
  · cases j with
    | zero => simpa using hg
    | succ j' =>
      exact (HasContBoundedSpatialDerivs.zero_fun n T (k - (j' + 1))).congr
        fun x s hs ↦ (htd_zero (j' + 1) (by omega) x s hs).symm
  · cases j with
    | zero =>
      rw [iterTimeDeriv_zero, iterTimeDeriv_one,
        timeDeriv_eq_of_hasDerivWithinAt hT ht (hasDerivWithinAt_const t (Set.Icc 0 T) (g x))]
      exact hasDerivWithinAt_const t (Set.Icc 0 T) (g x)
    | succ j' =>
      have hconst : EqOn (iterTimeDeriv T (j' + 1) (fun y _ ↦ g y) x) (fun _ ↦ 0) (Set.Icc 0 T) :=
        fun s hs ↦ htd_zero (j' + 1) (by omega) x s hs
      rw [htd_zero (j' + 2) (by omega) x t ht]
      exact (hasDerivWithinAt_const t (Set.Icc 0 T) (0 : ℝ)).congr hconst (hconst ht)

/-- Extract classical parabolic regularity from `InitGuessSmooth`. -/
theorem InitGuessSmooth.classical {n m : ℕ} {T : ℝ} {g : Euc n → ℝ} {u0 : Euc n → ℝ → ℝ}
    (hu0 : InitGuessSmooth n m T g u0) : IsClassicalParabolicSol n T u0 where
  cont := hu0.spatial_cb.cont_zero
  spatial_bd := hu0.spatial_cb.bounded.mono (by omega)
  diff_time x t ht := hu0.diff_time x t (Set.Ioc_subset_Icc_self ht)

private lemma hasBoundedSpatialDerivs_slice_zero {n k : ℕ} {T : ℝ} (hT : 0 < T)
    {u : Euc n → ℝ → ℝ} (hu : HasBoundedSpatialDerivs n T k u) {g : Euc n → ℝ}
    (hg : ∀ x : Euc n, u x 0 = g x) :
    HasBoundedSpatialDerivs n T k (fun x _ ↦ g x) := by
  have hgeq : (fun y ↦ g y) = fun y ↦ u y 0 := funext fun y ↦ (hg y).symm
  refine (hasBoundedSpatialDerivs_iff (fun x _ ↦ g x)).mpr ⟨fun _ _ ↦ ?_,
    ⟨spatialNorm n T k u, fun α hα x _ _ ↦ ?_⟩⟩
  · rw [hgeq]
    exact bd_contDiff_ns hu ⟨le_rfl, hT.le⟩
  · rw [spatialPartial_def, hgeq, ← spatialPartial_def]
    exact norm_spatialPartial_le hu hα x ⟨le_rfl, hT.le⟩

/-- Initial datum `g` inherits `HasContBoundedSpatialDerivs n T (m + 6)` from `InitGuessSmooth`. -/
theorem InitGuessSmooth.g_cb {n m : ℕ} {T : ℝ} (hT : 0 < T) {g : Euc n → ℝ}
    {u0 : Euc n → ℝ → ℝ} (hu0 : InitGuessSmooth n m T g u0) :
    HasContBoundedSpatialDerivs n T (m + 6) (fun x _ ↦ g x) :=
  HasContBoundedSpatialDerivs.of_time_indep hT
    (hasBoundedSpatialDerivs_slice_zero hT hu0.spatial_cb.bounded hu0.init_eq)

/-- Initial guess `u0` satisfies `HasFiniteSpatialHolder n T (m + 4) σ`. -/
theorem InitGuessSmooth.u0_holder {n m : ℕ} {T σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    {g : Euc n → ℝ} {u0 : Euc n → ℝ → ℝ} (hu0 : InitGuessSmooth n m T g u0) :
    HasFiniteSpatialHolder n T (m + 4) σ u0 :=
  HasFiniteSpatialHolder.of_bounded_succ (hu0.spatial_cb.bounded.mono (by omega : m + 5 ≤ m + 6))
    hσ0 hσ1.le

/-- Initial datum `g` satisfies `HasFiniteSpatialHolder n T (m + 4) σ`. -/
theorem InitGuessSmooth.g_holder {n m : ℕ} {T σ : ℝ} (hT : 0 < T) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    {g : Euc n → ℝ} {u0 : Euc n → ℝ → ℝ} (hu0 : InitGuessSmooth n m T g u0) :
    HasFiniteSpatialHolder n T (m + 4) σ (fun x _ ↦ g x) :=
  HasFiniteSpatialHolder.of_bounded_succ
    ((hu0.g_cb hT).bounded.mono (by omega : m + 5 ≤ m + 6)) hσ0 hσ1.le

/-- `ε`-uniform initial residual regularity and `C^{m+3, σ}` bound
(`GGKTZ_revised.tex:2118-2120`). -/
theorem InitGuessSmooth.R0_reg_and_uniform_bound {n m : ℕ} {T σ : ℝ} (_hT : 0 < T) (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) {H : Euc n → Euc n → ℝ} (hH : HamLocalSmooth n (m + 6) H) {g : Euc n → ℝ}
    {u0 : Euc n → ℝ → ℝ} (hu0 : InitGuessSmooth n m T g u0) :
    ∃ M_R0 : ℝ, 0 ≤ M_R0 ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      HasContBoundedSpatialDerivs n T (m + 4) (viscousResidual T ε H u0) ∧
        HasFiniteSpatialHolder n T (m + 3) σ (viscousResidual T ε H u0) ∧
        spatialHolderNorm n T (m + 3) σ (viscousResidual T ε H u0) ≤ M_R0 := by
  let R0 : ℝ := (n : ℝ) * spatialNorm n T 1 u0 + 1
  have hR0_nn : 0 ≤ R0 :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg _ _ _ _)) zero_le_one
  obtain ⟨M_H0, hM_H0⟩ := hH R0 hR0_nn
  have hDu0_cb : HasContBoundedSpatialDerivs n T (m + 4) (spatialGradVec u0) :=
    (hu0.spatial_cb.spatialGradVec).mono (Nat.le_succ _)
  have hDu0_ball : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖spatialGradVec u0 x t‖ ≤ R0 :=
    fun x t ht ↦ by
      have h1 := (norm_le_spatialNorm
        ((hu0.spatial_cb.bounded.mono (by omega : 1 ≤ m + 6)).spatialGradVec) x ht).trans
        (spatialNorm_spatialGradVec_le (hu0.spatial_cb.bounded.mono (by omega : 1 ≤ m + 6)))
      dsimp only [R0]
      linarith
  have hH_cb : HasContBoundedSpatialDerivs n T (m + 4) (fun x t ↦ H x (spatialGradVec u0 x t)) :=
    HasContBoundedSpatialDerivs.comp_joint (m + 4) (hM_H0.mono (by omega : m + 4 ≤ m + 6))
      hDu0_cb hDu0_ball
  have hΔ_cb : HasContBoundedSpatialDerivs n T (m + 4)
      (fun x t ↦ Laplacian.laplacian (fun y ↦ u0 y t) x) :=
    hu0.spatial_cb.laplacian
  let K_R0 : ℝ := spatialNorm n T (m + 4) (timeDeriv T u0) +
    spatialNorm n T (m + 4) (fun x t ↦ H x (spatialGradVec u0 x t)) +
    spatialNorm n T (m + 4) (fun x t ↦ Laplacian.laplacian (fun y ↦ u0 y t) x)
  have hK_nn : 0 ≤ K_R0 :=
    add_nonneg (add_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _))
      (spatialNorm_nonneg _ _ _ _)
  let M_R0 : ℝ := (1 + (n : ℝ)) * K_R0
  refine ⟨M_R0, mul_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg n)) hK_nn,
    fun {ε} hε0 hε1 ↦ ?_⟩
  have hR0_cb : HasContBoundedSpatialDerivs n T (m + 4) (viscousResidual T ε H u0) :=
    ((hu0.timeDeriv_cb.add hH_cb).sub (hΔ_cb.const_smul ε)).congr fun x t _ ↦ by
      simp [viscousResidual]
  have hR0_smul : spatialNorm n T (m + 4) (fun x t ↦ ε * Laplacian.laplacian (fun y ↦ u0 y t) x) ≤
      spatialNorm n T (m + 4) (fun x t ↦ Laplacian.laplacian (fun y ↦ u0 y t) x) := by
    have hsm := spatialNorm_smul_le ε hΔ_cb.bounded
    have heps : |ε| ≤ 1 := abs_le.mpr ⟨by linarith, hε1⟩
    exact hsm.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right heps (spatialNorm_nonneg _ _ _ _))
  have hR0_m4 : spatialNorm n T (m + 4) (viscousResidual T ε H u0) ≤ K_R0 := by
    refine (spatialNorm_sub_le (hu0.timeDeriv_cb.bounded.add hH_cb.bounded)
      (hΔ_cb.bounded.const_smul ε)).trans ?_
    exact add_le_add (spatialNorm_add_le hu0.timeDeriv_cb.bounded hH_cb.bounded) hR0_smul
  have hR0_hol := HasFiniteSpatialHolder.of_bounded_succ hR0_cb.bounded hσ0 hσ1.le
  have hR0_hn : spatialHolderNorm n T (m + 3) σ (viscousResidual T ε H u0) ≤ M_R0 :=
    (spatialHolderNorm_le_of_bounded_succ hR0_cb.bounded hσ0 hσ1.le).trans
      (mul_le_mul_of_nonneg_left hR0_m4 (add_nonneg zero_le_one (Nat.cast_nonneg n)))
  exact ⟨hR0_cb, hR0_hol, hR0_hn⟩

/-! ### Sharp `C⁰` Gradient Difference Bound for `D_p H` -/

/-- `C⁰` Lipschitz difference estimate for `D_p H(x, Du) - D_p H(x, Dv)`. -/
theorem hamGradP_sub_spatialNorm_zero_le {n : ℕ} {T R M_H : ℝ} {H : Euc n → Euc n → ℝ}
    (hH : HasBoundedJointDerivsOnBall n n 2 R M_H H) {u v : Euc n → ℝ → ℝ}
    (hu : HasBoundedSpatialDerivs n T 1 u) (hv : HasBoundedSpatialDerivs n T 1 v)
    (hball : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialGradVec v x t + r • (spatialGradVec u x t - spatialGradVec v x t)‖ ≤ R) :
    HasBoundedSpatialDerivs n T 0 (fun x t ↦
        hamGradP H x (spatialGradVec u x t) - hamGradP H x (spatialGradVec v x t)) ∧
      spatialNorm n T 0 (fun x t ↦
          hamGradP H x (spatialGradVec u x t) - hamGradP H x (spatialGradVec v x t)) ≤
        (n : ℝ) ^ 3 * M_H * spatialNorm n T 1 (fun x t ↦ u x t - v x t) := by
  have hM0 := ((hasBoundedJointDerivsOnBall_iff n n 2 R M_H H).mp hH).1
  have hH_cd := ((hasBoundedJointDerivsOnBall_iff n n 2 R M_H H).mp hH).2.1
  obtain ⟨_, _, hcomp0⟩ := spatialNorm_comp_le n n 0
  have hHu := (hcomp0 T R ((n : ℝ) * M_H) (hamGradP H) (spatialGradVec u)
    (hH.hamGradP.mono (Nat.zero_le 1)) (hu.spatialGradVec.mono (Nat.zero_le 0))
    fun x t ht ↦ by simpa using hball 1 ⟨zero_le_one, le_rfl⟩ x t ht).1
  have hHv := (hcomp0 T R ((n : ℝ) * M_H) (hamGradP H) (spatialGradVec v)
    (hH.hamGradP.mono (Nat.zero_le 1)) (hv.spatialGradVec.mono (Nat.zero_le 0))
    fun x t ht ↦ by simpa using hball 0 ⟨le_rfl, zero_le_one⟩ x t ht).1
  have hbd0 := hHu.sub hHv
  have hB_nn : 0 ≤ (n : ℝ) ^ 3 * M_H * spatialNorm n T 1 (fun x t ↦ u x t - v x t) :=
    mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 3) hM0) (spatialNorm_nonneg _ _ _ _)
  refine ⟨hbd0, spatialNorm_le hB_nn fun α hα x t ht ↦ ?_⟩
  have hα0 := multiIndex_eq_zero_of_degree_eq_zero
    (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hα))
  subst hα0
  rw [spatialPartial_zero]
  set p₁ := spatialGradVec u x t
  set p₀ := spatialGradVec v x t
  set w := hamGradP H x p₁ - hamGradP H x p₀
  rcases eq_or_ne w 0 with hw0 | hw_ne
  · simp [hw0, hB_nn]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hH2 : ContDiff ℝ (2 : ℕ) (fun q ↦ H x q) := hH_cd.comp (contDiff_const.prodMk contDiff_id)
    have hsq_eq : ‖w‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n,
        (∫ r in (0 : ℝ)..1, hamHessEntry H i j x (p₀ + r • (p₁ - p₀))) *
          (p₁ - p₀).ofLp i * w.ofLp j := by
      rw [← real_inner_self_eq_norm_sq w]
      exact inner_hamGradP_sub_eq_integral hH2
    have hsq_norm : ‖w‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, M_H * ‖p₁ - p₀‖ * ‖w‖ := by
      calc ‖w‖ ^ 2 = ‖‖w‖ ^ 2‖ := (Real.norm_of_nonneg (sq_nonneg _)).symm
        _ ≤ ∑ i : Fin n, ‖∑ j : Fin n,
              (∫ r in (0 : ℝ)..1, hamHessEntry H i j x (p₀ + r • (p₁ - p₀))) *
                (p₁ - p₀).ofLp i * w.ofLp j‖ := by
            rw [hsq_eq]; exact norm_sum_le _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n,
              ‖(∫ r in (0 : ℝ)..1, hamHessEntry H i j x (p₀ + r • (p₁ - p₀))) *
                (p₁ - p₀).ofLp i * w.ofLp j‖ := Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, M_H * ‖p₁ - p₀‖ * ‖w‖ := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hint_bd : ‖∫ r in (0 : ℝ)..1, hamHessEntry H i j x (p₀ + r • (p₁ - p₀))‖ ≤
                M_H := by
              have hhess_bd := ((hasBoundedJointDerivsOnBall_iff n n 0 R M_H _).mp
                (hH.hamHessEntry i j)).2.2
              have hni := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_H) (a := 0)
                (b := 1) fun r hr ↦ by
                  rw [Set.uIoc_of_le zero_le_one] at hr
                  have hjp := hhess_bd 0 0 (by simp) x _
                    (hball r (Set.Ioc_subset_Icc_self hr) x t ht)
                  rwa [jointPartial_def, MultiIndex.partialDerivAlpha_zero,
                    MultiIndex.partialDerivAlpha_zero] at hjp
              simpa only [sub_zero, abs_one, mul_one] using hni
            have hp_le : ‖(p₁ - p₀).ofLp i‖ ≤ ‖p₁ - p₀‖ := PiLp.norm_apply_le _ i
            have hw_le : ‖w.ofLp j‖ ≤ ‖w‖ := PiLp.norm_apply_le _ j
            rw [norm_mul, norm_mul]
            exact mul_le_mul (mul_le_mul hint_bd hp_le (norm_nonneg _) hM0) hw_le (norm_nonneg _)
              (mul_nonneg hM0 (norm_nonneg _))
    have hsum_val : (∑ i : Fin n, ∑ j : Fin n, M_H * ‖p₁ - p₀‖ * ‖w‖) =
        ((n : ℝ) ^ 2 * M_H * ‖p₁ - p₀‖) * ‖w‖ := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    have hmul_w : ‖w‖ * ‖w‖ ≤ ((n : ℝ) ^ 2 * M_H * ‖p₁ - p₀‖) * ‖w‖ := by
      rw [← sq]; exact hsq_norm.trans_eq hsum_val
    have hw_le_p := le_of_mul_le_mul_right hmul_w hw_pos
    have hp_eq : p₁ - p₀ = spatialGradVec (fun y s ↦ u y s - v y s) x t :=
      (spatialGradVec_sub_pt ((bd_contDiff_ns hu ht).differentiable (by norm_num) x)
        ((bd_contDiff_ns hv ht).differentiable (by norm_num) x)).symm
    have hp_diff : ‖p₁ - p₀‖ ≤ (n : ℝ) * spatialNorm n T 1 (fun y s ↦ u y s - v y s) := by
      rw [hp_eq]
      exact (norm_le_spatialNorm (hu.sub hv).spatialGradVec x ht).trans
        (spatialNorm_spatialGradVec_le (hu.sub hv))
    calc ‖w‖ ≤ (n : ℝ) ^ 2 * M_H * ‖p₁ - p₀‖ := hw_le_p
      _ ≤ (n : ℝ) ^ 2 * M_H * ((n : ℝ) * spatialNorm n T 1 (fun y s ↦ u y s - v y s)) :=
          mul_le_mul_of_nonneg_left hp_diff (mul_nonneg (sq_nonneg _) hM0)
      _ = (n : ℝ) ^ 3 * M_H * spatialNorm n T 1 (fun y s ↦ u y s - v y s) := by ring

/-! ### Nash--Moser State Propagation and Iterate Uniqueness -/

/-- Bundled state of the Nash--Moser iteration preserving `C_b^{m+4}` (`C^{m+4, σ}`) on `u`
and `C_b^{m+3}` (`C^{m+3, σ}`) on the residual `f_ε[u]`. -/
structure NMState (n m : ℕ) (T ε σ : ℝ) (H : Euc n → Euc n → ℝ) (g : Euc n → ℝ) : Type where
  /-- Iterate scalar field `u^k`. -/
  u : Euc n → ℝ → ℝ
  classical : IsClassicalParabolicSol n T u
  td0 : ∀ x : Euc n, HasDerivWithinAt (u x) (timeDeriv T u x 0) (Set.Icc 0 T) 0
  init_eq : ∀ x : Euc n, u x 0 = g x
  u_cb : HasContBoundedSpatialDerivs n T (m + 4) u
  u_holder : HasFiniteSpatialHolder n T (m + 4) σ u
  res_cb : HasContBoundedSpatialDerivs n T (m + 3) (viscousResidual T ε H u)
  res_holder : HasFiniteSpatialHolder n T (m + 3) σ (viscousResidual T ε H u)

/-- Smoothed iterate `ũ = g + S_θ (u - g)` has `C_b^k` spatial regularity for `k ≤ m + 6`. -/
theorem smoothedIterate_cb {n m Nstar : ℕ} {T θ : ℝ} (hθ : 1 ≤ θ)
    (K : SmoothingKernel n Nstar) {g : Euc n → ℝ}
    (hg_cb : HasContBoundedSpatialDerivs n T (m + 6) (fun x _ ↦ g x)) {u : Euc n → ℝ → ℝ}
    (hu_cb0 : HasContBoundedSpatialDerivs n T 0 u) (k : ℕ) (hk : k ≤ m + 6) :
    HasContBoundedSpatialDerivs n T k (smoothedIterate K θ g u) := by
  have hug0 := hu_cb0.sub (hg_cb.mono (Nat.zero_le _))
  have hsm := HasContBoundedSpatialDerivs.of_smoothOp K hθ k hug0
  exact (hg_cb.mono hk).add hsm

/-- Linearized drift `D_p H(x, Dũ)` has `C_b^{m+4}` spatial regularity. -/
theorem nm_drift_cb {n m Nstar : ℕ} {T θ : ℝ} (hθ : 1 ≤ θ)
    (K : SmoothingKernel n Nstar) {H : Euc n → Euc n → ℝ} (hH : HamLocalSmooth n (m + 6) H)
    {g : Euc n → ℝ} (hg_cb : HasContBoundedSpatialDerivs n T (m + 6) (fun x _ ↦ g x))
    {u : Euc n → ℝ → ℝ} (hu_cb0 : HasContBoundedSpatialDerivs n T 0 u) :
    HasContBoundedSpatialDerivs n T (m + 4)
      (fun x t ↦ hamGradP H x (spatialGradVec (smoothedIterate K θ g u) x t)) := by
  let uTilde := smoothedIterate K θ g u
  have huT_cb5 : HasContBoundedSpatialDerivs n T (m + 5) uTilde :=
    smoothedIterate_cb hθ K hg_cb hu_cb0 (m + 5) (by omega)
  let R_b : ℝ := (n : ℝ) * spatialNorm n T 1 uTilde + 1
  have hRb_nn : 0 ≤ R_b :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg _ _ _ _)) zero_le_one
  obtain ⟨M_Hb, hM_Hb⟩ := hH R_b hRb_nn
  have hball : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖spatialGradVec uTilde x t‖ ≤ R_b :=
    fun x t ht ↦ by
      have h1 := (norm_le_spatialNorm
        ((huT_cb5.bounded.mono (by omega : 1 ≤ m + 5)).spatialGradVec) x ht).trans
        (spatialNorm_spatialGradVec_le (huT_cb5.bounded.mono (by omega : 1 ≤ m + 5)))
      dsimp only [R_b]
      linarith
  exact HasContBoundedSpatialDerivs.comp_joint (m + 4)
    ((hM_Hb.mono (by omega : m + 5 ≤ m + 6)).hamGradP) huT_cb5.spatialGradVec hball

private lemma nmLinSol_exists {n m Nstar : ℕ} {T ε θ σ : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hθ : 1 ≤ θ) (K : SmoothingKernel n Nstar) {H : Euc n → Euc n → ℝ}
    (hH : HamLocalSmooth n (m + 6) H) {g : Euc n → ℝ}
    (hg_cb : HasContBoundedSpatialDerivs n T (m + 6) (fun x _ ↦ g x))
    (st : NMState n m T ε σ H g) :
    ∃ h, SolvesViscousLin n T ε
      (fun x t ↦ hamGradP H x (spatialGradVec (smoothedIterate K θ g st.u) x t))
      (fun x t ↦ -smoothOp K θ (viscousResidual T ε H st.u) x t) h ∧
      HasContBoundedSpatialDerivs n T (m + 4) h := by
  have hb_cb : HasContBoundedSpatialDerivs n T (m + 4)
      (fun x t ↦ hamGradP H x (spatialGradVec (smoothedIterate K θ g st.u) x t)) :=
    nm_drift_cb hθ K hH hg_cb (st.u_cb.mono (Nat.zero_le _))
  have hf_cb : HasContBoundedSpatialDerivs n T (m + 3)
      (fun x t ↦ -smoothOp K θ (viscousResidual T ε H st.u) x t) :=
    ((HasContBoundedSpatialDerivs.of_smoothOp K hθ (m + 3)
      (st.res_cb.mono (Nat.zero_le _))).const_smul (-1 : ℝ)).congr
      fun _ _ _ ↦ by simp only [smul_eq_mul, neg_one_mul]
  exact exists_sol_viscousLin_of_spatial_Ck hT hε (by omega : 2 ≤ m + 4)
    (hb_cb.mono (by omega : m + 4 - 1 ≤ m + 4))
    (hf_cb.mono (by omega : m + 4 - 1 ≤ m + 3))

/-- One linear Newton correction `h_k` chosen canonically from
`exists_sol_viscousLin_of_spatial_Ck` at `k = m + 4`. -/
def nmLinSol {n m Nstar : ℕ} {T ε θ σ : ℝ} (hT : 0 < T) (hε : 0 < ε) (hθ : 1 ≤ θ)
    (K : SmoothingKernel n Nstar) {H : Euc n → Euc n → ℝ} (hH : HamLocalSmooth n (m + 6) H)
    {g : Euc n → ℝ} (hg_cb : HasContBoundedSpatialDerivs n T (m + 6) (fun x _ ↦ g x))
    (st : NMState n m T ε σ H g) : Euc n → ℝ → ℝ :=
  (nmLinSol_exists hT hε hθ K hH hg_cb st).choose

theorem nmLinSol_spec {n m Nstar : ℕ} {T ε θ σ : ℝ} (hT : 0 < T) (hε : 0 < ε) (hθ : 1 ≤ θ)
    (K : SmoothingKernel n Nstar) {H : Euc n → Euc n → ℝ} (hH : HamLocalSmooth n (m + 6) H)
    {g : Euc n → ℝ} (hg_cb : HasContBoundedSpatialDerivs n T (m + 6) (fun x _ ↦ g x))
    (st : NMState n m T ε σ H g) :
    SolvesViscousLin n T ε
      (fun x t ↦ hamGradP H x (spatialGradVec (smoothedIterate K θ g st.u) x t))
      (fun x t ↦ -smoothOp K θ (viscousResidual T ε H st.u) x t)
      (nmLinSol hT hε hθ K hH hg_cb st) ∧
    HasContBoundedSpatialDerivs n T (m + 4) (nmLinSol hT hε hθ K hH hg_cb st) :=
  (nmLinSol_exists hT hε hθ K hH hg_cb st).choose_spec

/-- Construct the initial `NMState` from `InitGuessSmooth`. -/
def initNMState {n m : ℕ} {T ε σ : ℝ} (hT : 0 < T) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {H : Euc n → Euc n → ℝ} (hH : HamLocalSmooth n (m + 6) H)
    {g : Euc n → ℝ} {u0 : Euc n → ℝ → ℝ} (hu0 : InitGuessSmooth n m T g u0) :
    NMState n m T ε σ H g :=
  let hr := hu0.R0_reg_and_uniform_bound hT hσ0 hσ1 hH
  let hs := hr.choose_spec.2 hε0 hε1
  { u := u0
    classical := hu0.classical
    td0 := fun x ↦ hu0.diff_time x 0 ⟨le_rfl, hT.le⟩
    init_eq := hu0.init_eq
    u_cb := hu0.spatial_cb.mono (by omega)
    u_holder := hu0.u0_holder hσ0 hσ1
    res_cb := hs.1.mono (by omega)
    res_holder := hs.2.1 }

/-- One canonical Nash--Moser state update preserving all `C_b^{m+4}` and `C^{m+3, σ}`
regularity invariants. -/
def nmStep {n m Nstar : ℕ} (hm : 1 ≤ m) {T ε θ σ : ℝ} (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hθ : 1 ≤ θ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (K : SmoothingKernel n Nstar)
    {H : Euc n → Euc n → ℝ} (hH : HamLocalSmooth n (m + 6) H) {g : Euc n → ℝ}
    (hg_cb : HasContBoundedSpatialDerivs n T (m + 6) (fun x _ ↦ g x))
    (hg_holder : HasFiniteSpatialHolder n T (m + 4) σ (fun x _ ↦ g x))
    (st : NMState n m T ε σ H g) : NMState n m T ε σ H g :=
  let uTilde := smoothedIterate K θ g st.u
  let b := fun x t ↦ hamGradP H x (spatialGradVec uTilde x t)
  let f := fun x t ↦ -smoothOp K θ (viscousResidual T ε H st.u) x t
  let h := nmLinSol hT hε hθ K hH hg_cb st
  have hspec := nmLinSol_spec hT hε hθ K hH hg_cb st
  have hh_sol : SolvesViscousLin n T ε b f h := hspec.1
  have hh_cb : HasContBoundedSpatialDerivs n T (m + 4) h := hspec.2
  have hb_cb : HasContBoundedSpatialDerivs n T (m + 4) b :=
    nm_drift_cb hθ K hH hg_cb (st.u_cb.mono (Nat.zero_le _))
  have hf_cb : HasContBoundedSpatialDerivs n T (m + 3) f :=
    ((HasContBoundedSpatialDerivs.of_smoothOp K hθ (m + 3)
      (st.res_cb.mono (Nat.zero_le _))).const_smul (-1 : ℝ)).congr
      fun _ _ _ ↦ by dsimp only [f]; rw [neg_one_smul]
  have hh_hol : HasFiniteSpatialHolder n T (m + 4) σ h :=
    (corollary_6_6_step_holder n m (m + 3) Nstar hm (by omega) K hT hσ0 hσ1).choose_spec.2
      hε hε1 hθ (hb_cb.mono (by omega)) (st.res_cb.mono (by omega : m ≤ m + 3)) hh_sol |>.1
  let u' := fun x t ↦ st.u x t + h x t
  have hu'_cb : HasContBoundedSpatialDerivs n T (m + 4) u' := st.u_cb.add hh_cb
  have hu'_cl : IsClassicalParabolicSol n T u' := st.classical.add hT hh_sol.classical
  have hu'_td0 : ∀ x : Euc n, HasDerivWithinAt (u' x) (timeDeriv T u' x 0) (Set.Icc 0 T) 0 :=
    fun x ↦ by
      obtain ⟨hderiv0, _, _⟩ := solvesViscousLin_hasDerivWithinAt_zero hT hb_cb.cont_zero
        hf_cb.cont_zero (hh_cb.mono (by omega : 2 ≤ m + 4)) hh_sol x
      have hsum_d : HasDerivWithinAt (u' x) (timeDeriv T st.u x 0 + f x 0) (Set.Icc 0 T) 0 :=
        (st.td0 x).add hderiv0
      rw [timeDeriv_eq_of_hasDerivWithinAt hT ⟨le_rfl, hT.le⟩ hsum_d]
      exact hsum_d
  have hu'_init : ∀ x : Euc n, u' x 0 = g x := fun x ↦ by
    dsimp only [u']; rw [st.init_eq x, hh_sol.init_zero x, add_zero]
  have huT_cb5 := smoothedIterate_cb hθ K hg_cb (st.u_cb.mono (Nat.zero_le _)) (m + 5) (by omega)
  have huT_hol4 : HasFiniteSpatialHolder n T (m + 4) σ uTilde :=
    hg_holder.add (lemma_6_2_smoothing_same K (θ := θ) (by linarith) hσ0 hσ1
      (st.u_holder.sub hg_holder)).1
  let R_st : ℝ := max ((n : ℝ) * spatialNorm n T 1 st.u + (n : ℝ) * spatialNorm n T 1 h)
    ((n : ℝ) * spatialNorm n T 1 uTilde) + 1
  have hRst_nn : 0 ≤ R_st := by
    have h1 := add_nonneg (mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg n T 1 st.u))
      (mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg n T 1 h))
    have h2 := mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg n T 1 uTilde)
    exact add_nonneg (le_max_of_le_right h2) zero_le_one
  let M_H_st := (hH R_st hRst_nn).choose
  have hM_H_st : HasBoundedJointDerivsOnBall n n (m + 6) R_st M_H_st H :=
    (hH R_st hRst_nn).choose_spec
  have hDu_bd : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖spatialGradVec st.u x t‖ ≤ R_st :=
    fun x t ht ↦ by
      have h1 := (norm_le_spatialNorm (st.u_cb.bounded.mono (by omega : 1 ≤ m + 4)).spatialGradVec
        x ht).trans (spatialNorm_spatialGradVec_le (st.u_cb.bounded.mono (by omega : 1 ≤ m + 4)))
      have hdh_nn := mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg n T 1 h)
      dsimp only [R_st]
      linarith [le_max_left ((n : ℝ) * spatialNorm n T 1 st.u + (n : ℝ) * spatialNorm n T 1 h)
        ((n : ℝ) * spatialNorm n T 1 uTilde)]
  have hDh_bd : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialGradVec h x t‖ ≤ (n : ℝ) * spatialNorm n T 1 h := fun x t ht ↦
    (norm_le_spatialNorm (hh_cb.bounded.mono (by omega : 1 ≤ m + 4)).spatialGradVec x ht).trans
      (spatialNorm_spatialGradVec_le (hh_cb.bounded.mono (by omega : 1 ≤ m + 4)))
  have hDuT_bd : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖spatialGradVec uTilde x t‖ ≤ R_st :=
    fun x t ht ↦ by
      have h1 := (norm_le_spatialNorm (huT_cb5.bounded.mono (by omega : 1 ≤ m + 5)).spatialGradVec
        x ht).trans (spatialNorm_spatialGradVec_le (huT_cb5.bounded.mono (by omega : 1 ≤ m + 5)))
      dsimp only [R_st]
      linarith [le_max_right ((n : ℝ) * spatialNorm n T 1 st.u + (n : ℝ) * spatialNorm n T 1 h)
        ((n : ℝ) * spatialNorm n T 1 uTilde)]
  have hDur_bd : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialGradVec st.u x t + r • spatialGradVec h x t‖ ≤ R_st := fun r hr x t ht ↦ by
    have hdu := (norm_le_spatialNorm (st.u_cb.bounded.mono (by omega : 1 ≤ m + 4)).spatialGradVec
      x ht).trans (spatialNorm_spatialGradVec_le (st.u_cb.bounded.mono (by omega : 1 ≤ m + 4)))
    have hr1 : |r| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
    have hsm : ‖r • spatialGradVec h x t‖ ≤ (n : ℝ) * spatialNorm n T 1 h := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hr1 (hDh_bd x t ht) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hsum := (norm_add_le (spatialGradVec st.u x t) (r • spatialGradVec h x t)).trans
      (add_le_add hdu hsm)
    dsimp only [R_st]
    linarith [le_max_left ((n : ℝ) * spatialNorm n T 1 st.u + (n : ℝ) * spatialNorm n T 1 h)
      ((n : ℝ) * spatialNorm n T 1 uTilde)]
  have hres_id : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, viscousResidual T ε H u' x t =
      (viscousResidual T ε H st.u x t - smoothOp K θ (viscousResidual T ε H st.u) x t) +
        inner ℝ (hamGradP H x (spatialGradVec st.u x t) - hamGradP H x (spatialGradVec uTilde x t))
          (spatialGradVec h x t) +
        viscousQuadRem H st.u h x t := fun x t ht ↦
    lemma_6_7_residual_identity_Icc hT K H g st.classical st.td0 hb_cb.cont_zero hf_cb.cont_zero
      (hh_cb.mono (by omega : 2 ≤ m + 4)) hh_sol ht
  have ht1_cb : HasContBoundedSpatialDerivs n T (m + 3)
      (fun x t ↦ viscousResidual T ε H st.u x t - smoothOp K θ (viscousResidual T ε H st.u) x t) :=
    st.res_cb.sub (HasContBoundedSpatialDerivs.of_smoothOp K hθ (m + 3)
      (st.res_cb.mono (Nat.zero_le _)))
  have hgp_u_cb := HasContBoundedSpatialDerivs.comp_joint (m + 3)
    ((hM_H_st.mono (by omega : m + 4 ≤ m + 6)).hamGradP)
    (st.u_cb.spatialGradVec) hDu_bd
  have hgp_T_cb := HasContBoundedSpatialDerivs.comp_joint (m + 3)
    ((hM_H_st.mono (by omega : m + 4 ≤ m + 6)).hamGradP)
    ((huT_cb5.spatialGradVec).mono (by omega : m + 3 ≤ m + 4)) hDuT_bd
  have ht2_cb := (hgp_u_cb.sub hgp_T_cb).inner_prod hh_cb.spatialGradVec
  have hDu_h_bd : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialGradVec st.u x t + spatialGradVec h x t‖ ≤ R_st := fun x t ht ↦ by
    simpa only [one_smul] using hDur_bd 1 ⟨zero_le_one, le_rfl⟩ x t ht
  have hH_uh_cb := HasContBoundedSpatialDerivs.comp_joint (m + 3)
    (hM_H_st.mono (by omega : m + 3 ≤ m + 6))
    (st.u_cb.spatialGradVec.add hh_cb.spatialGradVec) hDu_h_bd
  have hH_u_cb := HasContBoundedSpatialDerivs.comp_joint (m + 3)
    (hM_H_st.mono (by omega : m + 3 ≤ m + 6)) st.u_cb.spatialGradVec hDu_bd
  have ht3_cb : HasContBoundedSpatialDerivs n T (m + 3) (viscousQuadRem H st.u h) :=
    ((hH_uh_cb.sub hH_u_cb).sub (hgp_u_cb.inner_prod hh_cb.spatialGradVec)).congr
      fun _ _ _ ↦ rfl
  have ht1_hol := st.res_holder.sub
    (lemma_6_2_smoothing_same K (θ := θ) (by linarith) hσ0 hσ1 st.res_holder).1
  have hgp_u_hol := ((spatialHolderNorm_comp_le n n (m + 3) hσ0 hσ1).choose_spec.2 T R_st
    ((n : ℝ) * M_H_st) (hamGradP H) (spatialGradVec st.u)
    ((hM_H_st.mono (by omega : m + 5 ≤ m + 6)).hamGradP) st.u_holder.spatialGradVec hDu_bd).1
  have hgp_T_hol := ((spatialHolderNorm_comp_le n n (m + 3) hσ0 hσ1).choose_spec.2 T R_st
    ((n : ℝ) * M_H_st) (hamGradP H) (spatialGradVec uTilde)
    ((hM_H_st.mono (by omega : m + 5 ≤ m + 6)).hamGradP) huT_hol4.spatialGradVec hDuT_bd).1
  have ht2_hol := ((spatialHolderNorm_inner_zero_le n (m + 3) hσ0 hσ1).choose_spec.2 T
    (hgp_u_hol.sub hgp_T_hol) hh_hol.spatialGradVec).1
  have ht3_hol := ((viscousQuadRem_spatialHolderNorm_le n (m + 3) (by omega) hσ0 hσ1).choose_spec.2
    T R_st M_H_st hM_H_st st.u_holder hh_hol hDur_bd).1
  { u := u'
    classical := hu'_cl
    td0 := hu'_td0
    init_eq := hu'_init
    u_cb := hu'_cb
    u_holder := st.u_holder.add hh_hol
    res_cb := ((ht1_cb.add ht2_cb).add ht3_cb).congr fun x t ht ↦ (hres_id x t ht).symm
    res_holder := ((ht1_hol.add ht2_hol).add ht3_hol).congr fun x t ht ↦ (hres_id x t ht).symm }

/-- Canonical sequence of Nash--Moser iteration states `(NMState)` parameterized by
`θ_k = nmScale θ₀ χ k`. -/
def nmStateSeq {n m Nstar : ℕ} (hm : 1 ≤ m) {T ε θ₀ χ σ : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hθ : 2 ≤ θ₀) (hχ : 1 < χ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (K : SmoothingKernel n Nstar) {H : Euc n → Euc n → ℝ} (hH : HamLocalSmooth n (m + 6) H)
    {g : Euc n → ℝ} {u0 : Euc n → ℝ → ℝ} (hu0 : InitGuessSmooth n m T g u0) :
    ℕ → NMState n m T ε σ H g
  | 0 => initNMState hT hε hε1 hσ0 hσ1 hH hu0
  | k + 1 =>
    nmStep hm hT hε hε1 (θ := nmScale θ₀ χ k) (by linarith [nmScale_ge_two hθ hχ k]) hσ0 hσ1
      K hH (hu0.g_cb hT) (hu0.g_holder hT hσ0 hσ1)
      (nmStateSeq hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 k)

/-- Iterate scalar fields `u^k` extracted from `nmStateSeq`. -/
@[expose] def nmSeq {n m Nstar : ℕ} (hm : 1 ≤ m) {T ε θ₀ χ σ : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hθ : 2 ≤ θ₀) (hχ : 1 < χ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (K : SmoothingKernel n Nstar) {H : Euc n → Euc n → ℝ} (hH : HamLocalSmooth n (m + 6) H)
    {g : Euc n → ℝ} {u0 : Euc n → ℝ → ℝ} (hu0 : InitGuessSmooth n m T g u0) (k : ℕ) :
    Euc n → ℝ → ℝ :=
  (nmStateSeq hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 k).u

/-- Newton correction `h^k = u^{k+1} - u^k`. -/
@[expose] def nmCorr {n m Nstar : ℕ} (hm : 1 ≤ m) {T ε θ₀ χ σ : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hθ : 2 ≤ θ₀) (hχ : 1 < χ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (K : SmoothingKernel n Nstar) {H : Euc n → Euc n → ℝ} (hH : HamLocalSmooth n (m + 6) H)
    {g : Euc n → ℝ} {u0 : Euc n → ℝ → ℝ} (hu0 : InitGuessSmooth n m T g u0) (k : ℕ) :
    Euc n → ℝ → ℝ :=
  fun x t ↦ nmSeq hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 (k + 1) x t -
    nmSeq hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 k x t

/-- Nonlinear parabolic residual `R_k = f_ε[u^k]`. -/
@[expose] def nmRes {n m Nstar : ℕ} (hm : 1 ≤ m) {T ε θ₀ χ σ : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hθ : 2 ≤ θ₀) (hχ : 1 < χ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (K : SmoothingKernel n Nstar) {H : Euc n → Euc n → ℝ} (hH : HamLocalSmooth n (m + 6) H)
    {g : Euc n → ℝ} {u0 : Euc n → ℝ → ℝ} (hu0 : InitGuessSmooth n m T g u0) (k : ℕ) :
    Euc n → ℝ → ℝ :=
  viscousResidual T ε H (nmSeq hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 k)

theorem nmSeq_zero {n m Nstar : ℕ} (hm : 1 ≤ m) {T ε θ₀ χ σ : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hθ : 2 ≤ θ₀) (hχ : 1 < χ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (K : SmoothingKernel n Nstar) {H : Euc n → Euc n → ℝ} (hH : HamLocalSmooth n (m + 6) H)
    {g : Euc n → ℝ} {u0 : Euc n → ℝ → ℝ} (hu0 : InitGuessSmooth n m T g u0) :
    nmSeq hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 0 = u0 := by
  simp only [nmSeq, nmStateSeq, initNMState]

theorem nmCorr_eq_linSol {n m Nstar : ℕ} (hm : 1 ≤ m) {T ε θ₀ χ σ : ℝ} (hT : 0 < T)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : 2 ≤ θ₀) (hχ : 1 < χ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (K : SmoothingKernel n Nstar) {H : Euc n → Euc n → ℝ} (hH : HamLocalSmooth n (m + 6) H)
    {g : Euc n → ℝ} {u0 : Euc n → ℝ → ℝ} (hu0 : InitGuessSmooth n m T g u0) (k : ℕ) :
    nmCorr hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 k =
      nmLinSol hT hε (θ := nmScale θ₀ χ k) (by linarith [nmScale_ge_two hθ hχ k]) K hH
        (hu0.g_cb hT) (nmStateSeq hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 k) := by
  ext x t
  simp [nmCorr, nmSeq, nmStateSeq, nmStep]

theorem nmCorr_solves {n m Nstar : ℕ} (hm : 1 ≤ m) {T ε θ₀ χ σ : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hθ : 2 ≤ θ₀) (hχ : 1 < χ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (K : SmoothingKernel n Nstar) {H : Euc n → Euc n → ℝ} (hH : HamLocalSmooth n (m + 6) H)
    {g : Euc n → ℝ} {u0 : Euc n → ℝ → ℝ} (hu0 : InitGuessSmooth n m T g u0) (k : ℕ) :
    SolvesViscousLin n T ε
      (fun x t ↦ hamGradP H x (spatialGradVec
        (smoothedIterate K (nmScale θ₀ χ k) g (nmSeq hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 k))
        x t))
      (fun x t ↦ -smoothOp K (nmScale θ₀ χ k)
        (nmRes hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 k) x t)
      (nmCorr hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 k) ∧
    HasContBoundedSpatialDerivs n T (m + 4) (nmCorr hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 k) := by
  rw [nmCorr_eq_linSol]
  exact nmLinSol_spec hT hε (θ := nmScale θ₀ χ k) (by linarith [nmScale_ge_two hθ hχ k]) K hH
    (hu0.g_cb hT) (nmStateSeq hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 k)

theorem nmSeq_sub_eq_sum_corr {n m Nstar : ℕ} (hm : 1 ≤ m) {T ε θ₀ χ σ : ℝ} (hT : 0 < T)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : 2 ≤ θ₀) (hχ : 1 < χ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (K : SmoothingKernel n Nstar) {H : Euc n → Euc n → ℝ} (hH : HamLocalSmooth n (m + 6) H)
    {g : Euc n → ℝ} {u0 : Euc n → ℝ → ℝ} (hu0 : InitGuessSmooth n m T g u0) (k j : ℕ)
    (x : Euc n) (t : ℝ) :
    nmSeq hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 (k + j) x t -
        nmSeq hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 k x t =
      ∑ r ∈ Finset.range j, nmCorr hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 (k + r) x t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih, ← Nat.add_assoc, nmCorr]
    ring

/-- Uniqueness of classical Nash--Moser iterates via `viscousLin_unique`. -/
theorem nm_iterates_unique {n m Nstar : ℕ} (hm : 1 ≤ m) {T ε θ₀ χ σ : ℝ} (hT : 0 < T)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : 2 ≤ θ₀) (hχ : 1 < χ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (K : SmoothingKernel n Nstar) {H : Euc n → Euc n → ℝ} (hH : HamLocalSmooth n (m + 6) H)
    {g : Euc n → ℝ} {u0 : Euc n → ℝ → ℝ} (hu0 : InitGuessSmooth n m T g u0)
    (uSeq' : ℕ → Euc n → ℝ → ℝ) (hu0' : uSeq' 0 = u0)
    (hstep' : ∀ k : ℕ, SolvesViscousLin n T ε
      (fun x t ↦ hamGradP H x (spatialGradVec
        (smoothedIterate K (nmScale θ₀ χ k) g (uSeq' k)) x t))
      (fun x t ↦ -smoothOp K (nmScale θ₀ χ k) (viscousResidual T ε H (uSeq' k)) x t)
      (fun x t ↦ uSeq' (k + 1) x t - uSeq' k x t)) :
    ∀ k : ℕ, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      uSeq' k x t = nmSeq hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 k x t := by
  intro k
  induction k with
  | zero =>
    intro x _ _
    rw [hu0', nmSeq_zero]
  | succ k ih =>
    let st := nmStateSeq hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 k
    have hu_eq : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, uSeq' k x t = st.u x t := ih
    have hs_eq : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
        smoothedIterate K (nmScale θ₀ χ k) g (uSeq' k) x t =
          smoothedIterate K (nmScale θ₀ χ k) g st.u x t := fun x t ht ↦ by
      dsimp only [smoothedIterate]
      rw [smoothOp_def, smoothOp_def]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [hu_eq (x - (nmScale θ₀ χ k)⁻¹ • y) t ht]
    have hgrad_eq : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
        spatialGradVec (smoothedIterate K (nmScale θ₀ χ k) g (uSeq' k)) x t =
          spatialGradVec (smoothedIterate K (nmScale θ₀ χ k) g st.u) x t := fun x t ht ↦ by
      ext i
      simp only [spatialGradVec_apply, PaperLib.Analysis.PDE.partialDeriv_def]
      exact congrArg (fun φ : Euc n → ℝ ↦ (fderiv ℝ φ x) (EuclideanSpace.single i 1))
        (funext fun y ↦ hs_eq y t ht)
    have hR_eq : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
        viscousResidual T ε H (uSeq' k) x t = viscousResidual T ε H st.u x t := fun x t ht ↦ by
      dsimp only [viscousResidual]
      have htd : timeDeriv T (uSeq' k) x t = timeDeriv T st.u x t := by
        dsimp only [timeDeriv]
        exact derivWithin_congr (fun s hs ↦ hu_eq x s hs) (hu_eq x t ht)
      have hdg : spatialGradVec (uSeq' k) x t = spatialGradVec st.u x t := by
        ext i
        simp only [spatialGradVec_apply, PaperLib.Analysis.PDE.partialDeriv_def]
        exact congrArg (fun φ : Euc n → ℝ ↦ (fderiv ℝ φ x) (EuclideanSpace.single i 1))
          (funext fun y ↦ hu_eq y t ht)
      have hdl : Laplacian.laplacian (fun y ↦ uSeq' k y t) x =
          Laplacian.laplacian (fun y ↦ st.u y t) x :=
        congrArg (fun f : Euc n → ℝ ↦ Laplacian.laplacian f x) (funext fun y ↦ hu_eq y t ht)
      rw [htd, hdg, hdl]
    have hb_eq : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
        hamGradP H x (spatialGradVec (smoothedIterate K (nmScale θ₀ χ k) g (uSeq' k)) x t) =
          hamGradP H x (spatialGradVec (smoothedIterate K (nmScale θ₀ χ k) g st.u) x t) :=
      fun x t ht ↦ by rw [hgrad_eq x t ht]
    have hf_eq : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
        -smoothOp K (nmScale θ₀ χ k) (viscousResidual T ε H (uSeq' k)) x t =
          -smoothOp K (nmScale θ₀ χ k) (viscousResidual T ε H st.u) x t := fun x t ht ↦ by
      rw [smoothOp_def, smoothOp_def]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [hR_eq (x - (nmScale θ₀ χ k)⁻¹ • y) t ht]
    have hlin' : SolvesViscousLin n T ε
        (fun x t ↦ hamGradP H x (spatialGradVec
          (smoothedIterate K (nmScale θ₀ χ k) g st.u) x t))
        (fun x t ↦ -smoothOp K (nmScale θ₀ χ k) (viscousResidual T ε H st.u) x t)
        (fun x t ↦ uSeq' (k + 1) x t - uSeq' k x t) :=
      { classical := (hstep' k).classical
        init_zero := (hstep' k).init_zero
        eq_pde := fun x t ht ↦ by
          have ht_cc := Set.Ioc_subset_Icc_self ht
          have heq := (hstep' k).eq_pde x t ht
          rw [hb_eq x t ht_cc, hf_eq x t ht_cc] at heq
          exact heq }
    have hlin_st := (nmCorr_solves hm hT hε hε1 hθ hχ hσ0 hσ1 K hH hu0 k).1
    have hb_cb := nm_drift_cb (θ := nmScale θ₀ χ k) (by linarith [nmScale_ge_two hθ hχ k])
      K hH (hu0.g_cb hT) (st.u_cb.mono (Nat.zero_le _))
    have hdiff_eq := viscousLin_unique hT hε.le (fun x t ht ↦
      norm_le_spatialNorm (hb_cb.bounded.mono (Nat.zero_le _)) x ht) hlin' hlin_st
    intro x t ht
    have he := hdiff_eq x t ht
    have h1 := hu_eq x t ht
    dsimp only [nmCorr, nmSeq] at he ⊢
    linarith

/-! ### Step 2 Modular Estimates (`GGKTZ_revised.tex:2171-2405`) -/

/-- Uniform and `θ^j`-weighted Step 2 drift estimates for `b = D_p H(x, Dũ)`. -/
theorem nm_drift_bounds (n m Nstar : ℕ) (hm : 1 ≤ m) (K : SmoothingKernel n Nstar)
    {T M : ℝ} (_hT : 0 < T) (hM : 0 ≤ M) (H : Euc n → Euc n → ℝ)
    (hH : HamLocalSmooth n (m + 6) H) (g : Euc n → ℝ)
    (hg_cb : HasContBoundedSpatialDerivs n T (m + 6) (fun x _ ↦ g x)) :
    ∃ M_b1 C_b : ℝ, 0 ≤ M_b1 ∧ 0 < C_b ∧
      ∀ {θ : ℝ}, 1 ≤ θ → ∀ {u : Euc n → ℝ → ℝ},
        HasContBoundedSpatialDerivs n T 0 u → spatialNorm n T (m + 1) u ≤ M →
        HasBoundedSpatialDerivs n T (m + 1) u →
        let uTilde := smoothedIterate K θ g u
        let b := fun x t ↦ hamGradP H x (spatialGradVec uTilde x t)
        spatialNorm n T 1 b ≤ M_b1 ∧
          spatialNorm n T (m + 2) b ≤ C_b * θ ^ (2 : ℕ) ∧
          spatialNorm n T (m + 3) b ≤ C_b * θ ^ (3 : ℕ) ∧
          spatialNorm n T (m + 4) b ≤ C_b * θ ^ (4 : ℕ) := by
  let g_fun : Euc n → ℝ → ℝ := fun x _ ↦ g x
  let intK : ℝ := ∫ y : Euc n, |K.fn y|
  have hintK_nn : 0 ≤ intK := integral_nonneg fun _ ↦ abs_nonneg _
  let M_uT1 : ℝ := spatialNorm n T (m + 1) g_fun + intK * (M + spatialNorm n T (m + 1) g_fun)
  have hMuT1_nn : 0 ≤ M_uT1 :=
    add_nonneg (spatialNorm_nonneg _ _ _ _)
      (mul_nonneg hintK_nn (add_nonneg hM (spatialNorm_nonneg _ _ _ _)))
  let R₁ : ℝ := (n : ℝ) * M_uT1 + 1
  have hR1_nn : 0 ≤ R₁ := add_nonneg (mul_nonneg (Nat.cast_nonneg n) hMuT1_nn) zero_le_one
  obtain ⟨M_H1, hM_H1⟩ := hH R₁ hR1_nn
  have hM_H1_nn : 0 ≤ M_H1 :=
    ((hasBoundedJointDerivsOnBall_iff n n (m + 6) R₁ M_H1 H).mp hM_H1).1
  obtain ⟨C_sm2, hC_sm2, hsm2⟩ :=
    lemma_6_2_smoothing n Nstar (m + 1) (m + 3) (by omega) K le_rfl zero_lt_one
  obtain ⟨C_sm3, hC_sm3, hsm3⟩ :=
    lemma_6_2_smoothing n Nstar (m + 1) (m + 4) (by omega) K le_rfl zero_lt_one
  obtain ⟨C_sm4, hC_sm4, hsm4⟩ :=
    lemma_6_2_smoothing n Nstar (m + 1) (m + 5) (by omega) K le_rfl zero_lt_one
  obtain ⟨C_c1, hC_c1, hcomp1⟩ := spatialNorm_comp_le n n 1
  obtain ⟨C_c2, hC_c2, hcomp2⟩ := spatialNorm_comp_le n n (m + 2)
  obtain ⟨C_c3, hC_c3, hcomp3⟩ := spatialNorm_comp_le n n (m + 3)
  obtain ⟨C_c4, hC_c4, hcomp4⟩ := spatialNorm_comp_le n n (m + 4)
  let M_b1 : ℝ := C_c1 * ((n : ℝ) * M_H1) * (1 + R₁) ^ 1 * (1 + R₁)
  have hMb1_nn : 0 ≤ M_b1 :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_c1.le (mul_nonneg (Nat.cast_nonneg n) hM_H1_nn))
      (pow_nonneg (by linarith) 1)) (by linarith)
  let Mg1 := spatialNorm n T (m + 1) g_fun
  let Mg5 := spatialNorm n T (m + 5) g_fun
  have hMg1_nn : 0 ≤ Mg1 := spatialNorm_nonneg _ _ _ _
  have hMg5_nn : 0 ≤ Mg5 := spatialNorm_nonneg _ _ _ _
  let C_sm_max := max C_sm2 (max C_sm3 C_sm4)
  let C_c_max := max C_c2 (max C_c3 C_c4)
  let C_b : ℝ := C_c_max * ((n : ℝ) * M_H1) * (1 + R₁) ^ (m + 4) *
    (1 + (n : ℝ) * (Mg5 + C_sm_max * (M + Mg1))) + 1
  refine ⟨M_b1, C_b, hMb1_nn, by positivity, fun {θ} hθ1 {u} hu_cb0 hu_low hu_bd ↦ ?_⟩
  let uTilde := smoothedIterate K θ g u
  let b := fun x t ↦ hamGradP H x (spatialGradVec uTilde x t)
  have hug_bd : HasBoundedSpatialDerivs n T (m + 1) (fun y s ↦ u y s - g y) :=
    hu_bd.sub (hg_cb.bounded.mono (by omega : m + 1 ≤ m + 6))
  have hug_norm : spatialNorm n T (m + 1) (fun y s ↦ u y s - g y) ≤ M + Mg1 :=
    (spatialNorm_sub_le hu_bd (hg_cb.bounded.mono (by omega : m + 1 ≤ m + 6))).trans
      (add_le_add hu_low le_rfl)
  have hS_m1 := lemma_6_2_smoothing_same K (θ := θ) (by linarith) le_rfl zero_lt_one
    ((hasFiniteSpatialHolder_iff _).mpr ⟨hug_bd, fun h0 ↦ absurd rfl h0⟩)
  simp only [spatialHolderNorm_zero_exp] at hS_m1
  have huT_low : spatialNorm n T (m + 1) uTilde ≤ M_uT1 :=
    (spatialNorm_add_le (hg_cb.bounded.mono (by omega : m + 1 ≤ m + 6)) hS_m1.1.bounded).trans
      (add_le_add le_rfl (hS_m1.2.trans (mul_le_mul_of_nonneg_left hug_norm hintK_nn)))
  have huT_cb5 := smoothedIterate_cb hθ1 K hg_cb hu_cb0 (m + 5) (by omega)
  have hgv_bd := huT_cb5.bounded.spatialGradVec
  have hDuT_bd1 : spatialNorm n T 1 (spatialGradVec uTilde) ≤ R₁ := by
    refine (spatialNorm_spatialGradVec_le (huT_cb5.bounded.mono (by omega : 2 ≤ m + 5))).trans ?_
    have hm2 := (spatialNorm_mono (huT_cb5.bounded.mono (by omega : m + 1 ≤ m + 5))
      (by omega : 2 ≤ m + 1)).trans huT_low
    have hnm := mul_le_mul_of_nonneg_left hm2 (Nat.cast_nonneg n)
    dsimp only [R₁]
    linarith
  have hDuT_bd0 : spatialNorm n T 0 (spatialGradVec uTilde) ≤ R₁ :=
    (spatialNorm_mono (hgv_bd.mono (by omega : 1 ≤ m + 4)) (Nat.zero_le 1)).trans hDuT_bd1
  have hDuT_ball : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖spatialGradVec uTilde x t‖ ≤ R₁ :=
    fun x t ht ↦ (norm_le_spatialNorm (hgv_bd.mono (Nat.zero_le _)) x ht).trans hDuT_bd0
  have hb1 : spatialNorm n T 1 b ≤ M_b1 := by
    have hbc := hcomp1 T R₁ ((n : ℝ) * M_H1) (hamGradP H) (spatialGradVec uTilde)
      ((hM_H1.mono (by omega : 2 ≤ m + 6)).hamGradP)
      (hgv_bd.mono (by omega : 1 ≤ m + 4)) hDuT_ball
    refine hbc.2.trans ?_; dsimp only [M_b1]
    have hpre_nn := mul_nonneg hC_c1.le (mul_nonneg (Nat.cast_nonneg n) hM_H1_nn)
    have h0_nn := add_nonneg zero_le_one (spatialNorm_nonneg n T 0 (spatialGradVec uTilde))
    have h1_nn := add_nonneg zero_le_one (spatialNorm_nonneg n T 1 (spatialGradVec uTilde))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by simp only [pow_one]; linarith) hpre_nn)
      (by linarith) h1_nn (mul_nonneg hpre_nn (pow_nonneg (by linarith) 1))
  have hbound_s : ∀ (s : ℕ) (j : ℕ) (hs_le : s ≤ m + 4) (hsm_eq : s + 1 = m + 1 + j)
      (hj2 : j ≤ 4) (C_s C_c : ℝ) (hCs_pos : 0 < C_s) (hCs_le : C_s ≤ C_sm_max)
      (hCc_pos : 0 < C_c) (hCc_le : C_c ≤ C_c_max)
      (hsm_s : spatialNorm n T (s + 1) (smoothOp K θ (fun y τ ↦ u y τ - g y)) ≤
        C_s * θ ^ (j : ℕ) * spatialNorm n T (m + 1) (fun y τ ↦ u y τ - g y))
      (hcomp_s : spatialNorm n T s b ≤ C_c * ((n : ℝ) * M_H1) *
        (1 + spatialNorm n T 0 (spatialGradVec uTilde)) ^ s *
        (1 + spatialNorm n T s (spatialGradVec uTilde))),
      spatialNorm n T s b ≤ C_b * θ ^ (j : ℕ) :=
    fun s j hs_le _ hj2 C_s C_c hCs_pos hCs_le hCc_pos hCc_le hsm_s hcomp_s ↦ by
      have huT_s1 : spatialNorm n T (s + 1) uTilde ≤ Mg5 + C_sm_max * θ ^ j * (M + Mg1) := by
        have hg_s1 : spatialNorm n T (s + 1) g_fun ≤ Mg5 :=
          spatialNorm_mono (hg_cb.bounded.mono (by omega : m + 5 ≤ m + 6)) (by omega)
        have hS_le : spatialNorm n T (s + 1) (smoothOp K θ (fun y τ ↦ u y τ - g y)) ≤
            C_sm_max * θ ^ j * (M + Mg1) :=
          hsm_s.trans (mul_le_mul (mul_le_mul_of_nonneg_right hCs_le (pow_nonneg (by linarith) j))
            hug_norm (spatialNorm_nonneg _ _ _ _)
            (mul_nonneg (hCs_pos.le.trans hCs_le) (pow_nonneg (by linarith) j)))
        have hSm_bd : HasBoundedSpatialDerivs n T (s + 1)
            (smoothOp K θ (fun y τ ↦ u y τ - g y)) :=
          (HasContBoundedSpatialDerivs.of_smoothOp K hθ1 (s + 1)
            (hu_cb0.sub (hg_cb.mono (Nat.zero_le _)))).bounded
        exact (spatialNorm_add_le (hg_cb.bounded.mono (by omega : s + 1 ≤ m + 6))
          hSm_bd).trans (add_le_add hg_s1 hS_le)
      have h1m : 1 + spatialNorm n T s (spatialGradVec uTilde) ≤
          (1 + (n : ℝ) * (Mg5 + C_sm_max * (M + Mg1))) * θ ^ j := by
        have hgv := spatialNorm_spatialGradVec_le (huT_cb5.bounded.mono (by omega : s + 1 ≤ m + 5))
        have hnm := mul_le_mul_of_nonneg_left huT_s1 (Nat.cast_nonneg n)
        have h1θ := one_le_pow₀ hθ1 (n := j)
        have hMg5_θ : (n : ℝ) * Mg5 ≤ ((n : ℝ) * Mg5) * θ ^ j :=
          le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg n) hMg5_nn) h1θ
        linarith
      have h0uT_nn : 0 ≤ 1 + spatialNorm n T 0 (spatialGradVec uTilde) :=
        add_nonneg zero_le_one (spatialNorm_nonneg _ _ _ _)
      have hpow0 : (1 + spatialNorm n T 0 (spatialGradVec uTilde)) ^ s ≤ (1 + R₁) ^ (m + 4) := by
        have hp1 := pow_le_pow_left₀ h0uT_nn
          (by linarith [hDuT_bd0] : 1 + spatialNorm n T 0 (spatialGradVec uTilde) ≤ 1 + R₁) s
        exact hp1.trans (pow_le_pow_right₀ (by linarith) hs_le)
      have hpre_nn := mul_nonneg (hCc_pos.le.trans hCc_le) (mul_nonneg (Nat.cast_nonneg n) hM_H1_nn)
      have hCc' := mul_le_mul_of_nonneg_right hCc_le (mul_nonneg (Nat.cast_nonneg n) hM_H1_nn)
      have hm1 := mul_le_mul (mul_le_mul hCc' hpow0 (pow_nonneg h0uT_nn s) hpre_nn) h1m
        (add_nonneg zero_le_one (spatialNorm_nonneg _ _ _ _))
        (mul_nonneg hpre_nn (pow_nonneg (add_nonneg zero_le_one hR1_nn) _))
      have hCb_ge : C_c_max * ((n : ℝ) * M_H1) * (1 + R₁) ^ (m + 4) *
          (1 + (n : ℝ) * (Mg5 + C_sm_max * (M + Mg1))) ≤ C_b := by
        dsimp only [C_b]; linarith
      have hfin := hcomp_s.trans hm1
      have hθj_nn : 0 ≤ θ ^ j := pow_nonneg (by linarith) j
      exact (hfin.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right hCb_ge hθj_nn)
  have h2 := by
    have hsm := hsm2 T θ hθ1 (fun y τ ↦ u y τ - g y) hug_bd
    simp only [spatialHolderNorm_zero_exp, Nat.cast_add, Nat.cast_one] at hsm
    rw [show ((m : ℝ) + (3 : ℕ) + 0 - ((m : ℝ) + 1)) = ((2 : ℕ) : ℝ) by
        simp only [Nat.cast_ofNat]; ring,
      Real.rpow_natCast] at hsm
    have hc := (hcomp2 T R₁ ((n : ℝ) * M_H1) (hamGradP H) (spatialGradVec uTilde)
      ((hM_H1.mono (by omega : m + 3 ≤ m + 6)).hamGradP)
      (hgv_bd.mono (by omega : m + 2 ≤ m + 4)) hDuT_ball).2
    exact hbound_s (m + 2) 2 (by omega) (by omega) (by omega) C_sm2 C_c2 hC_sm2 (le_max_left _ _)
      hC_c2 (le_max_left _ _) hsm.2 hc
  have h3 := by
    have hsm := hsm3 T θ hθ1 (fun y τ ↦ u y τ - g y) hug_bd
    simp only [spatialHolderNorm_zero_exp, Nat.cast_add, Nat.cast_one] at hsm
    rw [show ((m : ℝ) + (4 : ℕ) + 0 - ((m : ℝ) + 1)) = ((3 : ℕ) : ℝ) by
        simp only [Nat.cast_ofNat]; ring,
      Real.rpow_natCast] at hsm
    have hc := (hcomp3 T R₁ ((n : ℝ) * M_H1) (hamGradP H) (spatialGradVec uTilde)
      ((hM_H1.mono (by omega : m + 4 ≤ m + 6)).hamGradP)
      (hgv_bd.mono (by omega : m + 3 ≤ m + 4)) hDuT_ball).2
    exact hbound_s (m + 3) 3 (by omega) (by omega) (by omega) C_sm3 C_c3 hC_sm3
      (le_max_of_le_right (le_max_left _ _)) hC_c3 (le_max_of_le_right (le_max_left _ _)) hsm.2 hc
  have h4 := by
    have hsm := hsm4 T θ hθ1 (fun y τ ↦ u y τ - g y) hug_bd
    simp only [spatialHolderNorm_zero_exp, Nat.cast_add, Nat.cast_one] at hsm
    rw [show ((m : ℝ) + (5 : ℕ) + 0 - ((m : ℝ) + 1)) = ((4 : ℕ) : ℝ) by
        simp only [Nat.cast_ofNat]; ring,
      Real.rpow_natCast] at hsm
    have hc := (hcomp4 T R₁ ((n : ℝ) * M_H1) (hamGradP H) (spatialGradVec uTilde)
      ((hM_H1.mono (by omega : m + 5 ≤ m + 6)).hamGradP) hgv_bd hDuT_ball).2
    exact hbound_s (m + 4) 4 (by omega) (by omega) (by omega) C_sm4 C_c4 hC_sm4
      (le_max_of_le_right (le_max_right _ _)) hC_c4 (le_max_of_le_right (le_max_right _ _))
      hsm.2 hc
  exact ⟨hb1, h2, h3, h4⟩

/-- High-norm correction bounds for Step 2 (`GGKTZ_revised.tex:2195-2250`). -/
theorem nm_corr_step_bounds (n m Nstar : ℕ) (hm : 1 ≤ m)
    (K : SmoothingKernel n Nstar) {T σ M : ℝ} (hT : 0 < T) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hM : 0 ≤ M) (H : Euc n → Euc n → ℝ) (hH : HamLocalSmooth n (m + 6) H) (g : Euc n → ℝ)
    (hg_cb : HasContBoundedSpatialDerivs n T (m + 6) (fun x _ ↦ g x)) :
    ∃ C_h1 C_hNs C_hN1s : ℝ, 0 < C_h1 ∧ 0 < C_hNs ∧ 0 < C_hN1s ∧
      ∀ {ε θ : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ θ → ∀ {u R h : Euc n → ℝ → ℝ},
        HasContBoundedSpatialDerivs n T 0 u → spatialNorm n T (m + 1) u ≤ M →
        HasBoundedSpatialDerivs n T (m + 1) u → HasContBoundedSpatialDerivs n T m R →
        SolvesViscousLin n T ε
          (fun x t ↦ hamGradP H x (spatialGradVec (smoothedIterate K θ g u) x t))
          (fun x t ↦ -smoothOp K θ R x t) h →
        spatialNorm n T 1 h ≤ C_h1 * spatialNorm n T m R ∧
          spatialHolderNorm n T (m + 3) σ h ≤
            C_hNs * ε ^ (-(1 + σ) / 2) * θ ^ (3 : ℝ) * spatialNorm n T m R ∧
          spatialHolderNorm n T (m + 4) σ h ≤
            C_hN1s * ε ^ (-(1 + σ) / 2) * θ ^ (4 : ℝ) * spatialNorm n T m R := by
  obtain ⟨M_b1, C_b, hMb1_nn, hCb_pos, hdrift⟩ :=
    nm_drift_bounds n m Nstar hm K hT hM H hH g hg_cb
  let intK : ℝ := ∫ y : Euc n, |K.fn y|
  have hintK_nn : 0 ≤ intK := integral_nonneg fun _ ↦ abs_nonneg _
  obtain ⟨C_s3, hC_s3, hsm3⟩ :=
    lemma_6_2_smoothing n Nstar m (m + 3) (by omega) K le_rfl zero_lt_one
  obtain ⟨C_s4, hC_s4, hsm4⟩ :=
    lemma_6_2_smoothing n Nstar m (m + 4) (by omega) K le_rfl zero_lt_one
  obtain ⟨C_l1, hC_l1, hlin1⟩ := lemma_6_4_linear_uniform n 1 hT hMb1_nn
  obtain ⟨C_l3, hC_l3, hlin3⟩ := lemma_6_4_linear_uniform n (m + 3) hT hMb1_nn
  obtain ⟨C_l4, hC_l4, hlin4⟩ := lemma_6_4_linear_uniform n (m + 4) hT hMb1_nn
  obtain ⟨C_c2, hC_c2, hcor2⟩ :=
    corollary_6_6_step_holder n m (m + 2) Nstar hm (by omega) K hT hσ0 hσ1
  obtain ⟨C_c3, hC_c3, hcor3⟩ :=
    corollary_6_6_step_holder n m (m + 3) Nstar hm (by omega) K hT hσ0 hσ1
  let C_h1 : ℝ := C_l1 * (intK + M_b1 * intK) + 1
  let C_h3 : ℝ := C_l3 * (C_s3 + C_b * intK)
  let C_h4 : ℝ := C_l4 * (C_s4 + C_b * intK)
  let C_hNs : ℝ := C_c2 * (1 + C_b * C_h1 + M_b1 * C_h3) + 1
  let C_hN1s : ℝ := C_c3 * (1 + C_b * C_h1 + M_b1 * C_h4) + 1
  refine ⟨C_h1, C_hNs, C_hN1s, by positivity, by positivity, by positivity,
    fun {ε θ} hε0 hε1 hθ1 {u R h} hu_cb0 hu_low hu_bd hR_cb hh ↦ ?_⟩
  obtain ⟨hb1_bd, hb2_bd, hb3_bd, hb4_bd⟩ := hdrift hθ1 hu_cb0 hu_low hu_bd
  have hb_cb4 : HasContBoundedSpatialDerivs n T (m + 4)
      (fun x t ↦ hamGradP H x (spatialGradVec (smoothedIterate K θ g u) x t)) :=
    nm_drift_cb hθ1 K hH hg_cb hu_cb0
  let f := fun x t ↦ -smoothOp K θ R x t
  have hf_cb4 : HasContBoundedSpatialDerivs n T (m + 4) f :=
    ((HasContBoundedSpatialDerivs.of_smoothOp K hθ1 (m + 4)
      (hR_cb.mono (Nat.zero_le _))).const_smul (-1 : ℝ)).congr
      fun _ _ _ ↦ by dsimp only [f]; rw [neg_one_smul]
  have hf_neg : f = (-1 : ℝ) • smoothOp K θ R :=
    funext fun _ ↦ funext fun _ ↦ (neg_one_smul ℝ _).symm
  have hS1 := lemma_6_2_smoothing_same K (θ := θ) (by linarith) le_rfl zero_lt_one
    ((hasFiniteSpatialHolder_iff _).mpr ⟨hR_cb.bounded.mono hm, fun h0 ↦ absurd rfl h0⟩)
  simp only [spatialHolderNorm_zero_exp] at hS1
  have hf1_bd : spatialNorm n T 1 f ≤ intK * spatialNorm n T m R := by
    rw [hf_neg]
    have hm1 : spatialNorm n T 1 ((-1 : ℝ) • smoothOp K θ R) ≤
        spatialNorm n T 1 (smoothOp K θ R) :=
      (spatialNorm_smul_le (-1 : ℝ) hS1.1.bounded).trans_eq (by norm_num)
    exact (hm1.trans hS1.2).trans
      (mul_le_mul_of_nonneg_left (spatialNorm_mono hR_cb.bounded hm) hintK_nn)
  have hh1_all := hlin1 hε0 hε1 (hb_cb4.mono (by omega : max 1 1 ≤ m + 4))
    (hf_cb4.mono (by omega : max 1 1 ≤ m + 4)) hb1_bd hh
  have hh1_le : spatialNorm n T 1 h ≤ C_h1 * spatialNorm n T m R := by
    refine hh1_all.2.trans ?_
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hf1_bd
      (mul_le_mul hb1_bd hf1_bd (spatialNorm_nonneg _ _ _ _) hMb1_nn)) hC_l1.le
    have halg : C_l1 * (intK * spatialNorm n T m R + M_b1 * (intK * spatialNorm n T m R)) =
        C_l1 * (intK + M_b1 * intK) * spatialNorm n T m R := by ring
    have hle1 : C_l1 * (intK + M_b1 * intK) ≤ C_h1 := by dsimp only [C_h1]; linarith
    exact (hmul.trans_eq halg).trans (mul_le_mul_of_nonneg_right hle1 (spatialNorm_nonneg _ _ _ _))
  have hh_pow : ∀ (d : ℕ) (C_s C_l : ℝ), 0 < C_s → 0 < C_l →
      spatialNorm n T (m + d) (smoothOp K θ R) ≤
        C_s * θ ^ (((m + d : ℕ) : ℝ) - m) * spatialNorm n T m R →
      spatialNorm n T (m + d) (fun x t ↦ hamGradP H x
        (spatialGradVec (smoothedIterate K θ g u) x t)) ≤ C_b * θ ^ d →
      spatialNorm n T (m + d) h ≤ C_l * (spatialNorm n T (m + d) f +
        spatialNorm n T (m + d) (fun x t ↦ hamGradP H x
          (spatialGradVec (smoothedIterate K θ g u) x t)) * spatialNorm n T 1 f) →
      spatialNorm n T (m + d) h ≤ C_l * (C_s + C_b * intK) * θ ^ d * spatialNorm n T m R :=
    fun d C_s C_l _ hCl hsm hbs hlin_s ↦ by
      have hf_s : spatialNorm n T (m + d) f ≤ C_s * θ ^ d * spatialNorm n T m R := by
        rw [hf_neg]
        have heq : θ ^ (((m + d : ℕ) : ℝ) - m) = θ ^ d := by
          rw [← Real.rpow_natCast θ d]
          congr 1; simp only [Nat.cast_add]; ring
        rw [heq] at hsm
        have hmd : spatialNorm n T (m + d) ((-1 : ℝ) • smoothOp K θ R) ≤
            spatialNorm n T (m + d) (smoothOp K θ R) :=
          (spatialNorm_smul_le (-1 : ℝ) (HasContBoundedSpatialDerivs.of_smoothOp K hθ1 (m + d)
            (hR_cb.mono (Nat.zero_le _))).bounded).trans_eq (by norm_num)
        exact hmd.trans hsm
      have h2 := mul_le_mul hbs hf1_bd (spatialNorm_nonneg _ _ _ _)
        (mul_nonneg hCb_pos.le (pow_nonneg (by linarith) _))
      have hm_s := hlin_s.trans (mul_le_mul_of_nonneg_left (add_le_add hf_s h2) hCl.le)
      exact hm_s.trans_eq (by ring)
  have hh3_le : spatialNorm n T (m + 3) h ≤ C_h3 * θ ^ (3 : ℕ) * spatialNorm n T m R := by
    have hsm := hsm3 T θ hθ1 R hR_cb.bounded
    simp only [spatialHolderNorm_zero_exp, add_zero] at hsm
    have hlin := (hlin3 hε0 hε1 (hb_cb4.mono (by omega : max (m + 3) 1 ≤ m + 4))
      (hf_cb4.mono (by omega : max (m + 3) 1 ≤ m + 4)) hb1_bd hh).2
    exact hh_pow 3 C_s3 C_l3 hC_s3 hC_l3 hsm.2 hb3_bd hlin
  have hh4_le : spatialNorm n T (m + 4) h ≤ C_h4 * θ ^ (4 : ℕ) * spatialNorm n T m R := by
    have hsm := hsm4 T θ hθ1 R hR_cb.bounded
    simp only [spatialHolderNorm_zero_exp, add_zero] at hsm
    have hlin := (hlin4 hε0 hε1 (hb_cb4.mono (by omega : max (m + 4) 1 ≤ m + 4))
      (hf_cb4.mono (by omega : max (m + 4) 1 ≤ m + 4)) hb1_bd hh).2
    exact hh_pow 4 C_s4 C_l4 hC_s4 hC_l4 hsm.2 hb4_bd hlin
  have hb0_bd : spatialNorm n T 0 (fun x t ↦ hamGradP H x
      (spatialGradVec (smoothedIterate K θ g u) x t)) ≤ M_b1 :=
    (spatialNorm_mono (hb_cb4.bounded.mono (by omega : 1 ≤ m + 4)) (Nat.zero_le 1)).trans hb1_bd
  have hcor2_res := (hcor2 hε0 hε1 hθ1 (hb_cb4.mono (by omega : m + 2 ≤ m + 4)) hR_cb hh).2
  have hcor3_res := (hcor3 hε0 hε1 hθ1 (hb_cb4.mono (by omega : m + 3 ≤ m + 4)) hR_cb hh).2
  have hθ2_le_3 : θ ^ ((m + 2 : ℕ) - m : ℝ) ≤ θ ^ (3 : ℝ) := by
    rw [show ((m + 2 : ℕ) : ℝ) - m = 2 by simp only [Nat.cast_add, Nat.cast_ofNat]; ring]
    exact Real.rpow_le_rpow_of_exponent_le hθ1 (by norm_num)
  have hθ3_eq : θ ^ ((m + 3 : ℕ) - m : ℝ) = θ ^ (3 : ℝ) := by
    congr 1; simp only [Nat.cast_add, Nat.cast_ofNat]; ring
  have hθ_nat3 : θ ^ (3 : ℕ) = θ ^ (3 : ℝ) := (Real.rpow_natCast θ 3).symm
  have hθ_nat4 : θ ^ (4 : ℕ) = θ ^ (4 : ℝ) := (Real.rpow_natCast θ 4).symm
  have hθ2_nat_le_3 : θ ^ (2 : ℕ) ≤ θ ^ (3 : ℝ) := by
    rw [← Real.rpow_natCast θ 2]
    exact Real.rpow_le_rpow_of_exponent_le hθ1 (by norm_num)
  have hθ3_nat_le_4 : θ ^ (3 : ℕ) ≤ θ ^ (4 : ℝ) := by
    rw [← Real.rpow_natCast θ 3]
    exact Real.rpow_le_rpow_of_exponent_le hθ1 (by norm_num)
  have hθ3_rpow_le_4 : θ ^ (3 : ℝ) ≤ θ ^ (4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hθ1 (by norm_num)
  have hRm_nn := spatialNorm_nonneg n T m R
  have hCh1_nn : 0 ≤ C_h1 :=
    add_nonneg (mul_nonneg hC_l1.le (add_nonneg hintK_nn (mul_nonneg hMb1_nn hintK_nn))) zero_le_one
  have hhNs : spatialHolderNorm n T (m + 3) σ h ≤
      C_hNs * ε ^ (-(1 + σ) / 2) * θ ^ (3 : ℝ) * spatialNorm n T m R := by
    have h1 := mul_le_mul_of_nonneg_right hθ2_le_3 hRm_nn
    have h2 : spatialNorm n T (m + 2) (fun x t ↦ hamGradP H x
          (spatialGradVec (smoothedIterate K θ g u) x t)) * spatialNorm n T 1 h ≤
        C_b * C_h1 * θ ^ (3 : ℝ) * spatialNorm n T m R := by
      have h20 := mul_le_mul hb2_bd hh1_le (spatialNorm_nonneg _ _ _ _)
        (mul_nonneg hCb_pos.le (pow_nonneg (by linarith) 2))
      have h21 : C_b * C_h1 * θ ^ (2 : ℕ) * spatialNorm n T m R ≤
          C_b * C_h1 * θ ^ (3 : ℝ) * spatialNorm n T m R :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hθ2_nat_le_3 (mul_nonneg hCb_pos.le hCh1_nn)) hRm_nn
      exact (h20.trans_eq (by ring)).trans h21
    have h3 : spatialNorm n T 0 (fun x t ↦ hamGradP H x
          (spatialGradVec (smoothedIterate K θ g u) x t)) * spatialNorm n T (m + 3) h ≤
        M_b1 * C_h3 * θ ^ (3 : ℝ) * spatialNorm n T m R :=
      (mul_le_mul hb0_bd hh3_le (spatialNorm_nonneg _ _ _ _) hMb1_nn).trans_eq
        (by rw [hθ_nat3]; ring)
    have hsum : θ ^ ((m + 2 : ℕ) - m : ℝ) * spatialNorm n T m R +
          spatialNorm n T (m + 2) (fun x t ↦ hamGradP H x
            (spatialGradVec (smoothedIterate K θ g u) x t)) * spatialNorm n T 1 h +
          spatialNorm n T 0 (fun x t ↦ hamGradP H x
            (spatialGradVec (smoothedIterate K θ g u) x t)) * spatialNorm n T (m + 3) h ≤
        (1 + C_b * C_h1 + M_b1 * C_h3) * (θ ^ (3 : ℝ) * spatialNorm n T m R) :=
      (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)
    have hfin := hcor2_res.trans (mul_le_mul_of_nonneg_left hsum
      (mul_nonneg hC_c2.le (Real.rpow_nonneg hε0.le _)))
    have hC_le : C_c2 * (1 + C_b * C_h1 + M_b1 * C_h3) ≤ C_hNs := by
      dsimp only [C_hNs]; linarith
    exact (hfin.trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hε0.le _))
        (Real.rpow_nonneg (by linarith) _)) hRm_nn)
  have hhN1s : spatialHolderNorm n T (m + 4) σ h ≤
      C_hN1s * ε ^ (-(1 + σ) / 2) * θ ^ (4 : ℝ) * spatialNorm n T m R := by
    have h1 := mul_le_mul_of_nonneg_right (hθ3_eq ▸ hθ3_rpow_le_4) hRm_nn
    have h2 : spatialNorm n T (m + 3) (fun x t ↦ hamGradP H x
          (spatialGradVec (smoothedIterate K θ g u) x t)) * spatialNorm n T 1 h ≤
        C_b * C_h1 * θ ^ (4 : ℝ) * spatialNorm n T m R := by
      have h20 := mul_le_mul hb3_bd hh1_le (spatialNorm_nonneg _ _ _ _)
        (mul_nonneg hCb_pos.le (pow_nonneg (by linarith) 3))
      have h21 : C_b * C_h1 * θ ^ (3 : ℕ) * spatialNorm n T m R ≤
          C_b * C_h1 * θ ^ (4 : ℝ) * spatialNorm n T m R :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hθ3_nat_le_4 (mul_nonneg hCb_pos.le hCh1_nn)) hRm_nn
      exact (h20.trans_eq (by ring)).trans h21
    have h3 : spatialNorm n T 0 (fun x t ↦ hamGradP H x
          (spatialGradVec (smoothedIterate K θ g u) x t)) * spatialNorm n T (m + 4) h ≤
        M_b1 * C_h4 * θ ^ (4 : ℝ) * spatialNorm n T m R :=
      (mul_le_mul hb0_bd hh4_le (spatialNorm_nonneg _ _ _ _) hMb1_nn).trans_eq
        (by rw [hθ_nat4]; ring)
    have hsum : θ ^ ((m + 3 : ℕ) - m : ℝ) * spatialNorm n T m R +
          spatialNorm n T (m + 3) (fun x t ↦ hamGradP H x
            (spatialGradVec (smoothedIterate K θ g u) x t)) * spatialNorm n T 1 h +
          spatialNorm n T 0 (fun x t ↦ hamGradP H x
            (spatialGradVec (smoothedIterate K θ g u) x t)) * spatialNorm n T (m + 4) h ≤
        (1 + C_b * C_h1 + M_b1 * C_h4) * (θ ^ (4 : ℝ) * spatialNorm n T m R) :=
      (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)
    have hfin := hcor3_res.trans (mul_le_mul_of_nonneg_left hsum
      (mul_nonneg hC_c3.le (Real.rpow_nonneg hε0.le _)))
    have hC_le : C_c3 * (1 + C_b * C_h1 + M_b1 * C_h4) ≤ C_hN1s := by
      dsimp only [C_hN1s]; linarith
    exact (hfin.trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hε0.le _))
        (Real.rpow_nonneg (by linarith) _)) hRm_nn)
  exact ⟨hh1_le, hhNs, hhN1s⟩

end

end

end Papers.arxiv_2611_15678
