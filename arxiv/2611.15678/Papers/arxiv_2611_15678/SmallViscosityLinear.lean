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

public import Papers.arxiv_2611_15678.BieleckiExistence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Small-Viscosity Linear Estimates (`Lemma 6.4` and `Corollary 6.6`)

This module proves the uniform-in-`ε` spatial `C_b^s` estimate for linear viscous transport-heat
equations (`lemma_6_4_linear_uniform`, `GGKTZ_revised.tex:1221`) and the spatial Hölder `C^{l+1, σ}`
gradient estimate (`corollary_6_6_linear_holder` and `corollary_6_6_step_holder`,
`GGKTZ_revised.tex:1364`):
- Exponentially damped barrier estimates (`linear_est_smooth_one`, `linear_est_smooth`) via
  `solvesViscousLin_spatialPartial`, the pointwise-in-time commutator trick, and
  `viscousLin_damped_max_principle`;
- Density-by-mollification passage using iterated finite differences (`finiteDiffList`,
  `abs_partialDerivAlpha_le_of_tendsto`);
- `lemma_6_4_linear_uniform` and `corollary_6_6_linear_holder`/`corollary_6_6_step_holder`.
-/

namespace Papers.arxiv_2611_15678

open Filter Finset InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Topology

public section

noncomputable section

private lemma bd_contDiff' {n : ℕ} {T : ℝ} {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasBoundedSpatialDerivs n T k w) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ContDiff ℝ (k : ℕ) (fun y ↦ w y t) :=
  ((hasBoundedSpatialDerivs_iff _).mp hw).1 t ht

private lemma mk_boundedSpatialDerivs {n : ℕ} {T : ℝ} {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hcd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ (k : ℕ) (fun y ↦ w y t))
    (hbd : ∃ M, ∀ α ∈ MultiIndex.degreeLeFinset n k, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialPartial α w x t‖ ≤ M) :
    HasBoundedSpatialDerivs n T k w :=
  (hasBoundedSpatialDerivs_iff w).mpr ⟨hcd, hbd⟩

private lemma bddAbove_holder_set' {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasFiniteSpatialHolder n T s σ w) (hσ : σ ≠ 0) :
    BddAbove (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s,
      ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
        r = ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ}) := by
  obtain ⟨H, hH⟩ := ((hasFiniteSpatialHolder_iff w).mp hw).2 hσ
  refine ⟨max H 0, ?_⟩
  rintro r (rfl | ⟨α, hα, x, y, t, ht, hxy, hle, rfl⟩)
  · exact le_max_right H 0
  · have hpos : 0 < ‖x - y‖ ^ σ := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) σ
    exact ((div_le_iff₀ hpos).mpr (hH α hα x y t ht hxy hle)).trans (le_max_left H 0)

theorem spatialHolderNorm_le_of_bounds {n : ℕ} {T σ S H : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (_hS0 : 0 ≤ S) (hH0 : 0 ≤ H) (hw : HasBoundedSpatialDerivs n T s w)
    (hS : spatialNorm n T s w ≤ S)
    (hH : σ ≠ 0 → ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x y : Euc n, ∀ t ∈ Set.Icc 0 T,
      x ≠ y → ‖x - y‖ ≤ 1 →
        ‖spatialPartial α w x t - spatialPartial α w y t‖ ≤ H * ‖x - y‖ ^ σ) :
    HasFiniteSpatialHolder n T s σ w ∧ spatialHolderNorm n T s σ w ≤ S + H := by
  have hfin : HasFiniteSpatialHolder n T s σ w :=
    (hasFiniteSpatialHolder_iff w).mpr ⟨hw, fun hσ ↦ ⟨H, hH hσ⟩⟩
  refine ⟨hfin, ?_⟩
  by_cases hσ : σ = 0
  · subst hσ; rw [spatialHolderNorm_zero_exp]; linarith
  · rw [spatialHolderNorm_pos_exp hσ]
    refine add_le_add hS (csSup_le (insert_nonempty 0 _) ?_)
    rintro r (rfl | ⟨α, hα, x, y, t, ht, hxy, hle, rfl⟩)
    · exact hH0
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) σ)).mpr
        (hH hσ α hα x y t ht hxy hle)

theorem norm_spatialPartial_diff_le_spatialHolderNorm {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasFiniteSpatialHolder n T s σ w) (hσ : σ ≠ 0) {α : MultiIndex n}
    (hα : α ∈ MultiIndex.degreeLeFinset n s) (x y : Euc n) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hle : ‖x - y‖ ≤ 1) :
    ‖spatialPartial α w x t - spatialPartial α w y t‖ ≤
      (spatialHolderNorm n T s σ w - spatialNorm n T s w) * ‖x - y‖ ^ σ := by
  have hsub_nn : 0 ≤ spatialHolderNorm n T s σ w - spatialNorm n T s w :=
    sub_nonneg.mpr (spatialNorm_le_spatialHolderNorm n T s σ w)
  by_cases hxy : x = y
  · subst hxy; rw [sub_self, norm_zero]
    exact mul_nonneg hsub_nn (Real.rpow_nonneg (norm_nonneg _) σ)
  · have hpos : 0 < ‖x - y‖ ^ σ := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) σ
    have hs := le_csSup (bddAbove_holder_set' hw hσ) (Or.inr ⟨α, hα, x, y, t, ht, hxy, hle, rfl⟩)
    rw [div_le_iff₀ hpos] at hs
    rw [spatialHolderNorm_pos_exp hσ]
    calc ‖spatialPartial α w x t - spatialPartial α w y t‖
        ≤ sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s,
            ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
              r = ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ}) *
            ‖x - y‖ ^ σ := hs
      _ = (spatialNorm n T s w +
            sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s,
              ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
                r = ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ}) -
            spatialNorm n T s w) * ‖x - y‖ ^ σ := by ring

/-! ### Classical Parabolic Combinators and Time Damping -/

theorem IsClassicalParabolicSol.neg {n : ℕ} {T : ℝ} (hT : 0 < T) {u : Euc n → ℝ → ℝ}
    (hu : IsClassicalParabolicSol n T u) :
    IsClassicalParabolicSol n T (fun x t ↦ -u x t) where
  cont := hu.cont.neg
  spatial_bd := (hu.spatial_bd.const_smul (-1 : ℝ)).congr fun _ _ _ ↦ by rw [neg_one_smul]
  diff_time := fun x t ht ↦ by
    have hsub : HasDerivWithinAt ((fun y s ↦ -u y s) x) (-timeDeriv T u x t) (Set.Icc 0 T) t :=
      (hu.diff_time x t ht).neg
    have htd := timeDeriv_eq_of_hasDerivWithinAt (h := fun y s ↦ -u y s) hT
      (Set.Ioc_subset_Icc_self ht) hsub
    rw [htd]; exact hsub

theorem timeDeriv_neg {n : ℕ} {T : ℝ} (hT : 0 < T) {u : Euc n → ℝ → ℝ}
    (hu : IsClassicalParabolicSol n T u) (x : Euc n) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    timeDeriv T (fun y s ↦ -u y s) x t = -timeDeriv T u x t :=
  timeDeriv_eq_of_hasDerivWithinAt (h := fun y s ↦ -u y s) hT (Set.Ioc_subset_Icc_self ht)
    ((hu.diff_time x t ht).neg :
      HasDerivWithinAt ((fun y s ↦ -u y s) x) (-timeDeriv T u x t) (Set.Icc 0 T) t)

theorem spatialGradVec_neg_pt {n : ℕ} {u : Euc n → ℝ → ℝ} {x : Euc n} {t : ℝ} :
    spatialGradVec (fun y s ↦ -u y s) x t = -spatialGradVec u x t := by
  ext i
  rw [PiLp.neg_apply, spatialGradVec_apply, spatialGradVec_apply,
    PaperLib.Analysis.PDE.partialDeriv_apply, PaperLib.Analysis.PDE.partialDeriv_apply,
    show (fun y ↦ -u y t) = -fun y ↦ u y t from rfl, fderiv_neg,
    neg_apply]

theorem laplacian_neg_pt {n : ℕ} {u : Euc n → ℝ} {x : Euc n} (hu : ContDiff ℝ (2 : ℕ) u) :
    Laplacian.laplacian (fun y ↦ -u y) x = -Laplacian.laplacian u x := by
  rw [laplacian_eq_sum_partialDeriv (w := fun y _ ↦ -u y) (t := 0) hu.neg x,
    laplacian_eq_sum_partialDeriv (w := fun y _ ↦ u y) (t := 0) hu x, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spatialPartial_def, spatialPartial_def]
  exact MultiIndex.partialDerivAlpha_neg (Pi.single i 2) u x

theorem HasBoundedSpatialDerivs.mul_exp_neg {n k : ℕ} {T : ℝ} (c : ℝ) {w : Euc n → ℝ → ℝ}
    (hw : HasBoundedSpatialDerivs n T k w) :
    HasBoundedSpatialDerivs n T k (fun x t ↦ Real.exp (-c * t) * w x t) := by
  have hcd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ (k : ℕ) (fun y ↦ Real.exp (-c * t) * w y t) :=
    fun t ht ↦ contDiff_const.mul (bd_contDiff' hw ht)
  refine mk_boundedSpatialDerivs hcd ⟨Real.exp (|c| * T) * spatialNorm n T k w, ?_⟩
  intro α hα x t ht
  have hdeg := MultiIndex.mem_degreeLeFinset_iff.mp hα
  have hcd_t := ((bd_contDiff' hw ht).of_le
    ((Nat.cast_le (α := WithTop ℕ∞)).mpr hdeg)).contDiffAt (x := x)
  have heq : spatialPartial α (fun y s ↦ Real.exp (-c * s) * w y s) x t =
      Real.exp (-c * t) * spatialPartial α w x t := by
    rw [spatialPartial_def, spatialPartial_def]
    simpa only [smul_eq_mul] using MultiIndex.partialDerivAlpha_const_smul α
      (Real.exp (-c * t)) (x := x) hcd_t
  rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-c * t) ≤ Real.exp (|c| * T) := by
    refine Real.exp_le_exp.mpr ?_
    calc -c * t ≤ |-c * t| := le_abs_self _
      _ = |c| * t := by rw [abs_mul, abs_neg, abs_of_nonneg ht.1]
      _ ≤ |c| * T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg c)
  have hnw := norm_spatialPartial_le hw hα x ht
  rw [Real.norm_eq_abs] at hnw
  exact mul_le_mul hexp hnw (abs_nonneg _) (Real.exp_pos _).le

theorem IsClassicalParabolicSol.mul_exp_neg {n : ℕ} {T : ℝ} (hT : 0 < T) (c : ℝ)
    {u : Euc n → ℝ → ℝ} (hu : IsClassicalParabolicSol n T u) :
    IsClassicalParabolicSol n T (fun x t ↦ Real.exp (-c * t) * u x t) where
  cont := (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul hu.cont
  spatial_bd := hu.spatial_bd.mul_exp_neg c
  diff_time := fun x t ht ↦ by
    have ht_cc := Set.Ioc_subset_Icc_self ht
    have hl : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul (-c)
    have hexp : HasDerivWithinAt (fun s ↦ Real.exp (-c * s)) (-c * Real.exp (-c * t))
        (Set.Icc 0 T) t := by
      simpa only [mul_comm] using (hl.exp.hasDerivWithinAt (s := Set.Icc 0 T))
    have hmul : HasDerivWithinAt ((fun y s ↦ Real.exp (-c * s) * u y s) x)
        (-c * Real.exp (-c * t) * u x t + Real.exp (-c * t) * timeDeriv T u x t)
        (Set.Icc 0 T) t :=
      hexp.mul (hu.diff_time x t ht)
    have htd := timeDeriv_eq_of_hasDerivWithinAt (h := fun y s ↦ Real.exp (-c * s) * u y s)
      hT ht_cc hmul
    rw [htd]; exact hmul

theorem spatialNorm_mul_exp_neg_le {n k : ℕ} {T c : ℝ} (hc : 0 ≤ c) {w : Euc n → ℝ → ℝ}
    (hw : HasBoundedSpatialDerivs n T k w) :
    spatialNorm n T k (fun y τ ↦ Real.exp (-c * τ) * w y τ) ≤ spatialNorm n T k w := by
  refine spatialNorm_le (spatialNorm_nonneg n T k w) fun α hα x t ht ↦ ?_
  have hdeg := MultiIndex.mem_degreeLeFinset_iff.mp hα
  have heq : spatialPartial α (fun y τ ↦ Real.exp (-c * τ) * w y τ) x t =
      Real.exp (-c * t) * spatialPartial α w x t := by
    rw [spatialPartial_def, spatialPartial_def]
    simpa only [smul_eq_mul] using MultiIndex.partialDerivAlpha_const_smul α (Real.exp (-c * t))
      (x := x) ((bd_contDiff' hw ht).of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr hdeg)).contDiffAt
  rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1, hc])
  have hnw := norm_spatialPartial_le hw hα x ht
  rw [Real.norm_eq_abs] at hnw
  calc Real.exp (-c * t) * |spatialPartial α w x t|
      ≤ 1 * |spatialPartial α w x t| := mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
    _ ≤ spatialNorm n T k w := by simpa using hnw

theorem timeDeriv_mul_exp_neg {n : ℕ} {T : ℝ} (hT : 0 < T) (c : ℝ) {u : Euc n → ℝ → ℝ}
    (hu : IsClassicalParabolicSol n T u) (x : Euc n) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    timeDeriv T (fun y s ↦ Real.exp (-c * s) * u y s) x t =
      Real.exp (-c * t) * (timeDeriv T u x t - c * u x t) := by
  have hl : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul (-c)
  have hexp : HasDerivWithinAt (fun s ↦ Real.exp (-c * s)) (-c * Real.exp (-c * t))
      (Set.Icc 0 T) t := by
    simpa only [mul_comm] using (hl.exp.hasDerivWithinAt (s := Set.Icc 0 T))
  have hmul : HasDerivWithinAt ((fun y s ↦ Real.exp (-c * s) * u y s) x)
      (-c * Real.exp (-c * t) * u x t + Real.exp (-c * t) * timeDeriv T u x t)
      (Set.Icc 0 T) t :=
    hexp.mul (hu.diff_time x t ht)
  rw [timeDeriv_eq_of_hasDerivWithinAt (h := fun y s ↦ Real.exp (-c * s) * u y s)
    hT (Set.Ioc_subset_Icc_self ht) hmul]
  ring

theorem spatialGradVec_mul_exp_neg {n : ℕ} {T : ℝ} (c : ℝ) {u : Euc n → ℝ → ℝ}
    (hu : HasBoundedSpatialDerivs n T 1 u) (x : Euc n) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    spatialGradVec (fun y s ↦ Real.exp (-c * s) * u y s) x t =
      Real.exp (-c * t) • spatialGradVec u x t := by
  have hdiff : DifferentiableAt ℝ (fun y ↦ u y t) x :=
    ((bd_contDiff' hu ht).differentiable (by norm_num)) x
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, spatialGradVec_apply, spatialGradVec_apply,
    PaperLib.Analysis.PDE.partialDeriv_apply, PaperLib.Analysis.PDE.partialDeriv_apply]
  have hf : (fun y ↦ Real.exp (-c * t) * u y t) = (Real.exp (-c * t)) • (fun y ↦ u y t) := rfl
  rw [hf, fderiv_const_smul hdiff, smul_apply, smul_eq_mul]

theorem laplacian_mul_exp_neg {n : ℕ} {T : ℝ} (c : ℝ) {u : Euc n → ℝ → ℝ}
    (hu : HasBoundedSpatialDerivs n T 2 u) (x : Euc n) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Laplacian.laplacian (fun y ↦ Real.exp (-c * t) * u y t) x =
      Real.exp (-c * t) * Laplacian.laplacian (fun y ↦ u y t) x := by
  have hcd2 := bd_contDiff' hu ht
  have hcd2' : ContDiff ℝ (2 : ℕ) (fun y ↦ Real.exp (-c * t) * u y t) := contDiff_const.mul hcd2
  rw [laplacian_eq_sum_partialDeriv (w := fun y _ ↦ Real.exp (-c * t) * u y t) (t := 0) hcd2' x,
    laplacian_eq_sum_partialDeriv (w := fun y _ ↦ u y t) (t := 0) hcd2 x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spatialPartial_def, spatialPartial_def]
  have hdeg : (MultiIndex.degree (Pi.single i 2) : ℕ) = 2 := by
    rw [MultiIndex.degree_def, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      fun j _ hj ↦ Pi.single_eq_of_ne hj 2, Pi.single_eq_same]
  have hcd_i : ContDiffAt ℝ (MultiIndex.degree (Pi.single i 2) : ℕ) (fun y ↦ u y t) x := by
    rw [hdeg]; exact hcd2.contDiffAt
  simpa only [smul_eq_mul] using MultiIndex.partialDerivAlpha_const_smul (Pi.single i 2)
    (Real.exp (-c * t)) (x := x) hcd_i

theorem laplacian_sub_pt {n : ℕ} {u v : Euc n → ℝ} {x : Euc n}
    (hu : ContDiff ℝ (2 : ℕ) u) (hv : ContDiff ℝ (2 : ℕ) v) :
    Laplacian.laplacian (fun y ↦ u y - v y) x =
      Laplacian.laplacian u x - Laplacian.laplacian v x := by
  rw [laplacian_eq_sum_partialDeriv (w := fun y _ ↦ u y - v y) (t := 0) (hu.sub hv) x,
    laplacian_eq_sum_partialDeriv (w := fun y _ ↦ u y) (t := 0) hu x,
    laplacian_eq_sum_partialDeriv (w := fun y _ ↦ v y) (t := 0) hv x, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spatialPartial_def, spatialPartial_def, spatialPartial_def]
  have hdeg : (MultiIndex.degree (Pi.single i 2) : ℕ) = 2 := by
    rw [MultiIndex.degree_def, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      fun j _ hj ↦ Pi.single_eq_of_ne hj 2, Pi.single_eq_same]
  exact MultiIndex.partialDerivAlpha_sub (Pi.single i 2)
    (by rw [hdeg]; exact hu.contDiffAt) (by rw [hdeg]; exact hv.contDiffAt)

theorem SolvesViscousLin.congr_sol {n : ℕ} {T ε : ℝ} (hT : 0 < T)
    {b₁ b₂ : Euc n → ℝ → Euc n} {f₁ f₂ h₁ h₂ : Euc n → ℝ → ℝ}
    (hs : SolvesViscousLin n T ε b₁ f₁ h₁)
    (hh_eq : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, h₁ x t = h₂ x t)
    (hb_eq : ∀ x : Euc n, ∀ t ∈ Set.Ioc 0 T, b₁ x t = b₂ x t)
    (hf_eq : ∀ x : Euc n, ∀ t ∈ Set.Ioc 0 T, f₁ x t = f₂ x t) :
    SolvesViscousLin n T ε b₂ f₂ h₂ where
  classical :=
    { cont := hs.classical.cont.congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦ (hh_eq x t ht).symm
      spatial_bd := hs.classical.spatial_bd.congr hh_eq
      diff_time := fun x t ht ↦ by
        have ht_cc := Set.Ioc_subset_Icc_self ht
        have hdw := (hs.classical.diff_time x t ht).congr
          (fun s hs_mem ↦ (hh_eq x s hs_mem).symm) (hh_eq x t ht_cc).symm
        rwa [← timeDeriv_eq_of_hasDerivWithinAt hT ht_cc hdw] at hdw }
  init_zero := fun x ↦ by rw [← hh_eq x 0 ⟨le_rfl, hT.le⟩, hs.init_zero x]
  eq_pde := fun x t ht ↦ by
    have ht_cc := Set.Ioc_subset_Icc_self ht
    have hdw := (hs.classical.diff_time x t ht).congr
      (fun s hs_mem ↦ (hh_eq x s hs_mem).symm) (hh_eq x t ht_cc).symm
    have htd := timeDeriv_eq_of_hasDerivWithinAt hT ht_cc hdw
    have hslice : (fun y ↦ h₂ y t) = fun y ↦ h₁ y t :=
      funext fun y ↦ (hh_eq y t ht_cc).symm
    have hgrad : spatialGradVec h₂ x t = spatialGradVec h₁ x t := by
      rw [spatialGradVec_def, spatialGradVec_def, hslice]
    have hlapl : Laplacian.laplacian (fun y ↦ h₂ y t) x =
        Laplacian.laplacian (fun y ↦ h₁ y t) x := by rw [hslice]
    rw [htd, hgrad, hlapl, ← hb_eq x t ht, ← hf_eq x t ht]
    exact hs.eq_pde x t ht

theorem SolvesViscousLin.sub {n : ℕ} {T ε : ℝ} (hT : 0 < T)
    {f₁ f₂ h₁ h₂ : Euc n → ℝ → ℝ} {drift : Euc n → ℝ → Euc n}
    (hh₁ : SolvesViscousLin n T ε drift f₁ h₁)
    (hh₂ : SolvesViscousLin n T ε drift f₂ h₂) :
    SolvesViscousLin n T ε drift (fun x t ↦ f₁ x t - f₂ x t) (fun x t ↦ h₁ x t - h₂ x t) where
  classical := hh₁.classical.sub hT hh₂.classical
  init_zero := fun x ↦ by simp [hh₁.init_zero x, hh₂.init_zero x]
  eq_pde := fun x t ht ↦ by
    have ht_cc := Set.Ioc_subset_Icc_self ht
    have hcd₁ := bd_contDiff' hh₁.classical.spatial_bd ht_cc
    have hcd₂ := bd_contDiff' hh₂.classical.spatial_bd ht_cc
    have hd₁ : DifferentiableAt ℝ (fun y ↦ h₁ y t) x :=
      (hcd₁.differentiable (by norm_num)) x
    have hd₂ : DifferentiableAt ℝ (fun y ↦ h₂ y t) x :=
      (hcd₂.differentiable (by norm_num)) x
    rw [timeDeriv_sub hT hh₁.classical hh₂.classical x ht,
      spatialGradVec_sub_pt hd₁ hd₂, laplacian_sub_pt hcd₁ hcd₂, inner_sub_right]
    linarith [hh₁.eq_pde x t ht, hh₂.eq_pde x t ht]

/-! ### Higher Spatial Differentiation of Linear Equations -/

theorem HasContBoundedSpatialDerivs.partial {n : ℕ} {T : ℝ} {r : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (k : ℕ) (β : MultiIndex n), β.degree = k → ∀ {w : Euc n → ℝ → F},
      HasContBoundedSpatialDerivs n T (r + k) w →
      HasContBoundedSpatialDerivs n T r (spatialPartial β w)
  | 0, β, hβ, w, hw => by
    have hβ0 := multiIndex_eq_zero_of_degree_eq_zero hβ
    subst hβ0
    refine hw.congr fun x t _ ↦ ?_
    rw [spatialPartial_zero]
  | k + 1, β, hβ, w, hw => by
    obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ β.degree)
    let β' : MultiIndex n := β - Pi.single i 1
    have hβ_eq : β' + Pi.single i 1 = β := sub_single_add_single hi
    have hβ'_deg : β'.degree = k := by
      have hs := congrArg MultiIndex.degree hβ_eq
      rw [degree_add_eq, degree_single_one (d := n) i] at hs
      omega
    have hw1 : HasContBoundedSpatialDerivs n T (r + k) (spatialPartial (Pi.single i 1) w) :=
      (hw.mono (by omega : r + k + 1 ≤ r + (k + 1))).partial_single i
    have hind := HasContBoundedSpatialDerivs.partial k β' hβ'_deg hw1
    refine hind.congr fun x t ht ↦ ?_
    have hcd := (bd_contDiff' hw.bounded ht).of_le
      ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega : β'.degree + 1 ≤ r + (k + 1)))
    rw [spatialPartial_def, spatialPartial_def, ← hβ_eq,
      MultiIndex.partialDerivAlpha_add_single_inner β' i hcd.contDiffAt]
    congr 1; funext y; exact spatialPartial_single_one i w y t

theorem spatialPartial_spatialGradVec_comm {n s : ℕ} {T : ℝ} {h : Euc n → ℝ → ℝ}
    (hh : HasBoundedSpatialDerivs n T (s + 1) h) {β : MultiIndex n}
    (hβ : β ∈ MultiIndex.degreeLeFinset n s) (x : Euc n) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    spatialPartial β (spatialGradVec h) x t = spatialGradVec (spatialPartial β h) x t := by
  have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
  have hcd : ContDiff ℝ ((β.degree + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ h y t) :=
    (bd_contDiff' hh ht).of_le
      ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega : β.degree + 1 ≤ s + 1))
  ext i
  rw [spatialPartial_spatialGradVec β hcd x]
  dsimp only
  have hsp_fun : (fun y ↦ spatialPartial β h y t) = β.partialDerivAlpha (fun y ↦ h y t) :=
    funext fun y ↦ spatialPartial_def β h y t
  rw [spatialGradVec_apply, PaperLib.Analysis.PDE.partialDeriv_apply, spatialPartial_def,
    hsp_fun]
  exact MultiIndex.partialDerivAlpha_add_single β i hcd.contDiffAt

theorem solvesViscousLin_spatialPartial {n s : ℕ} {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {b : Euc n → ℝ → Euc n} {f h : Euc n → ℝ → ℝ}
    (hb : HasContBoundedSpatialDerivs n T (s + 1) b)
    (hf : HasContBoundedSpatialDerivs n T (s + 1) f)
    (hh : SolvesViscousLin n T ε b f h)
    (hh_cb : HasContBoundedSpatialDerivs n T (s + 2) h)
    {β : MultiIndex n} (hβ : β ∈ MultiIndex.degreeLeFinset n s) :
    SolvesViscousLin n T ε b
      (fun x t ↦ spatialPartial β f x t -
        spatialCommutator (innerSL ℝ) β b (spatialGradVec h) x t)
      (spatialPartial β h) := by
  have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
  let Γ : Euc n → ℝ → ℝ := fun y τ ↦ f y τ - inner ℝ (b y τ) (spatialGradVec h y τ)
  have hΓ_cb : HasContBoundedSpatialDerivs n T (s + 1) Γ :=
    hf.sub (hb.inner_prod hh_cb.spatialGradVec)
  have hb_hol : HasFiniteSpatialHolder n T 0 (1 / 2) b :=
    HasFiniteSpatialHolder.of_bounded_succ (hb.bounded.mono (by omega)) (by norm_num) (by norm_num)
  have hf_hol : HasFiniteSpatialHolder n T 0 (1 / 2) f :=
    HasFiniteSpatialHolder.of_bounded_succ (hf.bounded.mono (by omega)) (by norm_num) (by norm_num)
  have heq_h : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, h x t = heatMildSol ε Γ x t :=
    solvesViscousLin_eq_heatMildSol hT hε (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      hb.cont_zero (fun x t ht ↦ norm_le_spatialNorm hb.bounded x ht) hb_hol
      hf.cont_zero hf_hol hh
  have hβ' : β ∈ MultiIndex.degreeLeFinset n (s + 1) :=
    MultiIndex.mem_degreeLeFinset_iff.mpr (by omega)
  have heq_hm : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      heatMildSol ε (spatialPartial β Γ) x t = spatialPartial β h x t := fun x t ht ↦ by
    have hslice : (fun y ↦ h y t) = fun y ↦ heatMildSol ε Γ y t := funext fun y ↦ heq_h y t ht
    rw [spatialPartial_def, hslice, ← spatialPartial_def,
      partialDerivAlpha_heatMildSol hT hε hΓ_cb.bounded (fun γ hγ ↦ hΓ_cb.cont_partial hγ)
        β hβ' x t ht]
  have hΓβ_cb : HasContBoundedSpatialDerivs n T 1 (spatialPartial β Γ) :=
    HasContBoundedSpatialDerivs.partial β.degree β rfl (hΓ_cb.mono (by omega))
  have hΓβ_hol : HasFiniteSpatialHolder n T 0 (1 / 2) (spatialPartial β Γ) :=
    HasFiniteSpatialHolder.of_bounded_succ hΓβ_cb.bounded (by norm_num) (by norm_num)
  have hhm_sol : SolvesViscousLin n T ε (fun _ _ ↦ 0) (spatialPartial β Γ)
      (heatMildSol ε (spatialPartial β Γ)) :=
    heatMildSol_isClassical_of_holder hT hε (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      hΓβ_cb.cont_zero hΓβ_hol
  have hzero_sol := hhm_sol.congr_sol hT heq_hm (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  refine
    { classical := hzero_sol.classical
      init_zero := hzero_sol.init_zero
      eq_pde := fun x t ht ↦ ?_ }
  have ht_cc := Set.Ioc_subset_Icc_self ht
  have hpde := hzero_sol.eq_pde x t ht
  rw [inner_zero_left, add_zero] at hpde
  have hcd_f := (bd_contDiff' hf.bounded ht_cc).of_le
    ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega : β.degree ≤ s + 1))
  have hcd_in : ContDiffAt ℝ (β.degree : ℕ)
      (fun y ↦ inner ℝ (b y t) (spatialGradVec h y t)) x :=
    ((bd_contDiff' (hb.inner_prod hh_cb.spatialGradVec).bounded ht_cc).of_le
      ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega : β.degree ≤ s + 1))).contDiffAt
  have hΓ_sub : spatialPartial β Γ x t = spatialPartial β f x t -
      spatialPartial β (fun y τ ↦ inner ℝ (b y τ) (spatialGradVec h y τ)) x t := by
    rw [spatialPartial_def, spatialPartial_def, spatialPartial_def]
    exact MultiIndex.partialDerivAlpha_sub β hcd_f.contDiffAt hcd_in
  have hcomm : spatialPartial β (fun y τ ↦ inner ℝ (b y τ) (spatialGradVec h y τ)) x t =
      inner ℝ (b x t) (spatialGradVec (spatialPartial β h) x t) +
        spatialCommutator (innerSL ℝ) β b (spatialGradVec h) x t := by
    have hin_eq : (fun y τ ↦ inner ℝ (b y τ) (spatialGradVec h y τ)) =
        fun y τ ↦ (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ) (b y τ) (spatialGradVec h y τ) :=
      funext fun y ↦ funext fun τ ↦ (innerSL_apply_apply ℝ (b y τ) (spatialGradVec h y τ)).symm
    rw [hin_eq, ← spatialPartial_spatialGradVec_comm (hh_cb.bounded.mono (by omega)) hβ x ht_cc,
      spatialCommutator_def, innerSL_apply_apply]; ring
  linarith

/-! ### Damped Commutator Bound and Smooth Linear Estimate -/

private lemma commutator_mul_exp_neg_le (n s : ℕ) (hs : 1 ≤ s) :
    ∃ C > 0, ∀ {T c : ℝ} {b : Euc n → ℝ → Euc n} {w : Euc n → ℝ → ℝ},
      HasBoundedSpatialDerivs n T s b →
      HasBoundedSpatialDerivs n T (s + 1) w →
      HasBoundedSpatialDerivs n T (s + 1) (fun y τ ↦ Real.exp (-c * τ) * w y τ) →
      ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
        Real.exp (-c * t) * |spatialCommutator (innerSL ℝ) α b (spatialGradVec w) x t| ≤
          C * (spatialNorm n T 1 b * spatialNorm n T s (fun y τ ↦ Real.exp (-c * τ) * w y τ) +
            spatialNorm n T s b * spatialNorm n T 1 (fun y τ ↦ Real.exp (-c * τ) * w y τ)) := by
  obtain ⟨C, hC, hcm⟩ := spatialNorm_commutator_inner_le n s hs
  refine ⟨C, hC, fun {T c b w} hb hw hwc α hα x t ht ↦ ?_⟩
  let wc : Euc n → ℝ → ℝ := fun y τ ↦ Real.exp (-c * τ) * w y τ
  let bt : Euc n → ℝ → Euc n := fun y _ ↦ b y t
  let wt : Euc n → ℝ → ℝ := fun y _ ↦ Real.exp (-c * t) * w y t
  have hbt_bd : HasBoundedSpatialDerivs n 0 s bt := by
    refine mk_boundedSpatialDerivs (fun _ _ ↦ (bd_contDiff' hb ht).of_le le_rfl)
      ⟨spatialNorm n T s b, fun γ hγ y τ _ ↦ ?_⟩
    have heq : spatialPartial γ bt y τ = spatialPartial γ b y t := by
      rw [spatialPartial_def, spatialPartial_def]
    rw [heq]; exact norm_spatialPartial_le hb hγ y ht
  have hwt_bd : HasBoundedSpatialDerivs n 0 (s + 1) wt := by
    have hcd : ∀ τ ∈ Set.Icc (0 : ℝ) 0,
        ContDiff ℝ ((s + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ wt y τ) :=
      fun _ _ ↦ contDiff_const.mul (bd_contDiff' hw ht)
    refine mk_boundedSpatialDerivs hcd ⟨spatialNorm n T (s + 1) wc, fun γ hγ y τ _ ↦ ?_⟩
    have heq : spatialPartial γ wt y τ = spatialPartial γ wc y t := by
      rw [spatialPartial_def, spatialPartial_def]
    rw [heq]; exact norm_spatialPartial_le hwc hγ y ht
  have hbd := hcm (0 : ℝ) hbt_bd hwt_bd α hα x (0 : ℝ) ⟨le_rfl, le_rfl⟩
  have hbt_norm : ∀ k ≤ s, spatialNorm n 0 k bt ≤ spatialNorm n T k b := fun k hk ↦
    spatialNorm_le (spatialNorm_nonneg n T k b) fun γ hγ y τ _ ↦ by
      have heq : spatialPartial γ bt y τ = spatialPartial γ b y t := by
        rw [spatialPartial_def, spatialPartial_def]
      rw [heq]; exact norm_spatialPartial_le (hb.mono hk) hγ y ht
  have hwt_norm : ∀ k ≤ s + 1, spatialNorm n 0 k wt ≤ spatialNorm n T k wc := fun k hk ↦
    spatialNorm_le (spatialNorm_nonneg n T k wc) fun γ hγ y τ _ ↦ by
      have heq : spatialPartial γ wt y τ = spatialPartial γ wc y t := by
        rw [spatialPartial_def, spatialPartial_def]
      rw [heq]; exact norm_spatialPartial_le (hwc.mono hk) hγ y ht
  have hcm_eq : spatialCommutator (innerSL ℝ) α bt (spatialGradVec wt) x 0 =
      Real.exp (-c * t) * spatialCommutator (innerSL ℝ) α b (spatialGradVec w) x t := by
    have hdeg := MultiIndex.mem_degreeLeFinset_iff.mp hα
    have hgw_cd : ContDiffAt ℝ (α.degree : ℕ) (fun y ↦ spatialGradVec w y t) x :=
      ((bd_contDiff' hw.spatialGradVec ht).of_le
        ((Nat.cast_le (α := WithTop ℕ∞)).mpr hdeg)).contDiffAt
    have hbin_cd : ContDiffAt ℝ (α.degree : ℕ)
        (fun y ↦ (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ) (b y t) (spatialGradVec w y t)) x :=
      ((bd_contDiff' (hb.bilinear (innerSL ℝ) hw.spatialGradVec) ht).of_le
        ((Nat.cast_le (α := WithTop ℕ∞)).mpr hdeg)).contDiffAt
    have hwt_grad : ∀ y : Euc n,
        spatialGradVec wt y 0 = Real.exp (-c * t) • spatialGradVec w y t := fun y ↦ by
      have hdy : DifferentiableAt ℝ (fun z ↦ w z t) y :=
        ((bd_contDiff' hw ht).differentiable (by norm_num)) y
      ext i
      rw [PiLp.smul_apply, smul_eq_mul, spatialGradVec_apply, spatialGradVec_apply,
        PaperLib.Analysis.PDE.partialDeriv_apply, PaperLib.Analysis.PDE.partialDeriv_apply]
      have hf : (fun z ↦ wt z 0) = (Real.exp (-c * t)) • (fun z ↦ w z t) := rfl
      rw [hf, fderiv_const_smul hdy, smul_apply, smul_eq_mul]
    rw [spatialCommutator_def, spatialCommutator_def]
    have h1 : spatialPartial α (fun y τ ↦ (innerSL ℝ) (bt y τ) (spatialGradVec wt y τ)) x 0 =
        Real.exp (-c * t) *
          spatialPartial α (fun y τ ↦ (innerSL ℝ) (b y τ) (spatialGradVec w y τ)) x t := by
      rw [spatialPartial_def, spatialPartial_def]
      have hfun : (fun y ↦ (innerSL ℝ) (bt y 0) (spatialGradVec wt y 0)) =
          fun y ↦ (Real.exp (-c * t)) • ((innerSL ℝ) (b y t) (spatialGradVec w y t)) := by
        funext y; rw [show bt y 0 = b y t from rfl, hwt_grad y, map_smul, smul_eq_mul]
      rw [hfun]
      simpa only [smul_eq_mul] using
        MultiIndex.partialDerivAlpha_const_smul α (Real.exp (-c * t)) hbin_cd
    have h2 : (innerSL ℝ) (bt x 0) (spatialPartial α (spatialGradVec wt) x 0) =
        Real.exp (-c * t) * (innerSL ℝ) (b x t) (spatialPartial α (spatialGradVec w) x t) := by
      rw [show bt x 0 = b x t from rfl, spatialPartial_def, spatialPartial_def]
      have hfun : (fun y ↦ spatialGradVec wt y 0) =
          fun y ↦ Real.exp (-c * t) • spatialGradVec w y t := funext hwt_grad
      rw [hfun, MultiIndex.partialDerivAlpha_const_smul α (Real.exp (-c * t)) hgw_cd,
        map_smul, smul_eq_mul]
    rw [h1, h2]; ring
  rw [hcm_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at hbd
  refine hbd.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact add_le_add
    (mul_le_mul (hbt_norm 1 hs) (hwt_norm s (Nat.le_succ s)) (spatialNorm_nonneg _ _ _ _)
      (spatialNorm_nonneg _ _ _ _))
    (mul_le_mul (hbt_norm s le_rfl) (hwt_norm 1 (by omega)) (spatialNorm_nonneg _ _ _ _)
      (spatialNorm_nonneg _ _ _ _))

private lemma damped_max_step {n s : ℕ} (hs : 1 ≤ s) {T M c B_extra : ℝ} (hT : 0 < T)
    (_hM : 0 ≤ M) (hc : 0 < c) (hB_nn : 0 ≤ B_extra) {ε : ℝ} (hε : 0 < ε)
    {b : Euc n → ℝ → Euc n} {f h : Euc n → ℝ → ℝ}
    (hb : HasContBoundedSpatialDerivs n T (s + 1) b)
    (hf : HasContBoundedSpatialDerivs n T (s + 1) f)
    (hM_bd : spatialNorm n T 1 b ≤ M)
    (hh : SolvesViscousLin n T ε b f h)
    (hh_cb : HasContBoundedSpatialDerivs n T (s + 2) h)
    (hcm : ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      Real.exp (-c * t) * |spatialCommutator (innerSL ℝ) α b (spatialGradVec h) x t| ≤
        (c / 2) * spatialNorm n T s (fun y τ ↦ Real.exp (-c * τ) * h y τ) + B_extra) :
    spatialNorm n T s h ≤ (2 / c) * Real.exp (c * T) * (spatialNorm n T s f + B_extra) := by
  let hc_fun : Euc n → ℝ → ℝ := fun y τ ↦ Real.exp (-c * τ) * h y τ
  have hhc_bd : HasBoundedSpatialDerivs n T (s + 2) hc_fun := hh_cb.bounded.mul_exp_neg c
  let W : ℝ := spatialNorm n T s hc_fun
  have hW_nn : 0 ≤ W := spatialNorm_nonneg n T s hc_fun
  let B_rhs : ℝ := spatialNorm n T s f + B_extra
  have hBrhs_nn : 0 ≤ B_rhs := add_nonneg (spatialNorm_nonneg _ _ _ _) hB_nn
  let C_f : ℝ := B_rhs + (c / 2) * W
  have hCf_nn : 0 ≤ C_f := add_nonneg hBrhs_nn (mul_nonneg (by positivity) hW_nn)
  have hW_le : W ≤ C_f / c := by
    refine spatialNorm_le (div_nonneg hCf_nn hc.le) fun α hα x t ht ↦ ?_
    have hdeg := MultiIndex.mem_degreeLeFinset_iff.mp hα
    have hsp := solvesViscousLin_spatialPartial hT hε hb hf hh hh_cb hα
    let u_α : Euc n → ℝ → ℝ := fun y τ ↦ Real.exp (-c * τ) * spatialPartial α h y τ
    have hu_cl : IsClassicalParabolicSol n T u_α := hsp.classical.mul_exp_neg hT c
    have hu_init : ∀ y : Euc n, u_α y 0 ≤ 0 := fun y ↦ by
      dsimp only [u_α]; rw [hsp.init_zero y, mul_zero]
    have hnu_init : ∀ y : Euc n, -u_α y 0 ≤ 0 := fun y ↦ by
      dsimp only [u_α]; rw [hsp.init_zero y, mul_zero, neg_zero]
    have hpde_abs : ∀ y : Euc n, ∀ τ ∈ Set.Ioc 0 T,
        |timeDeriv T u_α y τ + c * u_α y τ + inner ℝ (b y τ) (spatialGradVec u_α y τ) -
          ε * Laplacian.laplacian (fun z ↦ u_α z τ) y| ≤ C_f := fun y τ hτ ↦ by
      have hτ_cc := Set.Ioc_subset_Icc_self hτ
      have hlin := hsp.eq_pde y τ hτ
      have htd := timeDeriv_mul_exp_neg hT c hsp.classical y hτ
      have hg := spatialGradVec_mul_exp_neg c (hsp.classical.spatial_bd.mono (by norm_num)) y hτ_cc
      have hl := laplacian_mul_exp_neg c hsp.classical.spatial_bd y hτ_cc
      have heq : timeDeriv T u_α y τ + c * u_α y τ + inner ℝ (b y τ) (spatialGradVec u_α y τ) -
            ε * Laplacian.laplacian (fun z ↦ u_α z τ) y =
          Real.exp (-c * τ) * (spatialPartial α f y τ -
            spatialCommutator (innerSL ℝ) α b (spatialGradVec h) y τ) := by
        dsimp only [u_α]
        rw [htd, hg, hl, inner_smul_right, ← hlin]; ring
      rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-c * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hτ.1.le, hc])
      have hf_le : Real.exp (-c * τ) * |spatialPartial α f y τ| ≤ spatialNorm n T s f := by
        have hnf := norm_spatialPartial_le (hf.bounded.mono (by omega)) hα y hτ_cc
        rw [Real.norm_eq_abs] at hnf
        calc Real.exp (-c * τ) * |spatialPartial α f y τ|
            ≤ 1 * |spatialPartial α f y τ| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
          _ ≤ spatialNorm n T s f := by simpa using hnf
      have hcm_le := hcm α hα y τ hτ_cc
      calc Real.exp (-c * τ) *
              |spatialPartial α f y τ - spatialCommutator (innerSL ℝ) α b (spatialGradVec h) y τ|
          ≤ Real.exp (-c * τ) * (|spatialPartial α f y τ| +
              |spatialCommutator (innerSL ℝ) α b (spatialGradVec h) y τ|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_pos _).le
        _ = Real.exp (-c * τ) * |spatialPartial α f y τ| +
              Real.exp (-c * τ) * |spatialCommutator (innerSL ℝ) α b (spatialGradVec h) y τ| := by
            ring
        _ ≤ spatialNorm n T s f + ((c / 2) * W + B_extra) := add_le_add hf_le hcm_le
        _ = C_f := by dsimp only [C_f, B_rhs]; ring
    have hpos := viscousLin_damped_max_principle hT hε.le hc le_rfl hCf_nn hu_cl
      (fun y τ hτ ↦ (norm_le_spatialNorm (hb.bounded.mono (by omega)) y hτ).trans hM_bd)
      hu_init (fun y τ hτ ↦ (le_abs_self _).trans (hpde_abs y τ hτ)) x t ht
    have hneg := viscousLin_damped_max_principle hT hε.le hc le_rfl hCf_nn (hu_cl.neg hT)
      (fun y τ hτ ↦ (norm_le_spatialNorm (hb.bounded.mono (by omega)) y hτ).trans hM_bd)
      hnu_init (fun y τ hτ ↦ by
        have hτ_cc := Set.Ioc_subset_Icc_self hτ
        have hcd2 := bd_contDiff' hu_cl.spatial_bd hτ_cc
        rw [timeDeriv_neg hT hu_cl y hτ, spatialGradVec_neg_pt, laplacian_neg_pt hcd2,
          inner_neg_right]
        have heq_neg : -timeDeriv T u_α y τ + c * -u_α y τ +
              -inner ℝ (b y τ) (spatialGradVec u_α y τ) -
              ε * -Laplacian.laplacian (fun z ↦ u_α z τ) y =
            -(timeDeriv T u_α y τ + c * u_α y τ + inner ℝ (b y τ) (spatialGradVec u_α y τ) -
              ε * Laplacian.laplacian (fun z ↦ u_α z τ) y) := by ring
        rw [heq_neg]
        exact (neg_le_abs _).trans (hpde_abs y τ hτ)) x t ht
    have hsp_eq : spatialPartial α hc_fun x t = u_α x t := by
      dsimp only [hc_fun, u_α]; rw [spatialPartial_def, spatialPartial_def]
      exact MultiIndex.partialDerivAlpha_const_smul α (Real.exp (-c * t))
        ((bd_contDiff' (hh_cb.bounded.mono (Nat.le_succ (s + 1))) ht).of_le
          ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega : α.degree ≤ s + 1))).contDiffAt
    rw [hsp_eq, Real.norm_eq_abs]
    rw [max_eq_right (div_nonneg hCf_nn hc.le)] at hpos hneg
    exact abs_le.mpr ⟨by linarith, hpos⟩
  have hW_bd : W ≤ (2 / c) * B_rhs := by
    have h' : W ≤ B_rhs / c + (1 / 2) * W := by
      calc W ≤ (B_rhs + (c / 2) * W) / c := hW_le
        _ = B_rhs / c + (1 / 2) * W := by field_simp
    have h_alg : 2 * (B_rhs / c) = (2 / c) * B_rhs := by ring
    linarith
  refine spatialNorm_le (by positivity) fun α hα x t ht ↦ ?_
  have hdeg := MultiIndex.mem_degreeLeFinset_iff.mp hα
  have hsp_eq : spatialPartial α hc_fun x t = Real.exp (-c * t) * spatialPartial α h x t := by
    rw [spatialPartial_def, spatialPartial_def]
    exact MultiIndex.partialDerivAlpha_const_smul α (Real.exp (-c * t))
      ((bd_contDiff' (hh_cb.bounded.mono (Nat.le_succ (s + 1))) ht).of_le
        ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega : α.degree ≤ s + 1))).contDiffAt
  have hnw := norm_spatialPartial_le (hhc_bd.mono (by omega : s ≤ s + 2)) hα x ht
  rw [hsp_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at hnw
  rw [Real.norm_eq_abs]
  have h_pos_mul := mul_le_mul_of_nonneg_left (hnw.trans hW_bd) (Real.exp_pos (c * t)).le
  have hexp_cancel : Real.exp (c * t) * (Real.exp (-c * t) * |spatialPartial α h x t|) =
      |spatialPartial α h x t| := by
    rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hexp_cancel] at h_pos_mul
  calc |spatialPartial α h x t|
      ≤ Real.exp (c * t) * ((2 / c) * B_rhs) := h_pos_mul
    _ ≤ Real.exp (c * T) * ((2 / c) * B_rhs) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hc.le))
          (mul_nonneg (by positivity) hBrhs_nn)
    _ = (2 / c) * Real.exp (c * T) * B_rhs := by ring

theorem linear_est_smooth_one (n : ℕ) {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {b : Euc n → ℝ → Euc n} {f h : Euc n → ℝ → ℝ},
      HasContBoundedSpatialDerivs n T 2 b →
      HasContBoundedSpatialDerivs n T 2 f →
      spatialNorm n T 1 b ≤ M →
      SolvesViscousLin n T ε b f h →
      HasContBoundedSpatialDerivs n T 3 h →
      spatialNorm n T 1 h ≤ C * spatialNorm n T 1 f := by
  obtain ⟨C_cm, hC_cm, hcm⟩ := commutator_mul_exp_neg_le n 1 le_rfl
  let c₁ : ℝ := 4 * C_cm * (M + 1)
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨(2 / c₁) * Real.exp (c₁ * T), by positivity, fun {ε} hε {b f h} hb hf hM_bd hh hh_cb ↦ ?_⟩
  have hcm' : ∀ α ∈ MultiIndex.degreeLeFinset n 1, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      Real.exp (-c₁ * t) * |spatialCommutator (innerSL ℝ) α b (spatialGradVec h) x t| ≤
        (c₁ / 2) * spatialNorm n T 1 (fun y τ ↦ Real.exp (-c₁ * τ) * h y τ) + 0 := by
    intro α hα x t ht
    have hsub := hcm (c := c₁) (hb.bounded.mono (by omega)) (hh_cb.bounded.mono (by omega))
      ((hh_cb.bounded.mul_exp_neg c₁).mono (by omega)) α hα x t ht
    rw [add_zero]
    have hnn := spatialNorm_nonneg n T 1 (fun y τ ↦ Real.exp (-c₁ * τ) * h y τ)
    calc Real.exp (-c₁ * t) * |spatialCommutator (innerSL ℝ) α b (spatialGradVec h) x t|
        ≤ C_cm * (spatialNorm n T 1 b * spatialNorm n T 1 (fun y τ ↦ Real.exp (-c₁ * τ) * h y τ) +
            spatialNorm n T 1 b * spatialNorm n T 1 (fun y τ ↦ Real.exp (-c₁ * τ) * h y τ)) :=
          hsub
      _ = 2 * C_cm * spatialNorm n T 1 b *
            spatialNorm n T 1 (fun y τ ↦ Real.exp (-c₁ * τ) * h y τ) := by ring
      _ ≤ (c₁ / 2) * spatialNorm n T 1 (fun y τ ↦ Real.exp (-c₁ * τ) * h y τ) := by
          refine mul_le_mul_of_nonneg_right ?_ hnn
          have : c₁ / 2 = 2 * C_cm * (M + 1) := by dsimp only [c₁]; ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  simpa only [add_zero] using
    damped_max_step (n := n) (s := 1) le_rfl hT hM hc₁ le_rfl hε hb hf hM_bd hh hh_cb hcm'

theorem linear_est_smooth (n s : ℕ) (hs : 1 ≤ s) {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {b : Euc n → ℝ → Euc n} {f h : Euc n → ℝ → ℝ},
      HasContBoundedSpatialDerivs n T (s + 1) b →
      HasContBoundedSpatialDerivs n T (s + 1) f →
      spatialNorm n T 1 b ≤ M →
      SolvesViscousLin n T ε b f h →
      HasContBoundedSpatialDerivs n T (s + 2) h →
      spatialNorm n T s h ≤
        C * (spatialNorm n T s f + spatialNorm n T s b * spatialNorm n T 1 f) := by
  obtain ⟨K₁, hK₁, hest₁⟩ := linear_est_smooth_one n hT hM
  obtain ⟨C_cm, hC_cm, hcm⟩ := commutator_mul_exp_neg_le n s hs
  let c : ℝ := 2 * C_cm * (M + 1)
  have hc : 0 < c := by positivity
  let C_out : ℝ := (2 / c) * Real.exp (c * T) * max 1 (C_cm * K₁)
  refine ⟨C_out, by positivity, fun {ε} hε {b f h} hb hf hM_bd hh hh_cb ↦ ?_⟩
  have h1 : spatialNorm n T 1 h ≤ K₁ * spatialNorm n T 1 f :=
    hest₁ hε (hb.mono (by omega)) (hf.mono (by omega)) hM_bd hh (hh_cb.mono (by omega))
  let B_extra : ℝ := C_cm * spatialNorm n T s b * (K₁ * spatialNorm n T 1 f)
  have hB_nn : 0 ≤ B_extra :=
    mul_nonneg (mul_nonneg hC_cm.le (spatialNorm_nonneg _ _ _ _))
      (mul_nonneg hK₁.le (spatialNorm_nonneg _ _ _ _))
  have hcm' : ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      Real.exp (-c * t) * |spatialCommutator (innerSL ℝ) α b (spatialGradVec h) x t| ≤
        (c / 2) * spatialNorm n T s (fun y τ ↦ Real.exp (-c * τ) * h y τ) + B_extra := by
    intro α hα x t ht
    have hsub := hcm (c := c) (hb.bounded.mono (by omega)) (hh_cb.bounded.mono (by omega))
      ((hh_cb.bounded.mul_exp_neg c).mono (by omega)) α hα x t ht
    have hexp_le : spatialNorm n T 1 (fun y τ ↦ Real.exp (-c * τ) * h y τ) ≤
        spatialNorm n T 1 h :=
      spatialNorm_mul_exp_neg_le hc.le (hh_cb.bounded.mono (by omega))
    have h1_bound : spatialNorm n T 1 (fun y τ ↦ Real.exp (-c * τ) * h y τ) ≤
        K₁ * spatialNorm n T 1 f := hexp_le.trans h1
    have hW_nn := spatialNorm_nonneg n T s (fun y τ ↦ Real.exp (-c * τ) * h y τ)
    have hterm1 : C_cm * spatialNorm n T 1 b *
        spatialNorm n T s (fun y τ ↦ Real.exp (-c * τ) * h y τ) ≤
        (c / 2) * spatialNorm n T s (fun y τ ↦ Real.exp (-c * τ) * h y τ) := by
      refine mul_le_mul_of_nonneg_right ?_ hW_nn
      have : c / 2 = C_cm * (M + 1) := by dsimp only [c]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) hC_cm.le
    have hterm2 : C_cm * spatialNorm n T s b *
        spatialNorm n T 1 (fun y τ ↦ Real.exp (-c * τ) * h y τ) ≤ B_extra :=
      mul_le_mul_of_nonneg_left h1_bound (mul_nonneg hC_cm.le (spatialNorm_nonneg _ _ _ _))
    linarith
  have hmain := damped_max_step (n := n) (s := s) hs hT hM hc hB_nn hε hb hf hM_bd hh hh_cb hcm'
  have hrhs : spatialNorm n T s f + B_extra ≤
      max 1 (C_cm * K₁) * (spatialNorm n T s f + spatialNorm n T s b * spatialNorm n T 1 f) := by
    have h1_le : spatialNorm n T s f ≤ max 1 (C_cm * K₁) * spatialNorm n T s f :=
      le_mul_of_one_le_left (spatialNorm_nonneg _ _ _ _) (le_max_left _ _)
    have h2_le : B_extra ≤
        max 1 (C_cm * K₁) * (spatialNorm n T s b * spatialNorm n T 1 f) := by
      have : B_extra = (C_cm * K₁) * (spatialNorm n T s b * spatialNorm n T 1 f) := by
        dsimp only [B_extra]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _))
    linarith
  calc spatialNorm n T s h
      ≤ (2 / c) * Real.exp (c * T) * (spatialNorm n T s f + B_extra) := hmain
    _ ≤ (2 / c) * Real.exp (c * T) *
          (max 1 (C_cm * K₁) * (spatialNorm n T s f + spatialNorm n T s b * spatialNorm n T 1 f)) :=
        mul_le_mul_of_nonneg_left hrhs (by positivity)
    _ = C_out * (spatialNorm n T s f + spatialNorm n T s b * spatialNorm n T 1 f) := by
        dsimp only [C_out]; ring

/-! ### Small-Viscosity Spatial Hölder Gradient Estimate (`Lemma 6.5` / `Corollary 6.6`) -/

/-- Spatial Hölder gradient estimate derived solely from Lemma 6.5
(`lemma_6_5_heat_gradient_holder`) and Duhamel representation
(`solvesViscousLin_eq_heatMildSol`, `partialDerivAlpha_heatMildSol`),
without invoking Lemma 6.4. Works for every `l : ℕ` (including `l = 0`). -/
private theorem linear_holder_bound_of_cb (n l : ℕ) {T σ : ℝ} (hT : 0 < T)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {b : Euc n → ℝ → Euc n} {f h : Euc n → ℝ → ℝ},
        HasContBoundedSpatialDerivs n T (max l 1) b →
        HasContBoundedSpatialDerivs n T (max l 1) f →
        SolvesViscousLin n T ε b f h →
        HasContBoundedSpatialDerivs n T (l + 1) h →
        HasFiniteSpatialHolder n T (l + 1) σ h ∧
          spatialHolderNorm n T (l + 1) σ h ≤ C * ε ^ (-(1 + σ) / 2) *
            (spatialNorm n T l f + spatialNorm n T l b * spatialNorm n T 1 h +
              spatialNorm n T 0 b * spatialNorm n T (l + 1) h) := by
  obtain ⟨C_65, hC_65, hgrad_hol⟩ := lemma_6_5_heat_gradient_holder n hT hσ0 hσ1
  obtain ⟨C_in, hC_in, hinner_le⟩ := spatialHolderNorm_inner_le n l le_rfl zero_lt_one
  let K_Γ : ℝ := max 1 (C_in * (n : ℝ))
  let C_S : ℝ := T + C_65 * K_Γ
  let C_H : ℝ := C_65 * K_Γ
  have hKΓ_pos : 0 < K_Γ := by positivity
  have hCS_pos : 0 < C_S := by positivity
  have hCH_nn : 0 ≤ C_H := by positivity
  refine ⟨C_S + C_H, by positivity, fun {ε} hε hε1 {b f h} hb_m hf_m hh hh_cb ↦ ?_⟩
  have hb_l : HasContBoundedSpatialDerivs n T l b := hb_m.mono (le_max_left l 1)
  have hf_l : HasContBoundedSpatialDerivs n T l f := hf_m.mono (le_max_left l 1)
  let Γ : Euc n → ℝ → ℝ := fun y τ ↦ f y τ - inner ℝ (b y τ) (spatialGradVec h y τ)
  have hΓ_cb : HasContBoundedSpatialDerivs n T l Γ :=
    hf_l.sub (hb_l.inner_prod hh_cb.spatialGradVec)
  have hb_hol0 : HasFiniteSpatialHolder n T l 0 b :=
    (hasFiniteSpatialHolder_iff b).mpr ⟨hb_l.bounded, fun h0 ↦ absurd rfl h0⟩
  have hDh_hol0 : HasFiniteSpatialHolder n T l 0 (spatialGradVec h) :=
    (hasFiniteSpatialHolder_iff _).mpr ⟨hh_cb.spatialGradVec.bounded, fun h0 ↦ absurd rfl h0⟩
  have hinner_bd := hinner_le T hb_hol0 hDh_hol0
  simp only [spatialHolderNorm_zero_exp] at hinner_bd
  let B_rhs : ℝ := spatialNorm n T l f + spatialNorm n T l b * spatialNorm n T 1 h +
    spatialNorm n T 0 b * spatialNorm n T (l + 1) h
  have hBrhs_nn : 0 ≤ B_rhs :=
    add_nonneg (add_nonneg (spatialNorm_nonneg _ _ _ _)
      (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _)))
      (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _))
  have hΓ_norm : spatialNorm n T l Γ ≤ K_Γ * B_rhs := by
    have hD_0 : spatialNorm n T 0 (spatialGradVec h) ≤ (n : ℝ) * spatialNorm n T 1 h :=
      spatialNorm_spatialGradVec_le (hh_cb.bounded.mono (by omega : 1 ≤ l + 1))
    have hD_l : spatialNorm n T l (spatialGradVec h) ≤ (n : ℝ) * spatialNorm n T (l + 1) h :=
      spatialNorm_spatialGradVec_le hh_cb.bounded
    have hsub := spatialNorm_sub_le hf_l.bounded (hb_l.inner_prod hh_cb.spatialGradVec).bounded
    calc spatialNorm n T l Γ
        ≤ spatialNorm n T l f +
            spatialNorm n T l (fun x t ↦ inner ℝ (b x t) (spatialGradVec h x t)) := hsub
      _ ≤ spatialNorm n T l f +
            C_in * (spatialNorm n T 0 b * ((n : ℝ) * spatialNorm n T (l + 1) h) +
              spatialNorm n T l b * ((n : ℝ) * spatialNorm n T 1 h)) := by
          refine add_le_add le_rfl (hinner_bd.trans (mul_le_mul_of_nonneg_left ?_ hC_in.le))
          exact add_le_add (mul_le_mul_of_nonneg_left hD_l (spatialNorm_nonneg _ _ _ _))
            (mul_le_mul_of_nonneg_left hD_0 (spatialNorm_nonneg _ _ _ _))
      _ ≤ K_Γ * B_rhs := by
          have h1 : spatialNorm n T l f ≤ K_Γ * spatialNorm n T l f :=
            le_mul_of_one_le_left (spatialNorm_nonneg _ _ _ _) (le_max_left _ _)
          have h2 : C_in * (n : ℝ) *
              (spatialNorm n T l b * spatialNorm n T 1 h +
                spatialNorm n T 0 b * spatialNorm n T (l + 1) h) ≤
              K_Γ * (spatialNorm n T l b * spatialNorm n T 1 h +
                spatialNorm n T 0 b * spatialNorm n T (l + 1) h) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (add_nonneg (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _))
                (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _)))
          dsimp only [B_rhs]; linarith
  have hb_hol : HasFiniteSpatialHolder n T 0 (1 / 2) b :=
    HasFiniteSpatialHolder.of_bounded_succ (hb_m.bounded.mono (le_max_right l 1))
      (by norm_num) (by norm_num)
  have hf_hol : HasFiniteSpatialHolder n T 0 (1 / 2) f :=
    HasFiniteSpatialHolder.of_bounded_succ (hf_m.bounded.mono (le_max_right l 1))
      (by norm_num) (by norm_num)
  have heq_hm : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, h x t = heatMildSol ε Γ x t :=
    solvesViscousLin_eq_heatMildSol hT hε (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      hb_l.cont_zero (fun x t ht ↦ norm_le_spatialNorm (hb_l.bounded.mono (Nat.zero_le _)) x ht)
      hb_hol hf_l.cont_zero hf_hol hh
  have hα_grad_hol : ∀ α ∈ MultiIndex.degreeLeFinset n l,
      HasFiniteSpatialHolder n T 0 σ (spatialGradVec (spatialPartial α h)) ∧
        spatialHolderNorm n T 0 σ (spatialGradVec (spatialPartial α h)) ≤
          C_65 * ε ^ (-(1 + σ) / 2) * (K_Γ * B_rhs) := fun α hα ↦ by
    have hα_deg := MultiIndex.mem_degreeLeFinset_iff.mp hα
    have hΓα_cb : HasContBoundedSpatialDerivs n T 0 (spatialPartial α Γ) :=
      HasContBoundedSpatialDerivs.partial α.degree α rfl (hΓ_cb.mono (by omega))
    obtain ⟨hfin, hbd⟩ := hgrad_hol hε hε1 hΓα_cb.cont_zero hΓα_cb.bounded
    have heq_α : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
        spatialGradVec (spatialPartial α h) x t =
          spatialGradVec (heatMildSol ε (spatialPartial α Γ)) x t := fun x t ht ↦ by
      have hslice : (fun y ↦ h y t) = fun y ↦ heatMildSol ε Γ y t :=
        funext fun y ↦ heq_hm y t ht
      have hsp_slice : (fun y ↦ spatialPartial α h y t) =
          fun y ↦ heatMildSol ε (spatialPartial α Γ) y t := funext fun y ↦ by
        rw [spatialPartial_def, hslice, ← spatialPartial_def,
          partialDerivAlpha_heatMildSol hT hε hΓ_cb.bounded
            (fun γ hγ ↦ hΓ_cb.cont_partial hγ) α hα y t ht]
      rw [spatialGradVec_def, spatialGradVec_def, hsp_slice]
    refine ⟨hfin.congr (fun x t ht ↦ (heq_α x t ht).symm), ?_⟩
    rw [spatialHolderNorm_congr heq_α]
    refine hbd.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hsp_norm : spatialNorm n T 0 (spatialPartial α Γ) ≤ spatialNorm n T l Γ :=
      spatialNorm_le (spatialNorm_nonneg n T l Γ) fun γ hγ x t ht ↦ by
        have hγ0 := multiIndex_eq_zero_of_degree_eq_zero
          (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hγ))
        subst hγ0; rw [spatialPartial_zero]
        exact norm_spatialPartial_le hΓ_cb.bounded hα x ht
    exact hsp_norm.trans hΓ_norm
  have hε_rpow : (1 : ℝ) ≤ ε ^ (-(1 + σ) / 2) := by
    have hr : 0 ≤ (1 + σ) / 2 := by positivity
    rw [show -(1 + σ) / 2 = -((1 + σ) / 2) from by ring, Real.rpow_neg hε.le,
      ← Real.inv_rpow hε.le]
    exact Real.one_le_rpow ((one_le_inv₀ hε).mpr hε1) hr
  have hr_nn : 0 ≤ ε ^ (-(1 + σ) / 2) := (Real.rpow_pos_of_pos hε _).le
  have hS_bd : spatialNorm n T (l + 1) h ≤ C_S * ε ^ (-(1 + σ) / 2) * B_rhs := by
    refine spatialNorm_le (mul_nonneg (mul_nonneg hCS_pos.le hr_nn) hBrhs_nn) fun β hβ x t ht ↦ ?_
    have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
    by_cases h0 : β.degree = 0
    · have hβ0 := multiIndex_eq_zero_of_degree_eq_zero h0
      subst hβ0
      rw [spatialPartial_zero, Real.norm_eq_abs]
      have hcmp := viscousLin_comparison hT hε.le
        (fun y τ hτ ↦ norm_le_spatialNorm (hb_l.bounded.mono (Nat.zero_le _)) y hτ)
        (hf_l.bounded.mono (Nat.zero_le _)) hh x t ht
      have hf0_le : spatialNorm n T 0 f ≤ B_rhs := by
        have h_fl := spatialNorm_mono hf_l.bounded (Nat.zero_le l)
        have hm1 : 0 ≤ spatialNorm n T l b * spatialNorm n T 1 h :=
          mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _)
        have hm2 : 0 ≤ spatialNorm n T 0 b * spatialNorm n T (l + 1) h :=
          mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _)
        dsimp only [B_rhs]; linarith
      calc |h x t| ≤ spatialNorm n T 0 f * t := hcmp
        _ ≤ B_rhs * T := mul_le_mul hf0_le ht.2 ht.1 hBrhs_nn
        _ ≤ B_rhs * ε ^ (-(1 + σ) / 2) * T := by
            have := mul_le_mul_of_nonneg_left hε_rpow hBrhs_nn
            nlinarith [hT.le]
        _ ≤ C_S * ε ^ (-(1 + σ) / 2) * B_rhs := by
            have hCK_nn : 0 ≤ C_65 * K_Γ := mul_nonneg hC_65.le hKΓ_pos.le
            have : C_S = T + C_65 * K_Γ := rfl
            nlinarith [mul_nonneg hr_nn hBrhs_nn]
    · obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ β.degree)
      let α : MultiIndex n := β - Pi.single i 1
      have hα_eq : α + Pi.single i 1 = β := sub_single_add_single hi
      have hα_deg : α.degree + 1 = β.degree := by
        have hs := congrArg MultiIndex.degree hα_eq
        rw [degree_add_eq, degree_single_one (d := n) i] at hs
        exact hs
      have hα_mem : α ∈ MultiIndex.degreeLeFinset n l :=
        MultiIndex.mem_degreeLeFinset_iff.mpr (by omega)
      have hsp_eq : spatialPartial β h x t = (spatialGradVec (spatialPartial α h) x t).ofLp i := by
        have hcd := (bd_contDiff' hh_cb.bounded ht).of_le
          ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega : α.degree + 1 ≤ l + 1))
        have hsp_fun : (fun y ↦ spatialPartial α h y t) = α.partialDerivAlpha (fun y ↦ h y t) :=
          funext fun y ↦ spatialPartial_def α h y t
        rw [spatialGradVec_apply, PaperLib.Analysis.PDE.partialDeriv_apply,
          spatialPartial_def, hsp_fun, ← hα_eq]
        exact MultiIndex.partialDerivAlpha_add_single α i hcd.contDiffAt
      rw [hsp_eq]
      have hcomp := (PiLp.norm_apply_le (spatialGradVec (spatialPartial α h) x t) i)
      have hα_bd := ((hasFiniteSpatialHolder_iff _).mp (hα_grad_hol α hα_mem).1).1
      have hnm := (norm_le_spatialNorm hα_bd x ht).trans
        ((spatialNorm_le_spatialHolderNorm n T 0 σ _).trans (hα_grad_hol α hα_mem).2)
      calc ‖(spatialGradVec (spatialPartial α h) x t).ofLp i‖
          ≤ ‖spatialGradVec (spatialPartial α h) x t‖ := hcomp
        _ ≤ C_65 * ε ^ (-(1 + σ) / 2) * (K_Γ * B_rhs) := hnm
        _ ≤ C_S * ε ^ (-(1 + σ) / 2) * B_rhs := by
            have : C_S = T + C_65 * K_Γ := rfl
            nlinarith [mul_nonneg hr_nn hBrhs_nn, hT.le]
  have hH_bd : σ ≠ 0 → ∀ β ∈ MultiIndex.degreeLeFinset n (l + 1), ∀ x y : Euc n,
      ∀ t ∈ Set.Icc 0 T, x ≠ y → ‖x - y‖ ≤ 1 →
        ‖spatialPartial β h x t - spatialPartial β h y t‖ ≤
          (C_H * ε ^ (-(1 + σ) / 2) * B_rhs) * ‖x - y‖ ^ σ := by
    intro hσ β hβ x y t ht hxy hle
    have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
    by_cases h0 : β.degree = 0
    · have hβ0 := multiIndex_eq_zero_of_degree_eq_zero h0
      subst hβ0
      rw [spatialPartial_zero, spatialPartial_zero]
      have h0_mem : (0 : MultiIndex n) ∈ MultiIndex.degreeLeFinset n l :=
        MultiIndex.zero_mem_degreeLeFinset n l
      have hgrad_bd : spatialNorm n T 0 (spatialGradVec h) ≤
          C_65 * ε ^ (-(1 + σ) / 2) * (K_Γ * B_rhs) := by
        have h0_eq : spatialGradVec (spatialPartial 0 h) = spatialGradVec h := by
          funext z τ; simp [spatialGradVec_def, spatialPartial_zero]
        have h' := (spatialNorm_le_spatialHolderNorm n T 0 σ _).trans (hα_grad_hol 0 h0_mem).2
        rwa [h0_eq] at h'
      have hmvt : ‖h x t - h y t‖ ≤ spatialNorm n T 0 (spatialGradVec h) * ‖x - y‖ := by
        refine Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ (bd_contDiff' hh_cb.bounded ht).differentiable (by norm_num) z)
          (fun z _ ↦ ?_) convex_univ (mem_univ y) (mem_univ x)
        refine ContinuousLinearMap.opNorm_le_bound _ (spatialNorm_nonneg n T 0 (spatialGradVec h))
          fun v ↦ ?_
        rw [← inner_spatialGradVec_eq_fderiv, real_inner_comm]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (norm_le_spatialNorm (hh_cb.spatialGradVec.bounded.mono (Nat.zero_le l)) z ht)
          (norm_nonneg v))
      have hrpow : ‖x - y‖ ≤ ‖x - y‖ ^ σ := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
          (norm_sub_pos_iff.mpr hxy) hle hσ1.le
      calc ‖h x t - h y t‖
          ≤ spatialNorm n T 0 (spatialGradVec h) * ‖x - y‖ := hmvt
        _ ≤ (C_65 * ε ^ (-(1 + σ) / 2) * (K_Γ * B_rhs)) * ‖x - y‖ ^ σ :=
            mul_le_mul hgrad_bd hrpow (norm_nonneg _) (by positivity)
        _ = (C_H * ε ^ (-(1 + σ) / 2) * B_rhs) * ‖x - y‖ ^ σ := by
            dsimp only [C_H]; ring
    · obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ β.degree)
      let α : MultiIndex n := β - Pi.single i 1
      have hα_eq : α + Pi.single i 1 = β := sub_single_add_single hi
      have hα_deg : α.degree + 1 = β.degree := by
        have hs := congrArg MultiIndex.degree hα_eq
        rw [degree_add_eq, degree_single_one (d := n) i] at hs
        exact hs
      have hα_mem : α ∈ MultiIndex.degreeLeFinset n l :=
        MultiIndex.mem_degreeLeFinset_iff.mpr (by omega)
      have hsp_pt : ∀ z : Euc n,
          spatialPartial β h z t = (spatialGradVec (spatialPartial α h) z t).ofLp i := fun z ↦ by
        have hcd := (bd_contDiff' hh_cb.bounded ht).of_le
          ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega : α.degree + 1 ≤ l + 1))
        have hsp_fun : (fun y ↦ spatialPartial α h y t) = α.partialDerivAlpha (fun y ↦ h y t) :=
          funext fun y ↦ spatialPartial_def α h y t
        rw [spatialGradVec_apply, PaperLib.Analysis.PDE.partialDeriv_apply,
          spatialPartial_def, hsp_fun, ← hα_eq]
        exact MultiIndex.partialDerivAlpha_add_single α i hcd.contDiffAt
      rw [hsp_pt x, hsp_pt y, ← PiLp.sub_apply]
      have hcomp := PiLp.norm_apply_le
        (spatialGradVec (spatialPartial α h) x t - spatialGradVec (spatialPartial α h) y t) i
      have hhol := norm_spatialPartial_diff_le_spatialHolderNorm (hα_grad_hol α hα_mem).1 hσ
        (MultiIndex.zero_mem_degreeLeFinset n 0) x y ht hle
      rw [spatialPartial_zero, spatialPartial_zero] at hhol
      have hbd_sub : spatialHolderNorm n T 0 σ (spatialGradVec (spatialPartial α h)) -
          spatialNorm n T 0 (spatialGradVec (spatialPartial α h)) ≤
          C_65 * ε ^ (-(1 + σ) / 2) * (K_Γ * B_rhs) := by
        have := spatialNorm_nonneg n T 0 (spatialGradVec (spatialPartial α h))
        linarith [(hα_grad_hol α hα_mem).2]
      calc ‖(spatialGradVec (spatialPartial α h) x t -
              spatialGradVec (spatialPartial α h) y t).ofLp i‖
          ≤ ‖spatialGradVec (spatialPartial α h) x t -
              spatialGradVec (spatialPartial α h) y t‖ := hcomp
        _ ≤ (spatialHolderNorm n T 0 σ (spatialGradVec (spatialPartial α h)) -
              spatialNorm n T 0 (spatialGradVec (spatialPartial α h))) * ‖x - y‖ ^ σ := hhol
        _ ≤ (C_65 * ε ^ (-(1 + σ) / 2) * (K_Γ * B_rhs)) * ‖x - y‖ ^ σ :=
            mul_le_mul_of_nonneg_right hbd_sub (Real.rpow_nonneg (norm_nonneg _) σ)
        _ = (C_H * ε ^ (-(1 + σ) / 2) * B_rhs) * ‖x - y‖ ^ σ := by
            dsimp only [C_H]; ring
  have hfin_holder := spatialHolderNorm_le_of_bounds
    (mul_nonneg (mul_nonneg hCS_pos.le hr_nn) hBrhs_nn)
    (mul_nonneg (mul_nonneg hCH_nn hr_nn) hBrhs_nn) hh_cb.bounded hS_bd hH_bd
  refine ⟨hfin_holder.1, hfin_holder.2.trans_eq (by ring)⟩

/-! ### `Lemma 6.4`: Uniform-in-`ε` Linear Estimate (`GGKTZ_revised.tex:1745-1856`) -/

/-- **Lemma 6.4 (`lem:linear-new`, `GGKTZ_revised.tex:1745-1856`)**: for `s ≥ 0`, `|b|_1 ≤ M`, and
`b, f` with jointly continuous bounded spatial derivatives through order `max s 1`, any bounded
classical solution `h` of `h_t + b · Dh - ε Δh = f`, `h(·, 0) = 0` has jointly continuous bounded
spatial derivatives through order `s` on `\overline Q_T` and satisfies
`|h|_s ≤ C_s(M, T) (|f|_s + |b|_s |f|_1)` uniformly in `0 < ε ≤ 1`.

The mollifier limit (`η → 0`) follows `GGKTZ_revised.tex:1299-1317`: comparison bounds
`|h^η - h|_0 → 0`, Lemma 6.5 (via `linear_holder_bound_of_cb`, independent of this lemma) bounds
`h^η` uniformly in `|·|_{s, σ}`, spatial interpolation shows `(h^η)` is uniformly Cauchy in
`|·|_s`, and `uniform_limit_hasContBoundedSpatialDerivs` yields joint continuity and the bound. -/
theorem lemma_6_4_linear_uniform (n s : ℕ) {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {b : Euc n → ℝ → Euc n} {f h : Euc n → ℝ → ℝ},
        HasContBoundedSpatialDerivs n T (max s 1) b →
        HasContBoundedSpatialDerivs n T (max s 1) f →
        spatialNorm n T 1 b ≤ M →
        SolvesViscousLin n T ε b f h →
        HasContBoundedSpatialDerivs n T s h ∧
          spatialNorm n T s h ≤
            C * (spatialNorm n T s f + spatialNorm n T s b * spatialNorm n T 1 f) := by
  cases s with
  | zero =>
    refine ⟨T, hT, fun {ε} hε _ {b f h} hb hf _ hh ↦ ?_⟩
    refine ⟨(hasContBoundedSpatialDerivs_iff h).mpr
      ⟨hh.classical.spatial_bd.mono (by norm_num), fun α hα ↦ ?_⟩, ?_⟩
    · have hα0 := multiIndex_eq_zero_of_degree_eq_zero
        (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hα))
      subst hα0
      have heq : Function.uncurry (spatialPartial 0 h) = Function.uncurry h := by
        funext ⟨x, t⟩; exact spatialPartial_zero h x t
      rw [heq]; exact hh.classical.cont
    have hcmp := viscousLin_comparison hT hε.le
      (fun x t ht ↦ norm_le_spatialNorm (hb.bounded.mono (Nat.zero_le _)) x ht)
      (hf.bounded.mono (Nat.zero_le _)) hh
    refine spatialNorm_le (mul_nonneg hT.le (add_nonneg (spatialNorm_nonneg _ _ _ _)
      (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _))))
      fun α hα x t ht ↦ ?_
    have hα0 := multiIndex_eq_zero_of_degree_eq_zero
      (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hα))
    subst hα0
    rw [spatialPartial_zero, Real.norm_eq_abs]
    have h_f0 := mul_le_mul_of_nonneg_left ht.2 (spatialNorm_nonneg n T 0 f)
    have h_mul : 0 ≤ spatialNorm n T 0 b * spatialNorm n T 1 f :=
      mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _)
    calc |h x t| ≤ spatialNorm n T 0 f * t := hcmp x t ht
      _ ≤ spatialNorm n T 0 f * T := h_f0
      _ = T * spatialNorm n T 0 f := by ring
      _ ≤ T * (spatialNorm n T 0 f + spatialNorm n T 0 b * spatialNorm n T 1 f) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h_mul) hT.le
  | succ r =>
    obtain ⟨C, hC, hest⟩ := linear_est_smooth n (r + 1) (by omega) hT hM
    obtain ⟨C₁, hC₁, hest₁⟩ := linear_est_smooth_one n hT hM
    obtain ⟨C_hol, hC_hol, hhol_cb⟩ := linear_holder_bound_of_cb n r hT
      (σ := 1 / 2) (by norm_num) (by norm_num)
    obtain ⟨C_int, hC_int, hint_s⟩ := spatialHolderNorm_interp n 0 (r + 1) (r + 1)
      (σ₁ := 0) (σ₂ := 0) (σ₃ := 1 / 2)
      le_rfl zero_lt_one le_rfl zero_lt_one (by norm_num) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    refine ⟨C, hC, fun {ε} hε hε1 {b f h} hb_m hf_m hM_bd hh ↦ ?_⟩
    have hb : HasContBoundedSpatialDerivs n T (r + 1) b := by
      simpa only [max_eq_left (by omega : 1 ≤ r + 1)] using hb_m
    have hf : HasContBoundedSpatialDerivs n T (r + 1) f := by
      simpa only [max_eq_left (by omega : 1 ≤ r + 1)] using hf_m
    obtain ⟨φ⟩ := exists_nonnegMollifier n
    let M_rhs : ℝ := spatialNorm n T (r + 1) f + spatialNorm n T (r + 1) b * spatialNorm n T 1 f
    have hMrhs_nn : 0 ≤ M_rhs :=
      add_nonneg (spatialNorm_nonneg _ _ _ _)
        (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _))
    let bSeq : ℕ → Euc n → ℝ → Euc n :=
      fun m ↦ smoothOp φ.toSmoothingKernel ((m : ℝ) + 1) b
    let fSeq : ℕ → Euc n → ℝ → ℝ :=
      fun m ↦ smoothOp φ.toSmoothingKernel ((m : ℝ) + 1) f
    have hθ_ge : ∀ m : ℕ, (1 : ℝ) ≤ (m : ℝ) + 1 := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hb_seq_cb : ∀ m : ℕ, HasContBoundedSpatialDerivs n T (r + 2) (bSeq m) := fun m ↦
      HasContBoundedSpatialDerivs.of_smoothOp φ.toSmoothingKernel (hθ_ge m) (r + 2)
        (hb.mono (Nat.zero_le _))
    have hf_seq_cb : ∀ m : ℕ, HasContBoundedSpatialDerivs n T (r + 2) (fSeq m) := fun m ↦
      HasContBoundedSpatialDerivs.of_smoothOp φ.toSmoothingKernel (hθ_ge m) (r + 2)
        (hf.mono (Nat.zero_le _))
    let hSeq : ℕ → Euc n → ℝ → ℝ := fun m ↦
      (exists_sol_viscousLin_of_spatial_Ck hT hε (by omega : 2 ≤ r + 3)
        (hb_seq_cb m) (hf_seq_cb m)).choose
    have hh_seq_spec : ∀ m : ℕ,
        SolvesViscousLin n T ε (bSeq m) (fSeq m) (hSeq m) ∧
          HasContBoundedSpatialDerivs n T (r + 3) (hSeq m) := fun m ↦
      (exists_sol_viscousLin_of_spatial_Ck hT hε (by omega : 2 ≤ r + 3)
        (hb_seq_cb m) (hf_seq_cb m)).choose_spec
    have hh_seq_bd : ∀ m : ℕ, spatialNorm n T (r + 1) (hSeq m) ≤ C * M_rhs := fun m ↦ by
      have hb1_le : spatialNorm n T 1 (bSeq m) ≤ M :=
        ((nonnegMollifier_spatialNorm_le φ (by linarith [hθ_ge m])
          (hb.bounded.mono (by omega : 1 ≤ r + 1))).2).trans hM_bd
      have hbr_le : spatialNorm n T (r + 1) (bSeq m) ≤ spatialNorm n T (r + 1) b :=
        (nonnegMollifier_spatialNorm_le φ (by linarith [hθ_ge m]) hb.bounded).2
      have hfr_le : spatialNorm n T (r + 1) (fSeq m) ≤ spatialNorm n T (r + 1) f :=
        (nonnegMollifier_spatialNorm_le φ (by linarith [hθ_ge m]) hf.bounded).2
      have hf1_le : spatialNorm n T 1 (fSeq m) ≤ spatialNorm n T 1 f :=
        (nonnegMollifier_spatialNorm_le φ (by linarith [hθ_ge m])
          (hf.bounded.mono (by omega : 1 ≤ r + 1))).2
      have hsm := hest hε (hb_seq_cb m) (hf_seq_cb m) hb1_le (hh_seq_spec m).1 (hh_seq_spec m).2
      refine hsm.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      exact add_le_add hfr_le (mul_le_mul hbr_le hf1_le (spatialNorm_nonneg _ _ _ _)
        (spatialNorm_nonneg _ _ _ _))
    have hh_seq_1 : ∀ m : ℕ, spatialNorm n T 1 (hSeq m) ≤ C₁ * spatialNorm n T 1 f := fun m ↦ by
      have hb1_le : spatialNorm n T 1 (bSeq m) ≤ M :=
        ((nonnegMollifier_spatialNorm_le φ (by linarith [hθ_ge m])
          (hb.bounded.mono (by omega : 1 ≤ r + 1))).2).trans hM_bd
      have hf1_le : spatialNorm n T 1 (fSeq m) ≤ spatialNorm n T 1 f :=
        (nonnegMollifier_spatialNorm_le φ (by linarith [hθ_ge m])
          (hf.bounded.mono (by omega : 1 ≤ r + 1))).2
      exact (hest₁ hε ((hb_seq_cb m).mono (by omega)) ((hf_seq_cb m).mono (by omega)) hb1_le
        (hh_seq_spec m).1 ((hh_seq_spec m).2.mono (by omega))).trans
        (mul_le_mul_of_nonneg_left hf1_le hC₁.le)
    -- Comparison on `hSeq m - h` with drift `b` (`GGKTZ_revised.tex:1299-1303`)
    let C_err : ℝ := (n : ℝ) * spatialNorm n T 1 f +
      (n : ℝ) * spatialNorm n T 1 b * ((n : ℝ) * (C₁ * spatialNorm n T 1 f))
    have hCerr_nn : 0 ≤ C_err := by
      have := spatialNorm_nonneg n T 1 f
      have := spatialNorm_nonneg n T 1 b
      positivity
    have herr_bd : ∀ m : ℕ, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
        |hSeq m x t - h x t| ≤ C_err * T * ((m : ℝ) + 1)⁻¹ := fun m x t ht ↦ by
      let η : ℝ := ((m : ℝ) + 1)⁻¹
      have hη : 0 < η := inv_pos.mpr (by positivity)
      let g_m : Euc n → ℝ → ℝ := fun y τ ↦
        (fSeq m y τ - f y τ) - inner ℝ (bSeq m y τ - b y τ) (spatialGradVec (hSeq m) y τ)
      have hsol_d : SolvesViscousLin n T ε b g_m (fun y τ ↦ hSeq m y τ - h y τ) :=
        { classical := (hh_seq_spec m).1.classical.sub hT hh.classical
          init_zero := fun y ↦ by simp [(hh_seq_spec m).1.init_zero y, hh.init_zero y]
          eq_pde := fun y τ hτ ↦ by
            have hτ_cc := Set.Ioc_subset_Icc_self hτ
            have hcd₁ := bd_contDiff' (hh_seq_spec m).1.classical.spatial_bd hτ_cc
            have hcd₂ := bd_contDiff' hh.classical.spatial_bd hτ_cc
            rw [timeDeriv_sub hT (hh_seq_spec m).1.classical hh.classical y hτ,
              spatialGradVec_sub_pt ((hcd₁.differentiable (by norm_num)) y)
                ((hcd₂.differentiable (by norm_num)) y),
              laplacian_sub_pt hcd₁ hcd₂, inner_sub_right]
            have hg_eq : g_m y τ = (fSeq m y τ - f y τ) -
                (inner ℝ (bSeq m y τ) (spatialGradVec (hSeq m) y τ) -
                  inner ℝ (b y τ) (spatialGradVec (hSeq m) y τ)) := by
              dsimp only [g_m]; rw [inner_sub_left]
            linarith [(hh_seq_spec m).1.eq_pde y τ hτ, hh.eq_pde y τ hτ, hg_eq] }
      have hf_app := nonnegMollifier_approx_zero φ hη (hf.bounded.mono (by omega : 1 ≤ r + 1))
      have hb_app := nonnegMollifier_approx_zero φ hη (hb.bounded.mono (by omega : 1 ≤ r + 1))
      have hg_cb : HasContBoundedSpatialDerivs n T 0 g_m :=
        ((hf_seq_cb m).mono (Nat.zero_le _) |>.sub (hf.mono (Nat.zero_le _))).sub
          (((hb_seq_cb m).mono (Nat.zero_le _) |>.sub (hb.mono (Nat.zero_le _))).inner_prod
            (((hh_seq_spec m).2.spatialGradVec).mono (Nat.zero_le _)))
      have hDh_m : spatialNorm n T 0 (spatialGradVec (hSeq m)) ≤
          (n : ℝ) * (C₁ * spatialNorm n T 1 f) :=
        (spatialNorm_spatialGradVec_le
          ((hh_seq_spec m).2.bounded.mono (by omega : 1 ≤ r + 3))).trans
          (mul_le_mul_of_nonneg_left (hh_seq_1 m) (Nat.cast_nonneg n))
      have hg_norm : spatialNorm n T 0 g_m ≤ C_err * η := by
        refine spatialNorm_le (mul_nonneg hCerr_nn hη.le) fun α hα y τ hτ ↦ ?_
        have hα0 := multiIndex_eq_zero_of_degree_eq_zero
          (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hα))
        subst hα0
        rw [spatialPartial_zero, Real.norm_eq_abs]
        have h1' : |fSeq m y τ - f y τ| ≤ (n : ℝ) * η * spatialNorm n T 1 f := by
          simpa only [η, inv_inv, Real.norm_eq_abs] using (norm_le_spatialNorm hf_app.1 y hτ).trans
            hf_app.2
        have h2' : ‖bSeq m y τ - b y τ‖ ≤ (n : ℝ) * η * spatialNorm n T 1 b := by
          simpa only [η, inv_inv] using (norm_le_spatialNorm hb_app.1 y hτ).trans hb_app.2
        have h3 := (norm_le_spatialNorm
          (((hh_seq_spec m).2.bounded.mono (by omega : 1 ≤ r + 3)).spatialGradVec) y hτ).trans hDh_m
        calc |g_m y τ|
            ≤ |fSeq m y τ - f y τ| +
                |inner ℝ (bSeq m y τ - b y τ) (spatialGradVec (hSeq m) y τ)| := abs_sub _ _
          _ ≤ |fSeq m y τ - f y τ| +
                ‖bSeq m y τ - b y τ‖ * ‖spatialGradVec (hSeq m) y τ‖ :=
              add_le_add le_rfl (abs_real_inner_le_norm _ _)
          _ ≤ (n : ℝ) * η * spatialNorm n T 1 f +
                ((n : ℝ) * η * spatialNorm n T 1 b) * ((n : ℝ) * (C₁ * spatialNorm n T 1 f)) :=
              add_le_add h1' (mul_le_mul h2' h3 (norm_nonneg _)
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hη.le) (spatialNorm_nonneg _ _ _ _)))
          _ = C_err * η := by dsimp only [C_err]; ring
      have hcmp := viscousLin_comparison hT hε.le
        (fun y τ hτ ↦ norm_le_spatialNorm (hb.bounded.mono (Nat.zero_le _)) y hτ)
        hg_cb.bounded hsol_d x t ht
      calc |hSeq m x t - h x t|
          ≤ spatialNorm n T 0 g_m * t := hcmp
        _ ≤ (C_err * η) * T := mul_le_mul hg_norm ht.2 ht.1 (mul_nonneg hCerr_nn hη.le)
        _ = C_err * T * ((m : ℝ) + 1)⁻¹ := by dsimp only [η]; ring
    -- Uniform-in-`m` `C^{r+1, 1/2}` bound via Lemma 6.5 (`GGKTZ_revised.tex:1305-1310`)
    let K_hol : ℝ := C_hol * ε ^ (-(1 + (1 / 2 : ℝ)) / 2) *
      (spatialNorm n T r f + spatialNorm n T r b * (C₁ * spatialNorm n T 1 f) +
        spatialNorm n T 0 b * (C * M_rhs))
    have hKhol_nn : 0 ≤ K_hol := by
      have := spatialNorm_nonneg n T r f
      have := spatialNorm_nonneg n T r b
      have := spatialNorm_nonneg n T 0 b
      have := spatialNorm_nonneg n T 1 f
      positivity
    have hh_seq_hol : ∀ m : ℕ, HasFiniteSpatialHolder n T (r + 1) (1 / 2) (hSeq m) ∧
        spatialHolderNorm n T (r + 1) (1 / 2) (hSeq m) ≤ K_hol := fun m ↦ by
      obtain ⟨hfin, hbd⟩ := hhol_cb hε hε1
        ((hb_seq_cb m).mono (by omega : max r 1 ≤ r + 2))
        ((hf_seq_cb m).mono (by omega : max r 1 ≤ r + 2))
        (hh_seq_spec m).1
        ((hh_seq_spec m).2.mono (by omega : r + 1 ≤ r + 3))
      refine ⟨hfin, hbd.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
      have hθm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hfr := (nonnegMollifier_spatialNorm_le φ hθm
        (hf.bounded.mono (by omega : r ≤ r + 1))).2
      have hbr := (nonnegMollifier_spatialNorm_le φ hθm
        (hb.bounded.mono (by omega : r ≤ r + 1))).2
      have hb0 := (nonnegMollifier_spatialNorm_le φ hθm
        (hb.bounded.mono (Nat.zero_le _))).2
      have hm1 := mul_le_mul hbr (hh_seq_1 m) (spatialNorm_nonneg _ _ _ _)
        (spatialNorm_nonneg _ _ _ _)
      have hm2 := mul_le_mul hb0 (hh_seq_bd m) (spatialNorm_nonneg _ _ _ _)
        (spatialNorm_nonneg _ _ _ _)
      exact add_le_add (add_le_add hfr hm1) hm2
    -- Spatial interpolation yields uniform Cauchy tail in `|·|_{r+1}`
    -- (`GGKTZ_revised.tex:1835-1850`)
    let θ_i : ℝ := (((r + 1 : ℕ) : ℝ) + 0 - ((0 : ℕ) + 0)) /
      (((r + 1 : ℕ) : ℝ) + 1 / 2 - ((0 : ℕ) + 0))
    have hθi_pos : 0 < θ_i := by
      dsimp only [θ_i]; simp only [Nat.cast_zero, add_zero, sub_zero]; positivity
    have h1mθ_pos : 0 < 1 - θ_i := by
      dsimp only [θ_i]; simp only [Nat.cast_zero, add_zero, sub_zero]
      have hden : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) + 1 / 2 := by positivity
      rw [sub_pos, div_lt_one hden]; linarith
    let tail : ℕ → ℝ := fun m ↦
      C_int * (2 * C_err * T * ((m : ℝ) + 1)⁻¹) ^ (1 - θ_i) * (2 * K_hol) ^ θ_i
    have htail_tend : Tendsto tail atTop (𝓝 0) := by
      have hinv : Tendsto (fun m : ℕ ↦ 2 * C_err * T * ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, mul_zero] using
          (tendsto_const_nhds (x := 2 * C_err * T)).mul
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      have hrp : Tendsto (fun m : ℕ ↦ (2 * C_err * T * ((m : ℝ) + 1)⁻¹) ^ (1 - θ_i))
          atTop (𝓝 ((0 : ℝ) ^ (1 - θ_i))) :=
        hinv.rpow_const (Or.inr h1mθ_pos.le)
      rw [Real.zero_rpow h1mθ_pos.ne'] at hrp
      simpa only [tail, mul_zero, zero_mul] using
        (hrp.const_mul C_int).mul_const ((2 * K_hol) ^ θ_i)
    have hcau : ∀ m j : ℕ, ∀ α ∈ MultiIndex.degreeLeFinset n (r + 1),
        ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
          |spatialPartial α (hSeq (m + j)) x t - spatialPartial α (hSeq m) x t| ≤ tail m := by
      intro m j α hα x t ht
      let d : Euc n → ℝ → ℝ := fun y τ ↦ hSeq (m + j) y τ - hSeq m y τ
      have hd_hol := (hh_seq_hol (m + j)).1.sub (hh_seq_hol m).1
      have hd_0 : spatialNorm n T 0 d ≤ 2 * C_err * T * ((m : ℝ) + 1)⁻¹ := by
        refine spatialNorm_le (by positivity) fun γ hγ y τ hτ ↦ ?_
        have hγ0 := multiIndex_eq_zero_of_degree_eq_zero
          (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hγ))
        subst hγ0; rw [spatialPartial_zero, Real.norm_eq_abs]
        have hm_inv : ((m + j : ℕ) : ℝ) + 1 ≥ (m : ℝ) + 1 := by
          exact_mod_cast (by omega : m + 1 ≤ m + j + 1)
        have hinv_le : (((m + j : ℕ) : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) hm_inv
        have h1 := herr_bd (m + j) y τ hτ
        have h2 := herr_bd m y τ hτ
        calc |hSeq (m + j) y τ - hSeq m y τ|
            = |(hSeq (m + j) y τ - h y τ) - (hSeq m y τ - h y τ)| := by ring_nf
          _ ≤ |hSeq (m + j) y τ - h y τ| + |hSeq m y τ - h y τ| := abs_sub _ _
          _ ≤ C_err * T * (((m + j : ℕ) : ℝ) + 1)⁻¹ + C_err * T * ((m : ℝ) + 1)⁻¹ :=
              add_le_add h1 h2
          _ ≤ C_err * T * ((m : ℝ) + 1)⁻¹ + C_err * T * ((m : ℝ) + 1)⁻¹ :=
              add_le_add (mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hCerr_nn hT.le)) le_rfl
          _ = 2 * C_err * T * ((m : ℝ) + 1)⁻¹ := by ring
      have hd_h : spatialHolderNorm n T (r + 1) (1 / 2) d ≤ 2 * K_hol := by
        have hsub := spatialHolderNorm_sub_le (hh_seq_hol (m + j)).1 (hh_seq_hol m).1
        linarith [(hh_seq_hol (m + j)).2, (hh_seq_hol m).2]
      have hi := hint_s T d hd_hol
      simp only [spatialHolderNorm_zero_exp] at hi
      have hsp_d : spatialNorm n T (r + 1) d ≤ tail m :=
        hi.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (spatialNorm_nonneg _ _ _ _) hd_0 h1mθ_pos.le) hC_int.le)
          (Real.rpow_le_rpow (spatialHolderNorm_nonneg _ _ _ _ _) hd_h hθi_pos.le)
          (Real.rpow_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) _)
          (mul_nonneg hC_int.le (Real.rpow_nonneg (by positivity) _)))
      have hd_eq : spatialPartial α d x t =
          spatialPartial α (hSeq (m + j)) x t - spatialPartial α (hSeq m) x t := by
        have hcd1 := (bd_contDiff' ((hh_seq_spec (m + j)).2.bounded.mono
          (by omega : r + 1 ≤ r + 3)) ht).of_le
          ((Nat.cast_le (α := WithTop ℕ∞)).mpr (MultiIndex.mem_degreeLeFinset_iff.mp hα))
        have hcd2 := (bd_contDiff' ((hh_seq_spec m).2.bounded.mono
          (by omega : r + 1 ≤ r + 3)) ht).of_le
          ((Nat.cast_le (α := WithTop ℕ∞)).mpr (MultiIndex.mem_degreeLeFinset_iff.mp hα))
        exact spatialPartial_sub α (hcd1.contDiffAt (x := x)) (hcd2.contDiffAt (x := x))
      have hd_bd : HasBoundedSpatialDerivs n T (r + 1) d :=
        ((hh_seq_spec (m + j)).2.bounded.mono (by omega : r + 1 ≤ r + 3)).sub
          ((hh_seq_spec m).2.bounded.mono (by omega : r + 1 ≤ r + 3))
      have hnm := norm_spatialPartial_le hd_bd hα x ht
      rw [hd_eq, Real.norm_eq_abs] at hnm
      exact hnm.trans hsp_d
    obtain ⟨h_lim, hh_lim_cb, hlim_err⟩ := uniform_limit_hasContBoundedSpatialDerivs (by omega)
      hSeq (fun m ↦ (hh_seq_spec m).2.mono (by omega : r + 1 ≤ r + 3)) htail_tend hcau
    have hlim_eq : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, h_lim x t = h x t := fun x t ht ↦ by
      have ht1 : Tendsto (fun m ↦ hSeq m x t) atTop (𝓝 (h x t)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun m ↦ by simpa only [Real.norm_eq_abs] using herr_bd m x t ht) ?_
        simpa only [Function.comp_apply, mul_zero] using (tendsto_const_nhds (x := C_err * T)).mul
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      have ht2 : Tendsto (fun m ↦ hSeq m x t) atTop (𝓝 (h_lim x t)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) htail_tend
        have he := hlim_err 0 (MultiIndex.zero_mem_degreeLeFinset n (r + 1)) x t ht m
        simpa only [spatialPartial_zero, Real.norm_eq_abs] using he
      exact tendsto_nhds_unique ht2 ht1
    have hh_cb : HasContBoundedSpatialDerivs n T (r + 1) h := hh_lim_cb.congr hlim_eq
    refine ⟨hh_cb, spatialNorm_le (mul_nonneg hC.le hMrhs_nn) fun α hα x t ht ↦ ?_⟩
    have ht_α : Tendsto (fun m ↦ spatialPartial α (hSeq m) x t) atTop
        (𝓝 (spatialPartial α h x t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) htail_tend
      have he := hlim_err α hα x t ht m
      have heq_α : spatialPartial α h_lim x t = spatialPartial α h x t := by
        rw [spatialPartial_def, spatialPartial_def,
          show (fun y ↦ h_lim y t) = fun y ↦ h y t from funext fun y ↦ hlim_eq y t ht]
      rw [heq_α] at he
      simpa only [Real.norm_eq_abs] using he
    refine le_of_tendsto ht_α.norm (Eventually.of_forall fun m ↦ ?_)
    exact (norm_spatialPartial_le
      ((hh_seq_spec m).2.bounded.mono (by omega : r + 1 ≤ r + 3)) hα x ht).trans (hh_seq_bd m)

/-! ### `Corollary 6.6`: Small-Viscosity Spatial Hölder Gradient Estimate -/

theorem corollary_6_6_linear_holder (n l : ℕ) (hl : 1 ≤ l) {T σ : ℝ} (hT : 0 < T)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {b : Euc n → ℝ → Euc n} {f h : Euc n → ℝ → ℝ},
        HasContBoundedSpatialDerivs n T l b →
        HasContBoundedSpatialDerivs n T l f →
        SolvesViscousLin n T ε b f h →
        HasFiniteSpatialHolder n T (l + 1) σ h ∧
          spatialHolderNorm n T (l + 1) σ h ≤ C * ε ^ (-(1 + σ) / 2) *
            (spatialNorm n T l f + spatialNorm n T l b * spatialNorm n T 1 h +
              spatialNorm n T 0 b * spatialNorm n T (l + 1) h) := by
  obtain ⟨C, hC, hbd⟩ := linear_holder_bound_of_cb n l hT hσ0 hσ1
  refine ⟨C, hC, fun {ε} hε hε1 {b f h} hb hf hh ↦ ?_⟩
  obtain ⟨h', hh', hh'_cb⟩ :=
    exists_sol_viscousLin_of_spatial_Ck hT hε (by omega : 2 ≤ l + 1) hb hf
  have heq_h : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, h' x t = h x t :=
    viscousLin_unique hT hε.le (fun x t ht ↦ norm_le_spatialNorm (hb.bounded.mono (by omega)) x ht)
      hh' hh
  exact hbd hε hε1 (by rwa [Nat.max_eq_left hl]) (by rwa [Nat.max_eq_left hl]) hh
    (hh'_cb.congr heq_h)

theorem corollary_6_6_step_holder (n m l Nstar : ℕ) (hm : 1 ≤ m) (hml : m ≤ l)
    (K : SmoothingKernel n Nstar) {T σ : ℝ} (hT : 0 < T) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ {ε θ : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ θ →
      ∀ {b : Euc n → ℝ → Euc n} {R h : Euc n → ℝ → ℝ},
        HasContBoundedSpatialDerivs n T l b →
        HasContBoundedSpatialDerivs n T m R →
        SolvesViscousLin n T ε b (fun x t ↦ -smoothOp K θ R x t) h →
        HasFiniteSpatialHolder n T (l + 1) σ h ∧
          spatialHolderNorm n T (l + 1) σ h ≤ C * ε ^ (-(1 + σ) / 2) *
            (θ ^ ((l : ℝ) - m) * spatialNorm n T m R +
              spatialNorm n T l b * spatialNorm n T 1 h +
              spatialNorm n T 0 b * spatialNorm n T (l + 1) h) := by
  obtain ⟨C_lin, hC_lin, hlin⟩ := corollary_6_6_linear_holder n l (by omega) hT hσ0 hσ1
  obtain ⟨C_sm, hC_sm, hsm⟩ := lemma_6_2_smoothing n Nstar m l hml K le_rfl zero_lt_one
  refine ⟨C_lin * max 1 C_sm, mul_pos hC_lin (by positivity),
    fun {ε θ} hε hε1 hθ {b R h} hb hR hh ↦ ?_⟩
  have hS_cb : HasContBoundedSpatialDerivs n T l (fun x t ↦ -smoothOp K θ R x t) :=
    ((HasContBoundedSpatialDerivs.of_smoothOp K hθ l (hR.mono (Nat.zero_le m))).const_smul
      (-1)).congr fun _ _ _ ↦ by rw [neg_one_smul]
  obtain ⟨hfin, hbd⟩ := hlin hε hε1 hb hS_cb hh
  obtain ⟨_, hsm_bd⟩ := hsm T θ hθ R (hR.bounded.mono le_rfl)
  simp only [add_zero, spatialHolderNorm_zero_exp] at hsm_bd
  have hS_norm : spatialNorm n T l (fun x t ↦ -smoothOp K θ R x t) ≤
      C_sm * θ ^ ((l : ℝ) - m) * spatialNorm n T m R := by
    have hneg : spatialNorm n T l (fun x t ↦ -smoothOp K θ R x t) ≤
        spatialNorm n T l (smoothOp K θ R) := by
      refine spatialNorm_le (spatialNorm_nonneg _ _ _ _) fun α hα x t ht ↦ ?_
      have hnm := norm_spatialPartial_le (HasContBoundedSpatialDerivs.of_smoothOp K hθ l
        (hR.mono (Nat.zero_le m))).bounded hα x ht
      rw [Real.norm_eq_abs] at hnm
      rw [spatialPartial_def, Real.norm_eq_abs, MultiIndex.partialDerivAlpha_neg, abs_neg,
        ← spatialPartial_def]
      exact hnm
    exact hneg.trans hsm_bd
  have hrhs : spatialNorm n T l (fun x t ↦ -smoothOp K θ R x t) +
      spatialNorm n T l b * spatialNorm n T 1 h +
      spatialNorm n T 0 b * spatialNorm n T (l + 1) h ≤
      max 1 C_sm * (θ ^ ((l : ℝ) - m) * spatialNorm n T m R +
        spatialNorm n T l b * spatialNorm n T 1 h +
        spatialNorm n T 0 b * spatialNorm n T (l + 1) h) := by
    have h1 : spatialNorm n T l (fun x t ↦ -smoothOp K θ R x t) ≤
        max 1 C_sm * (θ ^ ((l : ℝ) - m) * spatialNorm n T m R) :=
      (hS_norm.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (spatialNorm_nonneg _ _ _ _)))
    have h2 : spatialNorm n T l b * spatialNorm n T 1 h +
        spatialNorm n T 0 b * spatialNorm n T (l + 1) h ≤
        max 1 C_sm * (spatialNorm n T l b * spatialNorm n T 1 h +
          spatialNorm n T 0 b * spatialNorm n T (l + 1) h) :=
      le_mul_of_one_le_left
        (add_nonneg (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _))
          (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _)))
        (le_max_left _ _)
    linarith
  refine ⟨hfin, hbd.trans ?_⟩
  calc C_lin * ε ^ (-(1 + σ) / 2) *
        (spatialNorm n T l (fun x t ↦ -smoothOp K θ R x t) +
          spatialNorm n T l b * spatialNorm n T 1 h +
          spatialNorm n T 0 b * spatialNorm n T (l + 1) h)
      ≤ C_lin * ε ^ (-(1 + σ) / 2) *
          (max 1 C_sm * (θ ^ ((l : ℝ) - m) * spatialNorm n T m R +
            spatialNorm n T l b * spatialNorm n T 1 h +
            spatialNorm n T 0 b * spatialNorm n T (l + 1) h)) :=
        mul_le_mul_of_nonneg_left hrhs (mul_nonneg hC_lin.le (Real.rpow_pos_of_pos hε _).le)
    _ = C_lin * max 1 C_sm * ε ^ (-(1 + σ) / 2) *
          (θ ^ ((l : ℝ) - m) * spatialNorm n T m R +
            spatialNorm n T l b * spatialNorm n T 1 h +
            spatialNorm n T 0 b * spatialNorm n T (l + 1) h) := by ring

end

end

end Papers.arxiv_2611_15678
