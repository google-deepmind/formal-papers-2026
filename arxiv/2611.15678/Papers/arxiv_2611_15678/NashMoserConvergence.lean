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

public import Papers.arxiv_2611_15678.NashMoserInduction

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nash--Moser Limit Passage, Main Theorem 6.1, and Non-Vacuity Witness (`Section 6`)

This module completes Section 6 of `GGKTZ_revised.tex:1486-1540, 2530-2580`:
- `nm_limit_sol`: Step 4 limit passage from Cauchy bounds in `|·|_{m+1}` and residual decay in
  `|·|_m` to a classical bounded solution `u ∈ C_b^{m+1}` solving `f_ε[u] = 0` on `ℝⁿ × (0, T]`
  with `u(·, 0) = g`.
- `theorem_6_1_nash_moser_criterion`: Theorem 6.1 (`Small-viscosity Nash--Moser convergence
  criterion`), stated 1-to-1 with `GGKTZ_revised.tex:1486-1540` (iterate existence, uniqueness, PDE
  identity, superexponential residual decay `|R_k|_m ≤ θ₀^(-a χ^k)`, and convergence rate
  `|u^k - u|_{m+1} ≤ C (θ₀^(1 - a))^(χ^k)`).
- `witness_section_6`: unconditional non-vacuity and non-degeneracy witness for Theorem 6.1
  constructed in 1D (`n = 1, m = 1, N_* = 4, μ = 1/2, T = 1`) from an explicit trigonometric
  initial guess `u⁰ ≠ u`.
-/

namespace Papers.arxiv_2611_15678

open Filter Finset InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Topology

public section

noncomputable section

/-! ### Step 4: Classical Limit Passage (`GGKTZ_revised.tex:2530-2580`) -/

private lemma partialGrad_sub_norm_le {n m : ℕ} {T : ℝ}
    {u v : Euc n → ℝ → ℝ} {bound : ℝ}
    (hlim : ∀ α ∈ MultiIndex.degreeLeFinset n (m + 1), ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      |spatialPartial α u x t - spatialPartial α v x t| ≤ bound)
    {x : Euc n} {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖spatialGradVec u x t - spatialGradVec v x t‖ ≤ (n : ℝ) * bound := by
  rw [spatialGradVec_eq_sum_single, spatialGradVec_eq_sum_single, ← Finset.sum_sub_distrib]
  have hsum_eq :
      (∑ i : Fin n,
          (PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ u y t) x •
              (EuclideanSpace.single i (1 : ℝ) : Euc n) -
            PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ v y t) x •
              (EuclideanSpace.single i (1 : ℝ) : Euc n))) =
        ∑ i : Fin n,
          (spatialPartial (Pi.single i 1) u x t - spatialPartial (Pi.single i 1) v x t) •
            (EuclideanSpace.single i (1 : ℝ) : Euc n) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, spatialPartial_single_one, spatialPartial_single_one]
  rw [hsum_eq]
  refine (norm_sum_le Finset.univ _).trans ?_
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ‖(spatialPartial (Pi.single i 1) u x t - spatialPartial (Pi.single i 1) v x t) •
          (EuclideanSpace.single i (1 : ℝ) : Euc n)‖ ≤ bound := fun i _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, norm_single_one, mul_one]
    have hα : (Pi.single i 1 : MultiIndex n) ∈ MultiIndex.degreeLeFinset n (m + 1) := by
      rw [MultiIndex.mem_degreeLeFinset_iff, MultiIndex.degree_def]
      calc
        ∑ j : Fin n, (Pi.single i 1 : Fin n → ℕ) j = 1 := by simp
        _ ≤ m + 1 := Nat.le_add_left 1 m
    exact hlim (Pi.single i 1) hα x t ht
  have hle := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n)) _ bound hterm
  simpa [nsmul_eq_mul] using hle

private lemma laplacian_sub_abs_le {n m : ℕ} (hm : 1 ≤ m) {T : ℝ}
    {u v : Euc n → ℝ → ℝ} (hu : HasBoundedSpatialDerivs n T (m + 1) u)
    (hv : HasBoundedSpatialDerivs n T (m + 1) v) {bound : ℝ}
    (hlim : ∀ α ∈ MultiIndex.degreeLeFinset n (m + 1), ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      |spatialPartial α u x t - spatialPartial α v x t| ≤ bound)
    {x : Euc n} {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |Laplacian.laplacian (fun y ↦ u y t) x - Laplacian.laplacian (fun y ↦ v y t) x| ≤
      (n : ℝ) * bound := by
  have hu2 : ContDiff ℝ (2 : ℕ) (fun y ↦ u y t) :=
    (bd_contDiff_ns hu ht).of_le (by exact_mod_cast (by omega : 2 ≤ m + 1))
  have hv2 : ContDiff ℝ (2 : ℕ) (fun y ↦ v y t) :=
    (bd_contDiff_ns hv ht).of_le (by exact_mod_cast (by omega : 2 ≤ m + 1))
  rw [laplacian_eq_sum_partialDeriv hu2 x, laplacian_eq_sum_partialDeriv hv2 x,
    ← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
  refine (norm_sum_le Finset.univ _).trans ?_
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ‖spatialPartial (Pi.single i 2) u x t - spatialPartial (Pi.single i 2) v x t‖ ≤
        bound := fun i _ ↦ by
    rw [Real.norm_eq_abs]
    have hα : (Pi.single i 2 : MultiIndex n) ∈ MultiIndex.degreeLeFinset n (m + 1) := by
      rw [MultiIndex.mem_degreeLeFinset_iff, MultiIndex.degree_def]
      calc
        ∑ j : Fin n, (Pi.single i 2 : Fin n → ℕ) j = 2 := by simp
        _ ≤ m + 1 := by omega
    exact hlim (Pi.single i 2) hα x t ht
  have hle := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n)) _ bound hterm
  simpa [nsmul_eq_mul] using hle

/-- Step 4 limit passage (`GGKTZ_revised.tex:2530-2580`): uniform convergence in `C_b^{m+1}`
combined with
`C^m` residual decay yields a classical solution `u ∈ C_b^{m+1}` of `u_t + H(x, Du) - ε Δu = 0`
on `ℝⁿ × (0, T]` with initial datum `u(·, 0) = g`. -/
theorem nm_limit_sol {n m : ℕ} (hm : 1 ≤ m) {T ε M : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hM : 0 ≤ M) {H : Euc n → Euc n → ℝ} (hH : HamLocalSmooth n (m + 6) H) {g : Euc n → ℝ}
    (uSeq : ℕ → Euc n → ℝ → ℝ)
    (hu_cl : ∀ k : ℕ, IsClassicalParabolicSol n T (uSeq k))
    (hu_cb : ∀ k : ℕ, HasContBoundedSpatialDerivs n T (m + 1) (uSeq k))
    (hu_init : ∀ k : ℕ, ∀ x : Euc n, uSeq k x 0 = g x)
    (hu_M : ∀ k : ℕ, spatialNorm n T (m + 1) (uSeq k) ≤ M)
    (hres_bd : ∀ k : ℕ, HasBoundedSpatialDerivs n T m (viscousResidual T ε H (uSeq k)))
    {tail resTail : ℕ → ℝ} (htail_tend : Tendsto tail atTop (𝓝 0))
    (hres_tend : Tendsto resTail atTop (𝓝 0))
    (hcau : ∀ k j : ℕ, spatialNorm n T (m + 1) (fun x t ↦ uSeq (k + j) x t - uSeq k x t) ≤
      tail k)
    (hres_le : ∀ k : ℕ, spatialNorm n T m (viscousResidual T ε H (uSeq k)) ≤ resTail k) :
    ∃ u : Euc n → ℝ → ℝ,
      IsClassicalParabolicSol n T u ∧
      HasContBoundedSpatialDerivs n T (m + 1) u ∧
      (∀ x : Euc n, u x 0 = g x) ∧
      (∀ x : Euc n, ∀ t ∈ Set.Ioc 0 T, viscousResidual T ε H u x t = 0) ∧
      (∀ k : ℕ, spatialNorm n T (m + 1) (fun x t ↦ uSeq k x t - u x t) ≤ tail k) := by
  have hcau_pt : ∀ k j : ℕ, ∀ α ∈ MultiIndex.degreeLeFinset n (m + 1), ∀ x : Euc n,
      ∀ t ∈ Set.Icc 0 T,
        |spatialPartial α (uSeq (k + j)) x t - spatialPartial α (uSeq k) x t| ≤ tail k := by
    intro k j α hα x t ht
    have hdeg : α.degree ≤ m + 1 := MultiIndex.mem_degreeLeFinset_iff.mp hα
    have hsub_bd := (hu_cb (k + j)).bounded.sub (hu_cb k).bounded
    have h1 := norm_spatialPartial_le hsub_bd hα x ht
    rw [spatialPartial_sub α
        ((bd_contDiff_ns (hu_cb (k + j)).bounded ht).of_le (by exact_mod_cast hdeg)).contDiffAt
        ((bd_contDiff_ns (hu_cb k).bounded ht).of_le (by exact_mod_cast hdeg)).contDiffAt,
      Real.norm_eq_abs] at h1
    exact h1.trans (hcau k j)
  obtain ⟨u, hu_u_cb, hu_lim⟩ :=
    uniform_limit_hasContBoundedSpatialDerivs (Nat.succ_pos m) uSeq hu_cb htail_tend hcau_pt
  have h00 : (0 : MultiIndex n) ∈ MultiIndex.degreeLeFinset n (m + 1) :=
    MultiIndex.mem_degreeLeFinset_iff.mpr (by simp)
  have htail_nn : ∀ k : ℕ, 0 ≤ tail k := fun k ↦
    (abs_nonneg _).trans (hu_lim 0 h00 0 0 ⟨le_rfl, hT.le⟩ k)
  have hu_rate : ∀ k : ℕ,
      spatialNorm n T (m + 1) (fun x t ↦ uSeq k x t - u x t) ≤ tail k := fun k ↦ by
    refine spatialNorm_le (htail_nn k) fun α hα x t ht ↦ ?_
    have hdeg : α.degree ≤ m + 1 := MultiIndex.mem_degreeLeFinset_iff.mp hα
    rw [spatialPartial_sub α
        ((bd_contDiff_ns (hu_cb k).bounded ht).of_le (by exact_mod_cast hdeg)).contDiffAt
        ((bd_contDiff_ns hu_u_cb.bounded ht).of_le (by exact_mod_cast hdeg)).contDiffAt,
      Real.norm_eq_abs]
    exact hu_lim α hα x t ht k
  have hu_g : ∀ x : Euc n, u x 0 = g x := fun x ↦ by
    have hzero : |u x 0 - g x| ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds htail_tend
        (Eventually.of_forall fun k ↦ ?_)
      have h1 := hu_lim 0 h00 x 0 ⟨le_rfl, hT.le⟩ k
      rw [spatialPartial_zero, spatialPartial_zero, hu_init k x, abs_sub_comm] at h1
      exact h1
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
  have hgrad_diff : ∀ k : ℕ, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialGradVec (uSeq k) x t - spatialGradVec u x t‖ ≤ (n : ℝ) * tail k :=
    fun k x t ht ↦ partialGrad_sub_norm_le (fun α hα y s hs ↦ hu_lim α hα y s hs k) ht
  have hlapl_diff : ∀ k : ℕ, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      |Laplacian.laplacian (fun y ↦ uSeq k y t) x - Laplacian.laplacian (fun y ↦ u y t) x| ≤
        (n : ℝ) * tail k := fun k x t ht ↦
    laplacian_sub_abs_le hm (hu_cb k).bounded hu_u_cb.bounded
      (fun α hα y s hs ↦ hu_lim α hα y s hs k) ht
  let R : ℝ := (n : ℝ) * max M (spatialNorm n T (m + 1) u) + 1
  have hR_nn : 0 ≤ R := add_nonneg
    (mul_nonneg (Nat.cast_nonneg n) (le_trans hM (le_max_left _ _))) zero_le_one
  obtain ⟨M_H, hM_H⟩ := hH R hR_nn
  rw [hasBoundedJointDerivsOnBall_iff] at hM_H
  have hMH_nn : 0 ≤ M_H := hM_H.1
  have hDu_ball : ∀ k : ℕ, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialGradVec (uSeq k) x t‖ ≤ R := fun k x t ht ↦ by
    have h1 := (norm_le_spatialNorm ((hu_cb k).bounded.mono (by omega : 1 ≤ m + 1)).spatialGradVec
      x ht).trans (spatialNorm_spatialGradVec_le ((hu_cb k).bounded.mono (by omega : 1 ≤ m + 1)))
    have h2 : spatialNorm n T 1 (uSeq k) ≤ spatialNorm n T (m + 1) (uSeq k) :=
      spatialNorm_mono (hu_cb k).bounded (by omega)
    have h3 : (n : ℝ) * spatialNorm n T (m + 1) (uSeq k) ≤
        (n : ℝ) * max M (spatialNorm n T (m + 1) u) :=
      mul_le_mul_of_nonneg_left ((hu_M k).trans (le_max_left _ _)) (Nat.cast_nonneg n)
    have h4 := h1.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)).trans h3)
    exact h4.trans (le_add_of_nonneg_right zero_le_one)
  have hDu_lim_ball : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖spatialGradVec u x t‖ ≤ R :=
    fun x t ht ↦ by
      have h1 := (norm_le_spatialNorm
        (hu_u_cb.bounded.mono (by omega : 1 ≤ m + 1)).spatialGradVec x ht).trans
        (spatialNorm_spatialGradVec_le (hu_u_cb.bounded.mono (by omega : 1 ≤ m + 1)))
      have h2 : spatialNorm n T 1 u ≤ spatialNorm n T (m + 1) u :=
        spatialNorm_mono hu_u_cb.bounded (by omega)
      have h3 : (n : ℝ) * spatialNorm n T (m + 1) u ≤
          (n : ℝ) * max M (spatialNorm n T (m + 1) u) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg n)
      have h4 := h1.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)).trans h3)
      exact h4.trans (le_add_of_nonneg_right zero_le_one)
  have hH_lip : ∀ x : Euc n, ∀ p q : Euc n, ‖p‖ ≤ R → ‖q‖ ≤ R →
      |H x p - H x q| ≤ (n : ℝ) * M_H * ‖p - q‖ := fun x p q hp hq ↦ by
    have hH1 : ContDiff ℝ (1 : ℕ) (fun r : Euc n ↦ H x r) :=
      (hM_H.2.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 6))).comp
        (contDiff_const.prodMk contDiff_id)
    have hdiff : ∀ r ∈ Metric.closedBall (0 : Euc n) R, DifferentiableAt ℝ (fun y ↦ H x y) r :=
      fun r _ ↦ (hH1.differentiable one_ne_zero).differentiableAt
    have hfderiv : ∀ r ∈ Metric.closedBall (0 : Euc n) R,
        ‖fderiv ℝ (fun y ↦ H x y) r‖ ≤ (n : ℝ) * M_H := fun r hr ↦ by
      refine norm_fderiv_le_of_partialDeriv_le hMH_nn fun j ↦ ?_
      have hjp := hM_H.2.2 (0 : MultiIndex n) (Pi.single j 1) (by
        rw [MultiIndex.degree_zero, MultiIndex.degree_def]
        have hsum : (∑ l : Fin n, (Pi.single j 1 : Fin n → ℕ) l) = 1 := by simp
        rw [hsum]; omega) x r (mem_closedBall_zero_iff.mp hr)
      simpa only [jointPartial_def, MultiIndex.partialDerivAlpha_zero,
        MultiIndex.partialDerivAlpha_single_one] using hjp
    rw [← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hfderiv (convex_closedBall (0 : Euc n) R)
      (mem_closedBall_zero_iff.mpr hq) (mem_closedBall_zero_iff.mpr hp)
  have hH_diff : ∀ k : ℕ, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      |H x (spatialGradVec (uSeq k) x t) - H x (spatialGradVec u x t)| ≤
        ((n : ℝ) * M_H) * ((n : ℝ) * tail k) := fun k x t ht ↦
    (hH_lip x _ _ (hDu_ball k x t ht) (hDu_lim_ball x t ht)).trans
      (mul_le_mul_of_nonneg_left (hgrad_diff k x t ht) (mul_nonneg (Nat.cast_nonneg n) hMH_nn))
  let δSeq : ℕ → ℝ := fun k ↦ resTail k + ((n : ℝ) * M_H * (n : ℝ) + ε * (n : ℝ)) * tail k
  have hδ_tend : Tendsto δSeq atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ ((n : ℝ) * M_H * (n : ℝ) + ε * (n : ℝ)) * tail k) atTop (𝓝 0) := by
      simpa only [mul_zero] using htail_tend.const_mul ((n : ℝ) * M_H * (n : ℝ) + ε * (n : ℝ))
    simpa only [add_zero] using hres_tend.add hmul
  have htd_eq : ∀ x : Euc n, ∀ t ∈ Set.Ioc 0 T,
      HasDerivWithinAt (u x) (ε * Laplacian.laplacian (fun y ↦ u y t) x -
        H x (spatialGradVec u x t)) (Set.Icc 0 T) t := fun x t ht ↦ by
    let ψ : ℝ → ℝ := fun s ↦ ε * Laplacian.laplacian (fun y ↦ u y s) x -
      H x (spatialGradVec u x s)
    have hmap : ContinuousOn (fun s : ℝ ↦ (x, s)) (Set.Icc 0 T) :=
      continuousOn_const.prodMk continuousOn_id
    have hm_to : Set.MapsTo (fun s : ℝ ↦ (x, s)) (Set.Icc 0 T) (Set.univ ×ˢ Set.Icc 0 T) :=
      fun s hs ↦ ⟨trivial, hs⟩
    have hΔ_cont :
        ContinuousOn (fun s ↦ Laplacian.laplacian (fun y ↦ u y s) x) (Set.Icc 0 T) :=
      (((hu_u_cb.mono (by omega : 0 + 2 ≤ m + 1)).laplacian.cont_zero).comp hmap hm_to).congr
        fun s _ ↦ by rw [Function.comp_apply, Function.uncurry_apply_pair]
    have hDu_cont : ContinuousOn (fun s ↦ spatialGradVec u x s) (Set.Icc 0 T) :=
      (((hu_u_cb.mono (by omega : 0 + 1 ≤ m + 1)).spatialGradVec.cont_zero).comp
        hmap hm_to).congr fun s _ ↦ by rw [Function.comp_apply, Function.uncurry_apply_pair]
    have hH_cont : Continuous (fun q : Euc n ↦ H x q) :=
      hM_H.2.1.continuous.comp (continuous_const.prodMk continuous_id)
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 T) :=
      (continuousOn_const.mul hΔ_cont).sub (hH_cont.comp_continuousOn hDu_cont)
    have htd_bd : ∀ k : ℕ, ∀ s ∈ Set.Ioc 0 T, |timeDeriv T (uSeq k) x s - ψ s| ≤ δSeq k := by
      intro k s hs
      have hres_s : |viscousResidual T ε H (uSeq k) x s| ≤ resTail k := by
        have h1 := norm_le_spatialNorm (hres_bd k) x ⟨hs.1.le, hs.2⟩
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (hres_le k)
      have hsplit : timeDeriv T (uSeq k) x s - ψ s =
          viscousResidual T ε H (uSeq k) x s -
            (H x (spatialGradVec (uSeq k) x s) - H x (spatialGradVec u x s)) +
            ε * (Laplacian.laplacian (fun y ↦ uSeq k y s) x -
              Laplacian.laplacian (fun y ↦ u y s) x) := by
        dsimp only [ψ, viscousResidual]; ring
      rw [hsplit]
      have htri1 := abs_add_le
        (viscousResidual T ε H (uSeq k) x s -
          (H x (spatialGradVec (uSeq k) x s) - H x (spatialGradVec u x s)))
        (ε * (Laplacian.laplacian (fun y ↦ uSeq k y s) x -
          Laplacian.laplacian (fun y ↦ u y s) x))
      have htri2 := abs_sub (viscousResidual T ε H (uSeq k) x s)
        (H x (spatialGradVec (uSeq k) x s) - H x (spatialGradVec u x s))
      have htri := htri1.trans (add_le_add htri2 le_rfl)
      have hε_lapl :
          |ε * (Laplacian.laplacian (fun y ↦ uSeq k y s) x -
              Laplacian.laplacian (fun y ↦ u y s) x)| ≤ ε * ((n : ℝ) * tail k) := by
        rw [abs_mul, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left (hlapl_diff k x s ⟨hs.1.le, hs.2⟩) hε.le
      refine (htri.trans (add_le_add (add_le_add hres_s
        (hH_diff k x s ⟨hs.1.le, hs.2⟩)) hε_lapl)).trans_eq ?_
      dsimp only [δSeq]; ring
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    obtain ⟨η, hη, hη_bd⟩ := Metric.continuousWithinAt_iff.mp
      (hψ_cont t ⟨ht.1.le, ht.2⟩) (δ / 2) (half_pos hδ)
    refine ⟨η, hη, fun {s} hs hdist ↦ ?_⟩
    have hs_cc : s ∈ Set.Icc 0 T := hs.1
    have hs_ne : s ≠ t := Set.mem_singleton_iff.not.mp hs.2
    have hslope_bd : ∀ k : ℕ, |slope (uSeq k x) t s - ψ t| ≤ δSeq k + δ / 2 := fun k ↦ by
      rcases lt_or_gt_of_ne hs_ne with hst | hts
      · obtain ⟨ξ, hξ_oo, hξ_eq⟩ := exists_hasDerivAt_eq_slope (uSeq k x)
          (timeDeriv T (uSeq k) x) hst
          (((hu_cl k).cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun r hr ↦ ⟨trivial, hr⟩).mono (Set.Icc_subset_Icc hs_cc.1 ht.2))
          fun r hr ↦ (hu_cl k).diff_time x r ⟨lt_of_le_of_lt hs_cc.1 hr.1, hr.2.le.trans ht.2⟩
            |>.hasDerivAt (Icc_mem_nhds (lt_of_le_of_lt hs_cc.1 hr.1) (hr.2.trans_le ht.2))
        have hξ_oc : ξ ∈ Set.Ioc 0 T :=
          ⟨lt_of_le_of_lt hs_cc.1 hξ_oo.1, hξ_oo.2.le.trans ht.2⟩
        have hξ_dist : dist ξ t < η := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hξ_oo.2)]
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hst)] at hdist
          linarith [hξ_oo.1, hξ_oo.2]
        have hψ_diff : |ψ ξ - ψ t| ≤ δ / 2 :=
          (hη_bd ⟨hξ_oc.1.le, hξ_oc.2⟩ hξ_dist).le
        have hslope_eq : slope (uSeq k x) t s = timeDeriv T (uSeq k) x ξ := by
          rw [slope_comm, slope_def_field, ← hξ_eq]
        rw [hslope_eq]
        have htri : |timeDeriv T (uSeq k) x ξ - ψ t| ≤
            |timeDeriv T (uSeq k) x ξ - ψ ξ| + |ψ ξ - ψ t| := by
          calc
            |timeDeriv T (uSeq k) x ξ - ψ t|
              = |(timeDeriv T (uSeq k) x ξ - ψ ξ) + (ψ ξ - ψ t)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        exact htri.trans (add_le_add (htd_bd k ξ hξ_oc) hψ_diff)
      · obtain ⟨ξ, hξ_oo, hξ_eq⟩ := exists_hasDerivAt_eq_slope (uSeq k x)
          (timeDeriv T (uSeq k) x) hts
          (((hu_cl k).cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun r hr ↦ ⟨trivial, hr⟩).mono (Set.Icc_subset_Icc ht.1.le hs_cc.2))
          fun r hr ↦ (hu_cl k).diff_time x r ⟨ht.1.trans hr.1, hr.2.le.trans hs_cc.2⟩
            |>.hasDerivAt (Icc_mem_nhds (ht.1.trans hr.1) (hr.2.trans_le hs_cc.2))
        have hξ_oc : ξ ∈ Set.Ioc 0 T := ⟨ht.1.trans hξ_oo.1, hξ_oo.2.le.trans hs_cc.2⟩
        have hξ_dist : dist ξ t < η := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ_oo.1)]
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)] at hdist
          linarith [hξ_oo.1, hξ_oo.2]
        have hψ_diff : |ψ ξ - ψ t| ≤ δ / 2 := (hη_bd ⟨hξ_oc.1.le, hξ_oc.2⟩ hξ_dist).le
        rw [slope_def_field, ← hξ_eq]
        have htri : |timeDeriv T (uSeq k) x ξ - ψ t| ≤
            |timeDeriv T (uSeq k) x ξ - ψ ξ| + |ψ ξ - ψ t| := by
          calc
            |timeDeriv T (uSeq k) x ξ - ψ t|
              = |(timeDeriv T (uSeq k) x ξ - ψ ξ) + (ψ ξ - ψ t)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        exact htri.trans (add_le_add (htd_bd k ξ hξ_oc) hψ_diff)
    have hpt_tend : ∀ y : Euc n, ∀ r ∈ Set.Icc 0 T,
        Tendsto (fun k ↦ uSeq k y r) atTop (𝓝 (u y r)) := fun y r hr ↦ by
      rw [Metric.tendsto_atTop]
      intro ε' hε'
      obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htail_tend ε' hε'
      refine ⟨K₀, fun k hk ↦ ?_⟩
      have h1 := hu_lim 0 h00 y r hr k
      rw [spatialPartial_zero, spatialPartial_zero] at h1
      have h2 := hK₀ k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (htail_nn k)] at h2
      rw [Real.dist_eq]
      exact h1.trans_lt h2
    have hslope_tend : Tendsto (fun k ↦ |slope (uSeq k x) t s - ψ t|) atTop
        (𝓝 (|slope (u x) t s - ψ t|)) := by
      have hs1 : Tendsto (fun k ↦ (uSeq k x s - uSeq k x t) / (s - t)) atTop
          (𝓝 ((u x s - u x t) / (s - t))) :=
        ((hpt_tend x s hs_cc).sub (hpt_tend x t ⟨ht.1.le, ht.2⟩)).div_const (s - t)
      have hs2 : Tendsto (fun k ↦ slope (uSeq k x) t s) atTop (𝓝 (slope (u x) t s)) := by
        simpa only [slope_def_field] using hs1
      exact (hs2.sub tendsto_const_nhds).abs
    have hδ_rhs : Tendsto (fun k ↦ δSeq k + δ / 2) atTop (𝓝 (0 + δ / 2)) :=
      hδ_tend.add tendsto_const_nhds
    have hlim_le := le_of_tendsto_of_tendsto hslope_tend hδ_rhs (Eventually.of_forall hslope_bd)
    rw [zero_add, ← Real.dist_eq] at hlim_le
    exact hlim_le.trans_lt (half_lt_self hδ)
  have hcl_u : IsClassicalParabolicSol n T u :=
    { cont := hu_u_cb.cont_zero
      spatial_bd := hu_u_cb.bounded.mono (by omega : 2 ≤ m + 1)
      diff_time := fun x t ht ↦ by
        have hda := htd_eq x t ht
        have heq := timeDeriv_eq_of_hasDerivWithinAt hT (Set.Ioc_subset_Icc_self ht) hda
        rwa [heq] }
  have hpde_u : ∀ x : Euc n, ∀ t ∈ Set.Ioc 0 T, viscousResidual T ε H u x t = 0 := fun x t ht ↦ by
    have heq := timeDeriv_eq_of_hasDerivWithinAt hT (Set.Ioc_subset_Icc_self ht) (htd_eq x t ht)
    dsimp only [viscousResidual]
    rw [heq]; ring
  exact ⟨u, hcl_u, hu_u_cb, hu_g, hpde_u, hu_rate⟩

/-! ### Main Theorem 6.1 (`GGKTZ_revised.tex:1486-1540`) -/

/-- Internal version of Theorem 6.1 taking `InitGuessSmooth n m T g u0`. -/
theorem theorem_6_1_nash_moser_criterion_of_initGuess {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∃ a χ : ℝ, 1 < a ∧ a < 2 ∧ 1 < χ ∧ χ < 2 ∧
      ∀ (n m Nstar : ℕ), 1 ≤ m → m + 3 ≤ Nstar →
        ∀ (K : SmoothingKernel n Nstar) {T : ℝ}, 0 < T →
          ∀ (H : Euc n → Euc n → ℝ), HamLocalSmooth n (m + 6) H →
            ∀ (g : Euc n → ℝ) (u0 : Euc n → ℝ → ℝ), InitGuessSmooth n m T g u0 →
        ∃ Θ_star C : ℝ, 2 ≤ Θ_star ∧ 0 < C ∧
          ∀ {ε θ₀ : ℝ}, 0 < ε → ε ≤ 1 → Θ_star ≤ θ₀ → θ₀ ^ (-μ) ≤ ε →
            spatialNorm n T m (viscousResidual T ε H u0) ≤ θ₀ ^ (-a) →
            ∃ (uSeq : ℕ → Euc n → ℝ → ℝ) (u : Euc n → ℝ → ℝ),
              uSeq 0 = u0 ∧
              (∀ k : ℕ, IsClassicalParabolicSol n T (uSeq k) ∧
                (∀ x : Euc n, uSeq k x 0 = g x) ∧
                HasContBoundedSpatialDerivs n T (m + 4) (uSeq k)) ∧
              (∀ k : ℕ, SolvesViscousLin n T ε
                (fun x t ↦ hamGradP H x (spatialGradVec
                  (smoothedIterate K (θ₀ ^ (χ ^ k)) g (uSeq k)) x t))
                (fun x t ↦ -smoothOp K (θ₀ ^ (χ ^ k))
                  (viscousResidual T ε H (uSeq k)) x t)
                (fun x t ↦ uSeq (k + 1) x t - uSeq k x t)) ∧
              (∀ uSeq' : ℕ → Euc n → ℝ → ℝ, uSeq' 0 = u0 →
                (∀ k : ℕ, SolvesViscousLin n T ε
                  (fun x t ↦ hamGradP H x (spatialGradVec
                    (smoothedIterate K (θ₀ ^ (χ ^ k)) g (uSeq' k)) x t))
                  (fun x t ↦ -smoothOp K (θ₀ ^ (χ ^ k))
                    (viscousResidual T ε H (uSeq' k)) x t)
                  (fun x t ↦ uSeq' (k + 1) x t - uSeq' k x t)) →
                ∀ k : ℕ, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, uSeq' k x t = uSeq k x t) ∧
              (∀ k : ℕ, spatialNorm n T m (viscousResidual T ε H (uSeq k)) ≤
                θ₀ ^ (-a * χ ^ k)) ∧
              IsClassicalParabolicSol n T u ∧
              HasContBoundedSpatialDerivs n T (m + 1) u ∧
              (∀ x : Euc n, u x 0 = g x) ∧
              (∀ x : Euc n, ∀ t ∈ Set.Ioc 0 T, viscousResidual T ε H u x t = 0) ∧
              (∀ k : ℕ, spatialNorm n T (m + 1) (fun x t ↦ uSeq k x t - u x t) ≤
                C * (θ₀ ^ (1 - a)) ^ (χ ^ k)) := by
  let a : ℝ := nmExpA
  let χ : ℝ := nmExpChi μ
  have ha_gt1 : 1 < a := nmExpA_gt_one
  have ha_lt2 : a < 2 := nmExpA_lt_two
  have hχ_gt1 : 1 < χ := nmExpChi_gt_one hμ1
  have hχ_lt2 : χ < 2 := (nmExpChi_lt_four_thirds hμ0).trans (by norm_num)
  have hσ0 : 0 ≤ nmSigma μ := (nmSigma_pos hμ0 hμ1).le
  have hσ1 : nmSigma μ < 1 := nmSigma_lt_one hμ0 hμ1
  obtain ⟨C_tail, hC_tail, htail_sum⟩ := nm_superexp_tail_sum ha_gt1 hχ_gt1
  refine ⟨a, χ, ha_gt1, ha_lt2, hχ_gt1, hχ_lt2, fun n m Nstar hm hNstar K T hT H hH g u0 hu0 ↦ ?_⟩
  obtain ⟨Θ_star, M, C_step, hΘ_ge2, hM_nn, hC_step, hboot_ind⟩ :=
    nm_bootstrap_induction n m Nstar hm hNstar K hT hμ0 hμ1 H hH g u0 hu0
  refine ⟨Θ_star, C_step * C_tail, hΘ_ge2, mul_pos hC_step hC_tail, ?_⟩
  intro ε θ₀ hε hε1 hΘ_le hboot hR0
  have hθ : 2 ≤ θ₀ := hΘ_ge2.trans hΘ_le
  have hθ_pos : 0 < θ₀ := by linarith
  have h_ind := hboot_ind hε hε1 hθ hΘ_le hboot hR0
  let uSeq : ℕ → Euc n → ℝ → ℝ := nmSeq hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0
  let stSeq : ℕ → NMState n m T ε (nmSigma μ) H g :=
    nmStateSeq hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0
  have hu_sub_rate : ∀ k j : ℕ,
      spatialNorm n T (m + 1) (fun x t ↦ uSeq (k + j) x t - uSeq k x t) ≤
        C_step * C_tail * (θ₀ ^ (1 - a)) ^ (χ ^ k) := by
    intro k j
    have hsum_eq : (fun x t ↦ uSeq (k + j) x t - uSeq k x t) =
        fun x t ↦ ∑ r ∈ Finset.range j,
          nmCorr hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 (k + r) x t :=
      funext fun x ↦ funext fun t ↦ nmSeq_sub_eq_sum_corr hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0
        k j x t
    rw [hsum_eq]
    have htri := spatialNorm_finset_sum_le (Finset.range j)
      (fun r x t ↦ nmCorr hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 (k + r) x t)
      fun r _ ↦ ((nmCorr_solves hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 (k + r)).2.bounded.mono
        (by omega : m + 1 ≤ m + 4))
    have hterm_le : ∀ r ∈ Finset.range j,
        spatialNorm n T (m + 1) (nmCorr hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 (k + r)) ≤
          C_step * (nmScale θ₀ χ (k + r)) ^ (1 - a) := fun r _ ↦ (h_ind (k + r)).2.2
    have hsum1 := htri.2.trans (Finset.sum_le_sum hterm_le)
    rw [← Finset.mul_sum] at hsum1
    have htail_j := mul_le_mul_of_nonneg_left (htail_sum hθ k j) hC_step.le
    have hpow_eq : (nmScale θ₀ χ k) ^ (1 - a) = (θ₀ ^ (1 - a)) ^ (χ ^ k) := by
      dsimp only [nmScale]
      rw [← Real.rpow_mul hθ_pos.le, ← Real.rpow_mul hθ_pos.le, mul_comm (χ ^ k) (1 - a)]
    exact hsum1.trans ((htail_j.trans_eq (by rw [hpow_eq])).trans_eq (by ring))
  have htail_tend : Tendsto (fun k : ℕ ↦ C_step * C_tail * (θ₀ ^ (1 - a)) ^ (χ ^ k)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (nmScale θ₀ χ k) ^ (-(a - 1))) atTop (𝓝 0) :=
      nmScale_rpow_neg_tendsto_zero (sub_pos.mpr ha_gt1) hχ_gt1 hθ
    have h2 : (fun k : ℕ ↦ C_step * C_tail * (θ₀ ^ (1 - a)) ^ (χ ^ k)) =
        fun k : ℕ ↦ C_step * C_tail * (nmScale θ₀ χ k) ^ (-(a - 1)) := by
      funext k
      have heq : (θ₀ ^ (1 - a)) ^ (χ ^ k) = (nmScale θ₀ χ k) ^ (-(a - 1)) := by
        dsimp only [nmScale]
        rw [← Real.rpow_mul hθ_pos.le, ← Real.rpow_mul hθ_pos.le]
        congr 1; ring
      rw [heq]
    rw [h2]
    simpa only [mul_zero] using h1.const_mul (C_step * C_tail)
  have hres_tend : Tendsto (fun k : ℕ ↦ (nmScale θ₀ χ k) ^ (-a)) atTop (𝓝 0) :=
    nmScale_rpow_neg_tendsto_zero (by linarith) hχ_gt1 hθ
  obtain ⟨u, hu_cl, hu_cb, hu_g, hpde_u, hu_rate⟩ :=
    nm_limit_sol hm hT hε hM_nn hH uSeq (fun k ↦ (stSeq k).classical)
      (fun k ↦ (stSeq k).u_cb.mono (by omega : m + 1 ≤ m + 4))
      (fun k ↦ (stSeq k).init_eq) (fun k ↦ (h_ind k).2.1)
      (fun k ↦ (stSeq k).res_cb.bounded.mono (by omega : m ≤ m + 3))
      htail_tend hres_tend hu_sub_rate fun k ↦ (h_ind k).1
  refine ⟨uSeq, u, nmSeq_zero hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0,
    fun k ↦ ⟨(stSeq k).classical, (stSeq k).init_eq, (stSeq k).u_cb⟩,
    fun k ↦ (nmCorr_solves hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 k).1, ?_,
    fun k ↦ ?_, hu_cl, hu_cb, hu_g, hpde_u, hu_rate⟩
  · intro uSeq' hu0' hstep' k x t ht
    exact nm_iterates_unique hm hT hε hε1 hθ hχ_gt1 hσ0 hσ1 K hH hu0 uSeq' hu0' hstep' k x t ht
  · have hpow : (nmScale θ₀ χ k) ^ (-a) = θ₀ ^ (-a * χ ^ k) := by
      dsimp only [nmScale]
      rw [← Real.rpow_mul hθ_pos.le, mul_comm (χ ^ k) (-a)]
    exact (h_ind k).1.trans_eq hpow

/-- **Theorem 6.1 (`thm:criterion-new`, `GGKTZ_revised.tex:1486-1540`)**:
Small-viscosity Nash--Moser
convergence criterion with the exact isotropic space--time hypothesis `IsotropicCb n T (m + 6) u0`
and `u0(·, 0) = g` stated in the paper. -/
theorem theorem_6_1_nash_moser_criterion {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∃ a χ : ℝ, 1 < a ∧ a < 2 ∧ 1 < χ ∧ χ < 2 ∧
      ∀ (n m Nstar : ℕ), 1 ≤ m → m + 3 ≤ Nstar →
        ∀ (K : SmoothingKernel n Nstar) {T : ℝ}, 0 < T →
          ∀ (H : Euc n → Euc n → ℝ), HamLocalSmooth n (m + 6) H →
            ∀ (g : Euc n → ℝ) (u0 : Euc n → ℝ → ℝ),
              IsotropicCb n T (m + 6) u0 → (∀ x : Euc n, u0 x 0 = g x) →
        ∃ Θ_star C : ℝ, 2 ≤ Θ_star ∧ 0 < C ∧
          ∀ {ε θ₀ : ℝ}, 0 < ε → ε ≤ 1 → Θ_star ≤ θ₀ → θ₀ ^ (-μ) ≤ ε →
            spatialNorm n T m (viscousResidual T ε H u0) ≤ θ₀ ^ (-a) →
            ∃ (uSeq : ℕ → Euc n → ℝ → ℝ) (u : Euc n → ℝ → ℝ),
              uSeq 0 = u0 ∧
              (∀ k : ℕ, IsClassicalParabolicSol n T (uSeq k) ∧
                (∀ x : Euc n, uSeq k x 0 = g x) ∧
                HasContBoundedSpatialDerivs n T (m + 4) (uSeq k)) ∧
              (∀ k : ℕ, SolvesViscousLin n T ε
                (fun x t ↦ hamGradP H x (spatialGradVec
                  (smoothedIterate K (θ₀ ^ (χ ^ k)) g (uSeq k)) x t))
                (fun x t ↦ -smoothOp K (θ₀ ^ (χ ^ k))
                  (viscousResidual T ε H (uSeq k)) x t)
                (fun x t ↦ uSeq (k + 1) x t - uSeq k x t)) ∧
              (∀ uSeq' : ℕ → Euc n → ℝ → ℝ, uSeq' 0 = u0 →
                (∀ k : ℕ, SolvesViscousLin n T ε
                  (fun x t ↦ hamGradP H x (spatialGradVec
                    (smoothedIterate K (θ₀ ^ (χ ^ k)) g (uSeq' k)) x t))
                  (fun x t ↦ -smoothOp K (θ₀ ^ (χ ^ k))
                    (viscousResidual T ε H (uSeq' k)) x t)
                  (fun x t ↦ uSeq' (k + 1) x t - uSeq' k x t)) →
                ∀ k : ℕ, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, uSeq' k x t = uSeq k x t) ∧
              (∀ k : ℕ, spatialNorm n T m (viscousResidual T ε H (uSeq k)) ≤
                θ₀ ^ (-a * χ ^ k)) ∧
              IsClassicalParabolicSol n T u ∧
              HasContBoundedSpatialDerivs n T (m + 1) u ∧
              (∀ x : Euc n, u x 0 = g x) ∧
              (∀ x : Euc n, ∀ t ∈ Set.Ioc 0 T, viscousResidual T ε H u x t = 0) ∧
              (∀ k : ℕ, spatialNorm n T (m + 1) (fun x t ↦ uSeq k x t - u x t) ≤
                C * (θ₀ ^ (1 - a)) ^ (χ ^ k)) := by
  obtain ⟨a, χ, ha1, ha2, hχ1, hχ2, hmain⟩ :=
    theorem_6_1_nash_moser_criterion_of_initGuess hμ0 hμ1
  exact ⟨a, χ, ha1, ha2, hχ1, hχ2, fun n m Nstar hm hNstar K T hT H hH g u0 hiso hinit ↦
    hmain n m Nstar hm hNstar K hT H hH g u0 (hiso.toInitGuessSmooth hinit)⟩

/-! ### Unconditional Section 6 Non-Vacuity & Non-Degeneracy Witness -/

private def witnessG6 (x : Euc 1) : ℝ := Real.sin (x.ofLp 0)

private def witnessU06 (x : Euc 1) (_t : ℝ) : ℝ := Real.sin (x.ofLp 0)

private def witnessH6 (x p : Euc 1) : ℝ :=
  -(1 / 4 : ℝ) - (1 / 4 : ℝ) * Real.cos (2 * x.ofLp 0) -
    (1 / 2 : ℝ) * Real.sin (x.ofLp 0) + (1 / 2 : ℝ) * (p.ofLp 0) ^ 2

private def coord0L1 : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)

private lemma coord0L1_apply (x : Euc 1) : coord0L1 x = x.ofLp 0 := rfl

private lemma partialDeriv_lift1 {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (x : Euc 1) :
    PaperLib.Analysis.PDE.partialDeriv (0 : Fin 1) (fun y : Euc 1 ↦ φ (y.ofLp 0)) x =
      deriv φ (x.ofLp 0) := by
  have hda : HasDerivAt φ (deriv φ (x.ofLp 0)) (coord0L1 x) := (hφ (x.ofLp 0)).hasDerivAt
  have hcomp : HasFDerivAt (fun y : Euc 1 ↦ φ (y.ofLp 0))
      ((deriv φ (x.ofLp 0)) • coord0L1) x :=
    hda.comp_hasFDerivAt x coord0L1.hasFDerivAt
  rw [PaperLib.Analysis.PDE.partialDeriv_def]
  dsimp only
  rw [hcomp.fderiv, smul_apply, smul_eq_mul, coord0L1_apply]
  have h1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1 := by simp
  rw [h1, mul_one]

private lemma contDiff_deriv_top {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := by
  have hfun : deriv φ = fun x : ℝ ↦
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ φ x) := by
    funext x
    have hdiff1 : ContDiff ℝ (1 : ℕ) φ := hφ.of_le (by simp)
    have hfd := ((hdiff1.differentiable one_ne_zero x).hasDerivAt.hasFDerivAt).fderiv
    rw [ContinuousLinearMap.apply_apply, hfd, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [hfun, contDiff_iff_contDiffAt]
  intro x
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x
    (hφ.contDiffAt.fderiv_right (by simp))

private lemma contDiff_iteratedDeriv_top (k : ℕ) : ∀ {φ : ℝ → ℝ},
    ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) (_root_.iteratedDeriv k φ) := by
  induction k with
  | zero =>
    intro φ hφ
    simpa only [iteratedDeriv_zero] using hφ
  | succ k ih =>
    intro φ hφ
    have heq : _root_.iteratedDeriv (k + 1) φ = _root_.iteratedDeriv k (deriv φ) := by
      funext z; rw [iteratedDeriv_succ']
    rw [heq]
    exact ih (contDiff_deriv_top hφ)

private lemma iteratedDeriv_const_mul_top (c : ℝ) (k : ℕ) : ∀ {φ : ℝ → ℝ},
    ContDiff ℝ (⊤ : ℕ∞) φ → ∀ z : ℝ,
      _root_.iteratedDeriv k (fun t ↦ c * φ t) z = c * _root_.iteratedDeriv k φ z := by
  induction k with
  | zero => intro φ _ z; simp
  | succ k ih =>
    intro φ hφ z
    have hdiff1 : ContDiff ℝ (1 : ℕ) φ := hφ.of_le (by simp)
    have hd : deriv (fun t ↦ c * φ t) = fun t ↦ c * deriv φ t := by
      funext t
      exact ((hdiff1.differentiable one_ne_zero t).hasDerivAt.const_mul c).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hd]
    exact ih (contDiff_deriv_top hφ) z

private lemma iteratedDeriv_sub_top (k : ℕ) : ∀ {φ ψ : ℝ → ℝ},
    ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) ψ → ∀ z : ℝ,
      _root_.iteratedDeriv k (fun t ↦ φ t - ψ t) z =
        _root_.iteratedDeriv k φ z - _root_.iteratedDeriv k ψ z := by
  induction k with
  | zero => intro φ ψ _ _ z; simp
  | succ k ih =>
    intro φ ψ hφ hψ z
    have hφ1 : ContDiff ℝ (1 : ℕ) φ := hφ.of_le (by simp)
    have hψ1 : ContDiff ℝ (1 : ℕ) ψ := hψ.of_le (by simp)
    have hd : deriv (fun t ↦ φ t - ψ t) = fun t ↦ deriv φ t - deriv ψ t := by
      funext t
      exact ((hφ1.differentiable one_ne_zero t).hasDerivAt.sub
        (hψ1.differentiable one_ne_zero t).hasDerivAt).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', hd]
    exact ih (contDiff_deriv_top hφ) (contDiff_deriv_top hψ) z

private lemma partialDerivAlpha_lift1 {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (α : MultiIndex 1) (x : Euc 1) :
    α.partialDerivAlpha (fun y : Euc 1 ↦ φ (y.ofLp 0)) x =
      _root_.iteratedDeriv (α 0) φ (x.ofLp 0) := by
  have hα : α = Pi.single (0 : Fin 1) (α 0) := by
    funext i; fin_cases i; simp
  rw [hα, MultiIndex.partialDerivAlpha_single]
  suffices h : ∀ k : ℕ, ∀ y : Euc 1,
      ((PaperLib.Analysis.PDE.partialDeriv (0 : Fin 1))^[k] (fun z : Euc 1 ↦ φ (z.ofLp 0))) y =
        _root_.iteratedDeriv k φ (y.ofLp 0) from h (α 0) x
  intro k
  induction k with
  | zero => intro y; simp
  | succ k ih =>
    intro y
    rw [Function.iterate_succ_apply']
    have hfun : ((PaperLib.Analysis.PDE.partialDeriv (0 : Fin 1))^[k]
        (fun z : Euc 1 ↦ φ (z.ofLp 0))) = fun z ↦ _root_.iteratedDeriv k φ (z.ofLp 0) :=
      funext ih
    rw [hfun]
    have hcd_k := contDiff_iteratedDeriv_top k hφ
    have hcd1 : ContDiff ℝ (1 : ℕ) (_root_.iteratedDeriv k φ) := hcd_k.of_le (by simp)
    rw [partialDeriv_lift1 (hcd1.differentiable one_ne_zero) y, iteratedDeriv_succ]

private lemma abs_iteratedDeriv_trig_le (c : ℝ) : ∀ k : ℕ, ∀ z : ℝ,
    |_root_.iteratedDeriv k (fun t ↦ Real.sin (c * t)) z| ≤ |c| ^ k ∧
    |_root_.iteratedDeriv k (fun t ↦ Real.cos (c * t)) z| ≤ |c| ^ k := by
  intro k
  induction k with
  | zero =>
    intro z; simp [Real.abs_sin_le_one, Real.abs_cos_le_one]
  | succ k ih =>
    intro z
    have hsin_d : deriv (fun t : ℝ ↦ Real.sin (c * t)) = fun t ↦ c * Real.cos (c * t) := by
      funext t
      have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      exact ((Real.hasDerivAt_sin (c * t)).comp t h1).deriv |>.trans (by ring)
    have hcos_d : deriv (fun t : ℝ ↦ Real.cos (c * t)) = fun t ↦ (-c) * Real.sin (c * t) := by
      funext t
      have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      exact ((Real.hasDerivAt_cos (c * t)).comp t h1).deriv |>.trans (by ring)
    rw [iteratedDeriv_succ', hsin_d, iteratedDeriv_succ', hcos_d]
    have hsin_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.sin (c * t)) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have hcos_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.cos (c * t)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    rw [iteratedDeriv_const_mul_top c k hcos_cd z,
      iteratedDeriv_const_mul_top (-c) k hsin_cd z]
    refine ⟨?_, ?_⟩
    · rw [abs_mul, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih z).2 (abs_nonneg c)
    · rw [abs_mul, abs_neg, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih z).1 (abs_nonneg c)

private lemma abs_iteratedDeriv_half_sq_le {R q : ℝ} (hR : 0 ≤ R) (hq : |q| ≤ R) : ∀ k : ℕ,
    |_root_.iteratedDeriv k (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) q| ≤ (1 / 2) * R ^ 2 + R + 1 := by
  intro k
  have hd1 : deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) = fun t : ℝ ↦ t := by
    funext t
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
      have h2 := ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
      convert h2 using 1; ring
    exact h1.deriv
  have hd2 : deriv (fun t : ℝ ↦ t) = fun _ : ℝ ↦ (1 : ℝ) := deriv_id''
  rcases k with _ | _ | _ | k
  · simp only [iteratedDeriv_zero]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_pow]
    have hsq := pow_le_pow_left₀ (abs_nonneg q) hq 2
    linarith [sq_nonneg R]
  · rw [iteratedDeriv_one, hd1]
    linarith [sq_nonneg R]
  · rw [iteratedDeriv_succ', hd1, iteratedDeriv_one, hd2, abs_one]
    linarith [sq_nonneg R]
  · rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2]
    have h0 : _root_.iteratedDeriv (k + 1) (fun _ : ℝ ↦ (1 : ℝ)) q = 0 := by
      rw [iteratedDeriv_succ']
      simp
    rw [h0, abs_zero]
    nlinarith [sq_nonneg R]

private lemma witnessU06_timeDeriv (x : Euc 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    timeDeriv 1 witnessU06 x t = 0 :=
  timeDeriv_eq_of_hasDerivWithinAt (by norm_num : (0 : ℝ) < 1) ht
    (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (Real.sin (x.ofLp 0)))

private lemma witnessG6_spatial_cb :
    HasContBoundedSpatialDerivs 1 1 7 (fun x _ ↦ witnessG6 x) := by
  refine HasContBoundedSpatialDerivs.of_time_indep (by norm_num : (0 : ℝ) < 1) ?_
  refine (hasBoundedSpatialDerivs_iff (fun x _ ↦ witnessG6 x)).mpr ⟨fun _ _ ↦ ?_, ⟨1, ?_⟩⟩
  · exact (Real.contDiff_sin.comp coord0L1.contDiff).of_le le_top
  · intro α _ x t _
    dsimp only [witnessG6]
    rw [spatialPartial_def, partialDerivAlpha_lift1 Real.contDiff_sin α x, Real.norm_eq_abs]
    have hb := (abs_iteratedDeriv_trig_le (1 : ℝ) (α 0) (x.ofLp 0)).1
    simpa using hb

private lemma witnessU06_iso : IsotropicCb 1 1 7 witnessU06 :=
  witnessG6_spatial_cb.toIsotropicCb_of_time_indep (by norm_num : (0 : ℝ) < 1)

private lemma witnessH6_smooth : HamLocalSmooth 1 7 witnessH6 := by
  intro R hR
  refine ⟨(34 : ℝ) + (1 / 2 : ℝ) * R ^ 2 + R, ?_⟩
  refine (hasBoundedJointDerivsOnBall_iff 1 1 7 R _ witnessH6).mpr
    ⟨add_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg R))) hR, ?_, ?_⟩
  · have hcos_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : Euc 1 × Euc 1 ↦ Real.cos (2 * coord0L1 q.1)) :=
      Real.contDiff_cos.comp (contDiff_const.mul (coord0L1.contDiff.comp contDiff_fst))
    have hsin_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Euc 1 × Euc 1 ↦ Real.sin (coord0L1 q.1)) :=
      Real.contDiff_sin.comp (coord0L1.contDiff.comp contDiff_fst)
    have hsq_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Euc 1 × Euc 1 ↦ (coord0L1 q.2) ^ 2) :=
      (coord0L1.contDiff.comp contDiff_snd).pow 2
    have hcd_all : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry witnessH6) :=
      (((contDiff_const.sub (contDiff_const.mul hcos_cd)).sub (contDiff_const.mul hsin_cd)).add
        (contDiff_const.mul hsq_cd))
    exact hcd_all.of_le (by simp)
  · intro α β hdeg x p hp
    let φx : ℝ → ℝ := fun r ↦
      -(1 / 4 : ℝ) - (1 / 4 : ℝ) * Real.cos (2 * r) - (1 / 2 : ℝ) * Real.sin r
    let φp : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s ^ 2
    have hφx_cd : ContDiff ℝ (⊤ : ℕ∞) φx :=
      ((contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp
        (contDiff_const.mul contDiff_id)))).sub
        (contDiff_const.mul Real.contDiff_sin))
    have hφp_cd : ContDiff ℝ (⊤ : ℕ∞) φp := contDiff_const.mul (contDiff_id.pow 2)
    have hqp : |p.ofLp 0| ≤ R := by
      have h1 : |p.ofLp 0| ≤ ‖p‖ := PiLp.norm_apply_le p 0
      exact h1.trans hp
    have hsplit : ∀ (y q : Euc 1), witnessH6 y q = φx (y.ofLp 0) + φp (q.ofLp 0) :=
      fun _ _ ↦ rfl
    have hinner : ∀ y : Euc 1, β.partialDerivAlpha (fun q ↦ witnessH6 y q) p =
        _root_.iteratedDeriv (β 0) (fun s ↦ φx (y.ofLp 0) + φp s) (p.ofLp 0) := fun y ↦ by
      have hcd_y : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ φx (y.ofLp 0) + φp s) :=
        contDiff_const.add hφp_cd
      simpa only [hsplit y] using partialDerivAlpha_lift1 hcd_y β p
    rw [jointPartial_def]
    simp_rw [hinner]
    rcases Nat.eq_zero_or_pos (β 0) with hβ0 | hβpos
    · rw [hβ0]
      simp only [iteratedDeriv_zero]
      have houter : α.partialDerivAlpha (fun y : Euc 1 ↦ φx (y.ofLp 0) + φp (p.ofLp 0)) x =
          _root_.iteratedDeriv (α 0) (fun r ↦ φx r + φp (p.ofLp 0)) (x.ofLp 0) :=
        partialDerivAlpha_lift1 (hφx_cd.add contDiff_const) α x
      rw [houter, Real.norm_eq_abs]
      rcases Nat.eq_zero_or_pos (α 0) with hα0 | hαpos
      · rw [hα0, iteratedDeriv_zero]
        have hcos1 : |Real.cos (2 * x.ofLp 0)| ≤ 1 := Real.abs_cos_le_one _
        have hsin1 : |Real.sin (x.ofLp 0)| ≤ 1 := Real.abs_sin_le_one _
        have hφx_bd : |φx (x.ofLp 0)| ≤ 1 := by
          dsimp only [φx]
          have htri1 := abs_sub (-(1 / 4 : ℝ) - (1 / 4 : ℝ) * Real.cos (2 * x.ofLp 0))
            ((1 / 2 : ℝ) * Real.sin (x.ofLp 0))
          have htri2 := abs_sub (-(1 / 4 : ℝ)) ((1 / 4 : ℝ) * Real.cos (2 * x.ofLp 0))
          rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at htri2
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at htri2
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri1
          linarith
        have hφp_bd : |φp (p.ofLp 0)| ≤ (1 / 2 : ℝ) * R ^ 2 := by
          dsimp only [φp]
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hqp 2) (by norm_num)
        exact (abs_add_le _ _).trans (by linarith)
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hαpos.ne'
        rw [hk]
        have hφx1 : ContDiff ℝ (1 : ℕ) φx := hφx_cd.of_le (by simp)
        have hd_add : deriv (fun r : ℝ ↦ φx r + φp (p.ofLp 0)) = deriv φx := by
          funext r
          exact ((hφx1.differentiable one_ne_zero r).hasDerivAt.add_const _).deriv
        rw [iteratedDeriv_succ', hd_add, ← iteratedDeriv_succ']
        have hdeg_a : k + 1 ≤ 7 := by
          have hαd : α.degree = α 0 := by simp [MultiIndex.degree_def]
          omega
        let f1 : ℝ → ℝ := fun r ↦ -(1 / 4 : ℝ)
        let f2 : ℝ → ℝ := fun r ↦ (1 / 4 : ℝ) * Real.cos (2 * r)
        let f3 : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * Real.sin r
        have hf1_cd : ContDiff ℝ (⊤ : ℕ∞) f1 := contDiff_const
        have hf2_base : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ Real.cos (2 * r)) :=
          Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
        have hf2_cd : ContDiff ℝ (⊤ : ℕ∞) f2 := contDiff_const.mul hf2_base
        have hf3_cd : ContDiff ℝ (⊤ : ℕ∞) f3 := contDiff_const.mul Real.contDiff_sin
        have hφx_eq : φx = fun r ↦ (f1 r - f2 r) - f3 r := rfl
        rw [hφx_eq, iteratedDeriv_sub_top (k + 1) (hf1_cd.sub hf2_cd) hf3_cd,
          iteratedDeriv_sub_top (k + 1) hf1_cd hf2_cd]
        have hf1_0 : _root_.iteratedDeriv (k + 1) f1 (x.ofLp 0) = 0 := by
          dsimp only [f1]
          rw [iteratedDeriv_succ']
          have hd0 : deriv (fun _ : ℝ ↦ -(1 / 4 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) := by
            funext r; exact deriv_const r _
          rw [hd0]
          simp
        have hf2_bd : |_root_.iteratedDeriv (k + 1) f2 (x.ofLp 0)| ≤ 32 := by
          dsimp only [f2]
          rw [iteratedDeriv_const_mul_top (1 / 4 : ℝ) (k + 1) hf2_base (x.ofLp 0),
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          have hb2 := (abs_iteratedDeriv_trig_le (2 : ℝ) (k + 1) (x.ofLp 0)).2
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb2
          have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ 7 :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hdeg_a
          linarith [show (2 : ℝ) ^ 7 = 128 by norm_num]
        have hf3_bd : |_root_.iteratedDeriv (k + 1) f3 (x.ofLp 0)| ≤ 1 / 2 := by
          dsimp only [f3]
          rw [iteratedDeriv_const_mul_top (1 / 2 : ℝ) (k + 1) Real.contDiff_sin (x.ofLp 0),
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hb3 := (abs_iteratedDeriv_trig_le (1 : ℝ) (k + 1) (x.ofLp 0)).1
          simp only [one_mul, abs_one, one_pow] at hb3
          linarith
        rw [hf1_0, zero_sub, abs_sub_comm]
        have htri := (abs_add_le (_root_.iteratedDeriv (k + 1) f3 (x.ofLp 0))
          (_root_.iteratedDeriv (k + 1) f2 (x.ofLp 0))).trans (add_le_add hf3_bd hf2_bd)
        have hsub_neg : |_root_.iteratedDeriv (k + 1) f3 (x.ofLp 0) +
            _root_.iteratedDeriv (k + 1) f2 (x.ofLp 0)| =
            |_root_.iteratedDeriv (k + 1) f3 (x.ofLp 0) -
              (-_root_.iteratedDeriv (k + 1) f2 (x.ofLp 0))| := by
          congr 1; ring
        rw [← hsub_neg]
        exact htri.trans (by linarith [sq_nonneg R, hR])
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hβpos.ne'
      have hφp1 : ContDiff ℝ (1 : ℕ) φp := hφp_cd.of_le (by simp)
      have hindep : ∀ y : Euc 1,
          _root_.iteratedDeriv (β 0) (fun s ↦ φx (y.ofLp 0) + φp s) (p.ofLp 0) =
            _root_.iteratedDeriv (k + 1) φp (p.ofLp 0) := fun y ↦ by
        rw [hk, iteratedDeriv_succ']
        have hd_add : deriv (fun s : ℝ ↦ φx (y.ofLp 0) + φp s) = deriv φp := by
          funext s
          exact ((hφp1.differentiable one_ne_zero s).hasDerivAt.const_add _).deriv
        rw [hd_add, ← iteratedDeriv_succ']
      simp_rw [hindep]
      have houter : α.partialDerivAlpha
            (fun _ : Euc 1 ↦ _root_.iteratedDeriv (k + 1) φp (p.ofLp 0)) x =
          _root_.iteratedDeriv (α 0)
            (fun _ : ℝ ↦ _root_.iteratedDeriv (k + 1) φp (p.ofLp 0)) (x.ofLp 0) :=
        partialDerivAlpha_lift1 contDiff_const α x
      rw [houter, Real.norm_eq_abs]
      rcases Nat.eq_zero_or_pos (α 0) with hα0 | hαpos
      · rw [hα0, iteratedDeriv_zero]
        have hbd := abs_iteratedDeriv_half_sq_le hR hqp (k + 1)
        exact hbd.trans (by linarith)
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hαpos.ne'
        rw [hj, iteratedDeriv_succ']
        have hd0 : deriv (fun _ : ℝ ↦ _root_.iteratedDeriv (k + 1) φp (p.ofLp 0)) =
            fun _ : ℝ ↦ (0 : ℝ) := by
          funext r; exact deriv_const r _
        rw [hd0, show _root_.iteratedDeriv j (fun _ : ℝ ↦ (0 : ℝ)) (x.ofLp 0) = 0 by simp, abs_zero]
        exact add_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg R))) hR

private lemma witness_residual_eq (ε : ℝ) (x : Euc 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    viscousResidual 1 ε witnessH6 witnessU06 x t = (ε - 1 / 2) * Real.sin (x.ofLp 0) := by
  have htd := witnessU06_timeDeriv x ht
  have hgrad : spatialGradVec witnessU06 x t =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.cos (x.ofLp 0)) := by
    ext i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    rw [spatialGradVec_apply]
    dsimp only [witnessU06]
    rw [partialDeriv_lift1 Real.differentiable_sin x, Real.deriv_sin]
  have hlapl : Laplacian.laplacian (fun y ↦ witnessU06 y t) x = -Real.sin (x.ofLp 0) := by
    have hcd2 : ContDiff ℝ (2 : ℕ) (fun y : Euc 1 ↦ witnessU06 y t) :=
      (Real.contDiff_sin.comp coord0L1.contDiff).of_le le_top
    rw [laplacian_eq_sum_partialDeriv hcd2 x]
    rw [Finset.univ_unique, Finset.sum_singleton, spatialPartial_def]
    have hdef0 : (default : Fin 1) = 0 := rfl
    rw [hdef0]
    dsimp only [witnessU06]
    rw [partialDerivAlpha_lift1 Real.contDiff_sin (Pi.single 0 2) x]
    have hp : (Pi.single (0 : Fin 1) 2 : MultiIndex 1) 0 = 2 := by simp
    rw [hp, iteratedDeriv_succ', show deriv Real.sin = Real.cos from Real.deriv_sin,
      iteratedDeriv_one, Real.deriv_cos]
  have hH_val : witnessH6 x (spatialGradVec witnessU06 x t) =
      -(1 / 2 : ℝ) * Real.sin (x.ofLp 0) := by
    rw [hgrad]
    dsimp only [witnessH6]
    rw [Real.cos_two_mul]
    ring
  dsimp only [viscousResidual]
  rw [htd, hH_val, hlapl]
  ring

/-- Unconditional non-vacuity and non-degeneracy witness for `theorem_6_1_nash_moser_criterion`
(`n = 1, m = 1, N_* = 4, μ = 1/2, T = 1`), showing that an explicit smooth non-exact trigonometric
initial guess produces a classical Nash--Moser solution `u ≠ u⁰` with zero residual. -/
theorem witness_section_6 :
    ∃ (H : Euc 1 → Euc 1 → ℝ) (g : Euc 1 → ℝ) (u0 : Euc 1 → ℝ → ℝ)
      (a χ Θ_star C ε θ₀ : ℝ) (K : SmoothingKernel 1 4)
      (uSeq : ℕ → Euc 1 → ℝ → ℝ) (u : Euc 1 → ℝ → ℝ),
      HamLocalSmooth 1 7 H ∧
      IsotropicCb 1 1 7 u0 ∧
      (∀ x : Euc 1, u0 x 0 = g x) ∧
      1 < a ∧ a < 2 ∧ 1 < χ ∧ χ < 2 ∧ 2 ≤ Θ_star ∧ 0 < C ∧
      0 < ε ∧ ε ≤ 1 ∧ Θ_star ≤ θ₀ ∧ θ₀ ^ (-(1 / 2 : ℝ)) ≤ ε ∧
      spatialNorm 1 1 1 (viscousResidual 1 ε H u0) ≤ θ₀ ^ (-a) ∧
      uSeq 0 = u0 ∧
      (∀ k : ℕ, IsClassicalParabolicSol 1 1 (uSeq k) ∧
        (∀ x : Euc 1, uSeq k x 0 = g x) ∧
        HasContBoundedSpatialDerivs 1 1 5 (uSeq k)) ∧
      (∀ k : ℕ, SolvesViscousLin 1 1 ε
        (fun x t ↦ hamGradP H x (spatialGradVec
          (smoothedIterate K (θ₀ ^ (χ ^ k)) g (uSeq k)) x t))
        (fun x t ↦ -smoothOp K (θ₀ ^ (χ ^ k))
          (viscousResidual 1 ε H (uSeq k)) x t)
        (fun x t ↦ uSeq (k + 1) x t - uSeq k x t)) ∧
      (∀ k : ℕ, spatialNorm 1 1 1 (viscousResidual 1 ε H (uSeq k)) ≤
        θ₀ ^ (-a * χ ^ k)) ∧
      IsClassicalParabolicSol 1 1 u ∧
      HasContBoundedSpatialDerivs 1 1 2 u ∧
      (∀ x : Euc 1, u x 0 = g x) ∧
      (∀ x : Euc 1, ∀ t ∈ Set.Ioc 0 1, viscousResidual 1 ε H u x t = 0) ∧
      (∀ k : ℕ, spatialNorm 1 1 2 (fun x t ↦ uSeq k x t - u x t) ≤
        C * (θ₀ ^ (1 - a)) ^ (χ ^ k)) ∧
      u ≠ u0 := by
  let K : SmoothingKernel 1 4 := Classical.choice (exists_smoothingKernel 1 4)
  obtain ⟨a, χ, ha_gt1, ha_lt2, hχ_gt1, hχ_lt2, hcrit⟩ :=
    theorem_6_1_nash_moser_criterion (μ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨Θ_star, C, hΘ_ge2, hC_pos, hsolve⟩ :=
    hcrit 1 1 4 le_rfl le_rfl K (by norm_num : (0 : ℝ) < 1) witnessH6 witnessH6_smooth
      witnessG6 witnessU06 witnessU06_iso (fun _ ↦ rfl)
  let θ₀ : ℝ := max Θ_star 4
  have hθ_geΘ : Θ_star ≤ θ₀ := le_max_left _ _
  have hθ_ge4 : 4 ≤ θ₀ := le_max_right _ _
  have hθ_ge1 : 1 ≤ θ₀ := by linarith
  have hθ_pos : 0 < θ₀ := by linarith
  have hpow_pos : 0 < θ₀ ^ (-a) := Real.rpow_pos_of_pos hθ_pos (-a)
  have hpow_le1 : θ₀ ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hθ_ge1 (by linarith)
  let ε : ℝ := 1 / 2 + (1 / 2 : ℝ) * θ₀ ^ (-a)
  have hε_gt_half : 1 / 2 < ε := by dsimp only [ε]; linarith
  have hε_pos : 0 < ε := by linarith
  have hε_le1 : ε ≤ 1 := by dsimp only [ε]; linarith
  have hboot : θ₀ ^ (-(1 / 2 : ℝ)) ≤ ε := by
    have h4 : θ₀ ^ (-(1 / 2 : ℝ)) ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 4) hθ_ge4 (by norm_num)
    have h4_half : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      have h42 : (4 : ℝ) = 2 ^ 2 := by norm_num
      have h4_sqrt : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [← Real.sqrt_eq_rpow, h42, Real.sqrt_sq (by norm_num)]
      rw [Real.rpow_neg (by norm_num), h4_sqrt]
      norm_num
    linarith [h4.trans_eq h4_half, hε_gt_half]
  have hR0_le : spatialNorm 1 1 1 (viscousResidual 1 ε witnessH6 witnessU06) ≤ θ₀ ^ (-a) := by
    refine spatialNorm_le hpow_pos.le fun α _ x t ht ↦ ?_
    have hres_fun : (fun y : Euc 1 ↦ viscousResidual 1 ε witnessH6 witnessU06 y t) =
        fun y ↦ (ε - 1 / 2) * Real.sin (y.ofLp 0) :=
      funext fun y ↦ witness_residual_eq ε y ht
    rw [spatialPartial_def, hres_fun,
      partialDerivAlpha_lift1 (contDiff_const.mul Real.contDiff_sin) α x,
      iteratedDeriv_const_mul_top (ε - 1 / 2) (α 0) Real.contDiff_sin (x.ofLp 0),
      Real.norm_eq_abs, abs_mul, abs_of_pos (sub_pos.mpr hε_gt_half)]
    have hsin_bd := (abs_iteratedDeriv_trig_le (1 : ℝ) (α 0) (x.ofLp 0)).1
    simp only [one_mul, abs_one, one_pow] at hsin_bd
    have hε_half : ε - 1 / 2 = (1 / 2 : ℝ) * θ₀ ^ (-a) := by dsimp only [ε]; ring
    calc
      (ε - 1 / 2) * |_root_.iteratedDeriv (α 0) Real.sin (x.ofLp 0)|
        ≤ (ε - 1 / 2) * 1 := mul_le_mul_of_nonneg_left hsin_bd (sub_nonneg.mpr hε_gt_half.le)
      _ = (1 / 2 : ℝ) * θ₀ ^ (-a) := by rw [mul_one, hε_half]
      _ ≤ θ₀ ^ (-a) := by linarith
  obtain ⟨uSeq, u, hu0_eq, huSeq_cl, hstep_sol, _, hR_decay, hu_cl, hu_cb, hu_g, hpde_u, hu_rate⟩ :=
    hsolve hε_pos hε_le1 hθ_geΘ hboot hR0_le
  have hu_ne : u ≠ witnessU06 := by
    intro hu_eq
    let x₀ : Euc 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.pi / 2)
    have ht₀ : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by norm_num
    have h0 := hpde_u x₀ (1 / 2) ht₀
    rw [hu_eq, witness_residual_eq ε x₀ (Set.Ioc_subset_Icc_self ht₀)] at h0
    have hx₀ : x₀.ofLp 0 = Real.pi / 2 := rfl
    rw [hx₀, Real.sin_pi_div_two, mul_one] at h0
    simp only [ε] at h0
    linarith
  exact ⟨witnessH6, witnessG6, witnessU06, a, χ, Θ_star, C, ε, θ₀, K, uSeq, u,
    witnessH6_smooth, witnessU06_iso, fun _ ↦ rfl, ha_gt1, ha_lt2, hχ_gt1, hχ_lt2, hΘ_ge2, hC_pos,
    hε_pos, hε_le1, hθ_geΘ, hboot, hR0_le, hu0_eq, huSeq_cl, hstep_sol, hR_decay, hu_cl, hu_cb,
    hu_g, hpde_u, hu_rate, hu_ne⟩

end

end

end Papers.arxiv_2611_15678

