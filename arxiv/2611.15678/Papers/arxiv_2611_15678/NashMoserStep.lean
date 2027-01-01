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

public import Papers.arxiv_2611_15678.NashMoserIntegrals

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Step Nash--Moser Estimate and Residual Identities (`Section 6`)

This module establishes the core Section 6 nonlinear Nash--Moser machinery
(`GGKTZ_revised.tex:1394-1540`):
- Local Hamiltonian smoothness `HamLocalSmooth`, `hamGradP`, `hamHessEntry`, and joint composition
  closure `HasContBoundedSpatialDerivs.comp_joint`;
- `viscousResidual`, `viscousQuadRem`, `smoothedIterate`, and the residual identities
  `lemma_6_7_residual_identity` and `lemma_6_7_residual_identity_Icc` (`GGKTZ_revised.tex:1400`);
- 1D Taylor integral formulas (`inner_hamGradP_sub_eq_integral`, `viscousQuadRem_eq_integral`) and
  sharp `C^m` / `C^{s, σ}` nonlinear remainder estimates (`driftDiff_spatialNorm_le`,
  `viscousQuadRem_spatialNorm_le`, `viscousQuadRem_spatialHolderNorm_le`);
- Sharp one-step Nash--Moser estimate `proposition_6_8_onestep_estimate` (`GGKTZ_revised.tex:1436`).
-/

namespace Papers.arxiv_2611_15678

open Filter Finset InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Topology

public section

noncomputable section

/-! ### Local Hamiltonian Smoothness and Joint Composition Continuity -/
/-- Local `C_b^s` smoothness of `H(x, p)` on `ℝⁿ × B(0, R)` for all `R ≥ 0`. -/
@[expose] def HamLocalSmooth (n s : ℕ) (H : Euc n → Euc n → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, HasBoundedJointDerivsOnBall n n s R M H
/-- Momentum gradient `D_p H(x, p) ∈ ℝⁿ`. -/
@[expose] def hamGradP {n : ℕ} (H : Euc n → Euc n → ℝ) (x p : Euc n) : Euc n :=
  WithLp.toLp 2 fun j : Fin n ↦ PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ H x q) p
/-- Hessian matrix entry `∂_{p_i} ∂_{p_j} H(x, p)`. -/
@[expose] def hamHessEntry {n : ℕ} (H : Euc n → Euc n → ℝ) (i j : Fin n) (x p : Euc n) : ℝ :=
  PaperLib.Analysis.PDE.partialDeriv i
    (fun q ↦ PaperLib.Analysis.PDE.partialDeriv j (fun r ↦ H x r) q) p

theorem HasBoundedJointDerivsOnBall.hamGradP {n s : ℕ} {R M : ℝ} {H : Euc n → Euc n → ℝ}
    (hH : HasBoundedJointDerivsOnBall n n (s + 1) R M H) :
    HasBoundedJointDerivsOnBall n n s R ((n : ℝ) * M) (hamGradP H) := by
  obtain ⟨hM0, hcd_H, _⟩ := (hasBoundedJointDerivsOnBall_iff n n (s + 1) R M H).mp hH
  have hpart : ∀ j : Fin n, HasBoundedJointDerivsOnBall n n s R M
      (fun x p ↦ PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ H x q) p) := fun j ↦
    hasBoundedJointDerivsOnBall_partial_p hH j
  have hcd_grad : ContDiff ℝ (s : ℕ) (Function.uncurry (arxiv_2611_15678.hamGradP H)) := by
    have hfun : Function.uncurry (arxiv_2611_15678.hamGradP H) = fun q : Euc n × Euc n ↦
        ∑ j : Fin n, PaperLib.Analysis.PDE.partialDeriv j (fun r ↦ H q.1 r) q.2 •
          (EuclideanSpace.single j (1 : ℝ) : Euc n) :=
      funext fun q ↦ (euc_eq_sum_single (arxiv_2611_15678.hamGradP H q.1 q.2)).trans
        (Finset.sum_congr rfl fun j _ ↦ rfl)
    rw [hfun]
    refine ContDiff.sum fun j _ ↦ ?_
    exact (((hasBoundedJointDerivsOnBall_iff n n s R M _).mp (hpart j)).2.1).smul contDiff_const
  refine (hasBoundedJointDerivsOnBall_iff n n s R ((n : ℝ) * M)
      (arxiv_2611_15678.hamGradP H)).mpr
    ⟨mul_nonneg (Nat.cast_nonneg n) hM0, hcd_grad, fun α β hdeg x p hp ↦ ?_⟩
  have hjp : jointPartial (arxiv_2611_15678.hamGradP H) α β x p = ∑ j : Fin n,
      jointPartial (fun y q ↦ PaperLib.Analysis.PDE.partialDeriv j (fun r ↦ H y r) q) α β x p •
        (EuclideanSpace.single j (1 : ℝ) : Euc n) := by
    ext i
    let hproj : Euc n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    have hβ_pt : ∀ y : Euc n,
        (β.partialDerivAlpha (fun q ↦ arxiv_2611_15678.hamGradP H y q) p).ofLp i =
          β.partialDerivAlpha
            (fun q ↦ PaperLib.Analysis.PDE.partialDeriv i (fun r ↦ H y r) q) p := fun y ↦ by
      have hcd_q : ContDiff ℝ (β.degree : ℕ)
          (fun q ↦ arxiv_2611_15678.hamGradP H y q) :=
        (hcd_grad.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega))).comp
          (contDiff_const.prodMk contDiff_id)
      have hproj_eq : (fun q ↦ hproj (arxiv_2611_15678.hamGradP H y q)) =
          fun q ↦ PaperLib.Analysis.PDE.partialDeriv i (fun r ↦ H y r) q :=
        funext fun q ↦ by dsimp only [hproj, arxiv_2611_15678.hamGradP]; rfl
      rw [← hproj_eq, show (β.partialDerivAlpha
          (fun q ↦ arxiv_2611_15678.hamGradP H y q) p).ofLp i =
        hproj (β.partialDerivAlpha (fun q ↦ arxiv_2611_15678.hamGradP H y q) p) from rfl]
      exact (partialDerivAlpha_clm hproj β hcd_q p).symm
    have hcd_y : ContDiff ℝ (α.degree : ℕ)
        (fun y ↦ β.partialDerivAlpha (fun q ↦ arxiv_2611_15678.hamGradP H y q) p) :=
      (contDiff_uncurry_p_beta β.degree β rfl
        (hcd_grad.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr
          (by omega : α.degree + β.degree ≤ s)))).comp
        (contDiff_id.prodMk contDiff_const)
    have hi1 : (jointPartial (arxiv_2611_15678.hamGradP H) α β x p).ofLp i =
        α.partialDerivAlpha
          (fun y ↦ (β.partialDerivAlpha
            (fun q ↦ arxiv_2611_15678.hamGradP H y q) p).ofLp i) x := by
      rw [jointPartial_def]
      exact (partialDerivAlpha_clm hproj α hcd_y x).symm
    rw [hi1, show (fun y ↦ (β.partialDerivAlpha
        (fun q ↦ arxiv_2611_15678.hamGradP H y q) p).ofLp i) =
      fun y ↦ β.partialDerivAlpha
        (fun q ↦ PaperLib.Analysis.PDE.partialDeriv i (fun r ↦ H y r) q) p from funext hβ_pt,
      ← jointPartial_def]
    simp [EuclideanSpace.single, Pi.single_apply]
  rw [hjp]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
  rw [norm_smul, Real.norm_eq_abs, norm_single_one, mul_one]
  exact ((hasBoundedJointDerivsOnBall_iff n n s R M _).mp (hpart j)).2.2 α β hdeg x p hp

theorem HasBoundedJointDerivsOnBall.hamHessEntry {n s : ℕ} {R M : ℝ} {H : Euc n → Euc n → ℝ}
    (hH : HasBoundedJointDerivsOnBall n n (s + 2) R M H) (i j : Fin n) :
    HasBoundedJointDerivsOnBall n n s R M (hamHessEntry H i j) :=
  hasBoundedJointDerivsOnBall_partial_p (hasBoundedJointDerivsOnBall_partial_p hH j) i

theorem HasContBoundedSpatialDerivs.comp_joint {n m : ℕ} {T R M : ℝ} :
    ∀ (s : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {F : Euc n → Euc m → E} {u : Euc n → ℝ → Euc m},
      HasBoundedJointDerivsOnBall n m s R M F →
      HasContBoundedSpatialDerivs n T s u →
      (∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖u x t‖ ≤ R) →
      HasContBoundedSpatialDerivs n T s (fun x t ↦ F x (u x t))
  | 0, E, _, _, F, u, hF, hu, hball => by
    obtain ⟨_, _, hF_bd⟩ := spatialNorm_comp_le n m 0
    have hbd := (hF_bd T R M F u hF hu.bounded hball).1
    have hcd := ((hasBoundedJointDerivsOnBall_iff n m 0 R M F).mp hF).2.1
    refine (hasContBoundedSpatialDerivs_iff _).mpr ⟨hbd, fun β hβ ↦ ?_⟩
    have hβ0 := multiIndex_eq_zero_of_degree_eq_zero
      (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hβ))
    subst hβ0
    have hcont : ContinuousOn (Function.uncurry (fun x t ↦ F x (u x t)))
        (Set.univ ×ˢ Set.Icc 0 T) :=
      (hcd.continuous.comp_continuousOn (continuousOn_fst.prodMk hu.cont_zero)).congr
        fun ⟨_, _⟩ _ ↦ rfl
    exact hcont.congr fun ⟨x, t⟩ _ ↦ by
      rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, spatialPartial_zero]
  | k + 1, E, _, _, F, u, hF, hu, hball => by
    obtain ⟨_, _, hF_bd⟩ := spatialNorm_comp_le n m (k + 1)
    have hbd := (hF_bd T R M F u hF hu.bounded hball).1
    have hcd_F := ((hasBoundedJointDerivsOnBall_iff n m (k + 1) R M F).mp hF).2.1
    have hF1 : ContDiff ℝ (1 : ℕ) (Function.uncurry F) :=
      hcd_F.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega))
    have hpart_cb : ∀ i : Fin n, HasContBoundedSpatialDerivs n T k
        (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ F z (u z t)) x) := fun i ↦ by
      have hFx_cb := HasContBoundedSpatialDerivs.comp_joint k
        (hasBoundedJointDerivsOnBall_partial_x hF i) (hu.mono (Nat.le_succ k)) hball
      have hsum_cb : HasContBoundedSpatialDerivs n T k
          (fun x t ↦ ∑ j : Fin m,
            PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y t).ofLp j) x •
              PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ F x q) (u x t)) := by
        refine HasContBoundedSpatialDerivs.finset_sum Finset.univ _ fun j _ ↦ ?_
        have hdu_cb : HasContBoundedSpatialDerivs n T k
            (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y t).ofLp j) x) := by
          have hu_j :=
            (hu.of_clm (EuclideanSpace.proj (𝕜 := ℝ) j : Euc m →L[ℝ] ℝ)).partial_single i
          exact hu_j.congr fun x t _ ↦ by rw [spatialPartial_single_one]; rfl
        have hFp_cb := HasContBoundedSpatialDerivs.comp_joint k
          (hasBoundedJointDerivsOnBall_partial_p hF j) (hu.mono (Nat.le_succ k)) hball
        exact hdu_cb.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hFp_cb
      refine (hFx_cb.add hsum_cb).congr fun x t ht ↦ ?_
      have hu1 := (bd_contDiff_ns hu.bounded ht).of_le
        ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega : 1 ≤ k + 1))
      simpa only [jointPartial_def, MultiIndex.partialDerivAlpha_zero,
        MultiIndex.partialDerivAlpha_single_one] using (partialDeriv_comp hF1 hu1 i x).symm
    refine (hasContBoundedSpatialDerivs_iff _).mpr ⟨hbd, fun β hβ ↦ ?_⟩
    have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
    by_cases h0 : β.degree = 0
    · have hβ0 := multiIndex_eq_zero_of_degree_eq_zero h0
      subst hβ0
      have hcont : ContinuousOn (Function.uncurry (fun x t ↦ F x (u x t)))
          (Set.univ ×ˢ Set.Icc 0 T) :=
        (hF1.continuous.comp_continuousOn (continuousOn_fst.prodMk hu.cont_zero)).congr
          fun ⟨_, _⟩ _ ↦ rfl
      exact hcont.congr fun ⟨x, t⟩ _ ↦ by
        rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, spatialPartial_zero]
    · obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ β.degree)
      let β' : MultiIndex n := β - Pi.single i 1
      have hβ_eq : β' + Pi.single i 1 = β := sub_single_add_single hi
      have hβ'_deg : β'.degree ≤ k := by
        have hs := congrArg MultiIndex.degree hβ_eq
        rw [degree_add_eq, degree_single_one (d := n) i] at hs; omega
      have hcont := (hpart_cb i).cont_partial (MultiIndex.mem_degreeLeFinset_iff.mpr hβ'_deg)
      refine hcont.congr ?_
      rintro ⟨x, t⟩ ⟨_, ht⟩
      have ht' : t ∈ Set.Icc 0 T := ht
      rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
        spatialPartial_def, spatialPartial_def, ← hβ_eq]
      have hcd_comp : ContDiff ℝ ((β'.degree + 1 : ℕ) : WithTop ℕ∞) (fun z ↦ F z (u z t)) :=
        (bd_contDiff_ns hbd ht').of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega))
      exact MultiIndex.partialDerivAlpha_add_single_inner β' i hcd_comp.contDiffAt

theorem HasContBoundedSpatialDerivs.of_time_indep {n k : ℕ} {T : ℝ} (hT : 0 < T) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Euc n → F}
    (hg : HasBoundedSpatialDerivs n T k (fun x _ ↦ g x)) :
    HasContBoundedSpatialDerivs n T k (fun x _ ↦ g x) := by
  refine (hasContBoundedSpatialDerivs_iff _).mpr ⟨hg, fun β hβ ↦ ?_⟩
  have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
  have hcd := (bd_contDiff_ns hg ⟨le_rfl, hT.le⟩).of_le
    ((Nat.cast_le (α := WithTop ℕ∞)).mpr hβ_deg)
  have hcont_g : Continuous (β.partialDerivAlpha g) :=
    contDiff_zero.mp (MultiIndex.ContDiff.partialDerivAlpha (m := (0 : WithTop ℕ∞)) hcd β
      (by rw [zero_add]))
  refine (hcont_g.comp continuous_fst).continuousOn.congr fun ⟨_, _⟩ _ ↦ ?_
  rw [Function.uncurry_apply_pair, Function.comp_apply, spatialPartial_def]

/-! ### Viscous Residual, Quadratic Remainder, and `Lemma 6.7` -/
/-- Nonlinear viscous Hamilton--Jacobi residual `u_t + H(x, Du) - ε Δu`. -/
@[expose] def viscousResidual {n : ℕ} (T ε : ℝ) (H : Euc n → Euc n → ℝ)
    (u : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : ℝ :=
  timeDeriv T u x t + H x (spatialGradVec u x t) - ε * Laplacian.laplacian (fun y ↦ u y t) x
/-- Second-order Taylor remainder of `H(x, ·)` from `Du` to `Du + Dh`. -/
@[expose] def viscousQuadRem {n : ℕ} (H : Euc n → Euc n → ℝ)
    (u h : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : ℝ :=
  H x (spatialGradVec u x t + spatialGradVec h x t) - H x (spatialGradVec u x t) -
    inner ℝ (hamGradP H x (spatialGradVec u x t)) (spatialGradVec h x t)
/-- Smoothed iterate `ũ = g + S_θ (u - g)` fixing the initial condition `g`. -/
@[expose] def smoothedIterate {n Nstar : ℕ} (K : SmoothingKernel n Nstar) (θ : ℝ)
    (g : Euc n → ℝ) (u : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : ℝ :=
  g x + smoothOp K θ (fun y s ↦ u y s - g y) x t
private lemma laplacian_add_pt {n : ℕ} {u v : Euc n → ℝ} {x : Euc n}
    (hu : ContDiff ℝ (2 : ℕ) u) (hv : ContDiff ℝ (2 : ℕ) v) :
    Laplacian.laplacian (fun y ↦ u y + v y) x =
      Laplacian.laplacian u x + Laplacian.laplacian v x := by
  rw [laplacian_eq_sum_partialDeriv (w := fun y _ ↦ u y + v y) (t := 0) (hu.add hv) x,
    laplacian_eq_sum_partialDeriv (w := fun y _ ↦ u y) (t := 0) hu x,
    laplacian_eq_sum_partialDeriv (w := fun y _ ↦ v y) (t := 0) hv x, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spatialPartial_def, spatialPartial_def, spatialPartial_def]
  have hdeg : (MultiIndex.degree (Pi.single i 2 : MultiIndex n) : ℕ) = 2 := by
    rw [MultiIndex.degree_def, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      fun j _ hj ↦ Pi.single_eq_of_ne hj 2, Pi.single_eq_same]
  exact MultiIndex.partialDerivAlpha_add (Pi.single i 2)
    (by rw [hdeg]; exact hu.contDiffAt) (by rw [hdeg]; exact hv.contDiffAt)

theorem lemma_6_7_residual_identity {n Nstar : ℕ} {T ε θ : ℝ} (hT : 0 < T)
    (K : SmoothingKernel n Nstar) (H : Euc n → Euc n → ℝ) (g : Euc n → ℝ)
    {u h : Euc n → ℝ → ℝ} (hu : IsClassicalParabolicSol n T u)
    (hh : SolvesViscousLin n T ε
      (fun x t ↦ hamGradP H x (spatialGradVec (smoothedIterate K θ g u) x t))
      (fun x t ↦ -smoothOp K θ (viscousResidual T ε H u) x t) h)
    {x : Euc n} {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    viscousResidual T ε H (fun y s ↦ u y s + h y s) x t =
      (viscousResidual T ε H u x t - smoothOp K θ (viscousResidual T ε H u) x t) +
        inner ℝ (hamGradP H x (spatialGradVec u x t) -
          hamGradP H x (spatialGradVec (smoothedIterate K θ g u) x t)) (spatialGradVec h x t) +
        viscousQuadRem H u h x t := by
  have ht_cc := Set.Ioc_subset_Icc_self ht
  have hcdu := bd_contDiff_ns hu.spatial_bd ht_cc
  have hcdh := bd_contDiff_ns hh.classical.spatial_bd ht_cc
  have hpde := hh.eq_pde x t ht
  dsimp only [viscousResidual, viscousQuadRem]
  rw [timeDeriv_add hT hu hh.classical x ht,
    spatialGradVec_add_pt ((hcdu.differentiable (by norm_num)) x)
      ((hcdh.differentiable (by norm_num)) x),
    laplacian_add_pt hcdu hcdh, inner_sub_left]
  linarith

theorem lemma_6_7_residual_identity_Icc {n Nstar : ℕ} {T ε θ : ℝ} (hT : 0 < T)
    (K : SmoothingKernel n Nstar) (H : Euc n → Euc n → ℝ) (g : Euc n → ℝ)
    {u h : Euc n → ℝ → ℝ} (hu : IsClassicalParabolicSol n T u)
    (hu_td0 : ∀ y : Euc n, HasDerivWithinAt (u y) (timeDeriv T u y 0) (Set.Icc 0 T) 0)
    (hb_cont : ContinuousOn (Function.uncurry
      (fun x t ↦ hamGradP H x (spatialGradVec (smoothedIterate K θ g u) x t)))
      (Set.univ ×ˢ Set.Icc 0 T))
    (hf_cont : ContinuousOn (Function.uncurry
      (fun x t ↦ -smoothOp K θ (viscousResidual T ε H u) x t))
      (Set.univ ×ˢ Set.Icc 0 T))
    (hh_cb : HasContBoundedSpatialDerivs n T 2 h)
    (hh : SolvesViscousLin n T ε
      (fun x t ↦ hamGradP H x (spatialGradVec (smoothedIterate K θ g u) x t))
      (fun x t ↦ -smoothOp K θ (viscousResidual T ε H u) x t) h)
    {x : Euc n} {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    viscousResidual T ε H (fun y s ↦ u y s + h y s) x t =
      (viscousResidual T ε H u x t - smoothOp K θ (viscousResidual T ε H u) x t) +
        inner ℝ (hamGradP H x (spatialGradVec u x t) -
          hamGradP H x (spatialGradVec (smoothedIterate K θ g u) x t)) (spatialGradVec h x t) +
        viscousQuadRem H u h x t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · obtain ⟨hderiv0, _, hpde0⟩ :=
      solvesViscousLin_hasDerivWithinAt_zero hT hb_cont hf_cont hh_cb hh x
    have hsum_d : HasDerivWithinAt ((fun y s ↦ u y s + h y s) x)
        (timeDeriv T u x 0 + (-smoothOp K θ (viscousResidual T ε H u) x 0)) (Set.Icc 0 T) 0 :=
      (hu_td0 x).add hderiv0
    have htd_sum : timeDeriv T (fun y s ↦ u y s + h y s) x 0 =
        timeDeriv T u x 0 + (-smoothOp K θ (viscousResidual T ε H u) x 0) :=
      timeDeriv_eq_of_hasDerivWithinAt hT ⟨le_rfl, hT.le⟩ hsum_d
    have hcd0u := bd_contDiff_ns hu.spatial_bd ⟨le_rfl, hT.le⟩
    have hcd0h := bd_contDiff_ns hh.classical.spatial_bd ⟨le_rfl, hT.le⟩
    dsimp only [viscousResidual, viscousQuadRem]
    rw [htd_sum,
      spatialGradVec_add_pt ((hcd0u.differentiable (by norm_num)) x)
        ((hcd0h.differentiable (by norm_num)) x),
      laplacian_add_pt hcd0u hcd0h, inner_sub_left]
    linarith [hpde0]
  · exact lemma_6_7_residual_identity hT K H g hu hh ⟨ht0, ht.2⟩

theorem inner_hamGradP_sub_eq_integral {n : ℕ} {H : Euc n → Euc n → ℝ} {x p₀ p₁ w : Euc n}
    (hH : ContDiff ℝ (2 : ℕ) (fun q ↦ H x q)) :
    inner ℝ (hamGradP H x p₁ - hamGradP H x p₀) w =
      ∑ i : Fin n, ∑ j : Fin n,
        (∫ r in (0 : ℝ)..1, hamHessEntry H i j x (p₀ + r • (p₁ - p₀))) *
          (p₁ - p₀).ofLp i * w.ofLp j := by
  have hinner : inner ℝ (hamGradP H x p₁ - hamGradP H x p₀) w =
      ∑ j : Fin n, ((PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ H x q) p₁ -
        PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ H x q) p₀) * w.ofLp j) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hamGradP, mul_comm]
  rw [hinner]
  have hterm : ∀ j : Fin n,
      (PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ H x q) p₁ -
        PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ H x q) p₀) * w.ofLp j =
      ∑ i : Fin n, (∫ r in (0 : ℝ)..1, hamHessEntry H i j x (p₀ + r • (p₁ - p₀))) *
        (p₁ - p₀).ofLp i * w.ofLp j := fun j ↦ by
    let φ : Euc n → ℝ := fun q ↦ PaperLib.Analysis.PDE.partialDeriv j (fun q' ↦ H x q') q
    have hφ_cd : ContDiff ℝ (1 : ℕ) φ := by
      have hfun : φ = MultiIndex.partialDerivAlpha (Pi.single j 1) (fun q' ↦ H x q') :=
        funext fun q ↦ (MultiIndex.partialDerivAlpha_single_one j (fun q' ↦ H x q') q).symm
      rw [hfun]
      exact MultiIndex.ContDiff.partialDerivAlpha (m := (1 : WithTop ℕ∞)) hH (Pi.single j 1) (by
        rw [degree_single_one (d := n) j]; exact (Nat.cast_le (α := WithTop ℕ∞)).mpr le_rfl)
    have hcont_i : ∀ i : Fin n, Continuous fun r : ℝ ↦
        hamHessEntry H i j x (p₀ + r • (p₁ - p₀)) * (p₁ - p₀).ofLp i := fun i ↦ by
      have hcd_i : ContDiff ℝ (0 : ℕ) (fun q ↦ hamHessEntry H i j x q) := by
        have hfun : (fun q ↦ hamHessEntry H i j x q) =
            MultiIndex.partialDerivAlpha (Pi.single i 1) φ :=
          funext fun q ↦ (MultiIndex.partialDerivAlpha_single_one i φ q).symm
        rw [hfun]
        exact MultiIndex.ContDiff.partialDerivAlpha (m := (0 : WithTop ℕ∞)) hφ_cd (Pi.single i 1)
          (by rw [degree_single_one (d := n) i]; exact (Nat.cast_le (α := WithTop ℕ∞)).mpr le_rfl)
      exact ((contDiff_zero.mp hcd_i).comp
        (continuous_const.add (continuous_id.smul continuous_const))).mul continuous_const
    let g : ℝ → ℝ := fun r ↦ φ (p₀ + r • (p₁ - p₀))
    let g' : ℝ → ℝ := fun r ↦ ∑ i : Fin n,
      hamHessEntry H i j x (p₀ + r • (p₁ - p₀)) * (p₁ - p₀).ofLp i
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (f := g)
      (f' := g') (fun r _ ↦ by
        have hl : HasDerivAt (fun s : ℝ ↦ p₀ + s • (p₁ - p₀)) (p₁ - p₀) r := by
          simpa using ((hasDerivAt_id r).smul_const (p₁ - p₀)).const_add p₀
        have hd := ((hφ_cd.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt r hl
        have heq_s : fderiv ℝ φ (p₀ + r • (p₁ - p₀)) (p₁ - p₀) = g' r := by
          rw [fderiv_apply_eq_sum_partialDeriv]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [hamHessEntry, φ]; ring
        simpa only [g, Function.comp_def, heq_s] using hd)
      ((continuous_sum_finset Finset.univ _ fun i _ ↦ hcont_i i).intervalIntegrable 0 1)
    have hsub : φ p₁ - φ p₀ = ∑ i : Fin n,
        (∫ r in (0 : ℝ)..1, hamHessEntry H i j x (p₀ + r • (p₁ - p₀))) * (p₁ - p₀).ofLp i := by
      have hg1 : g 1 = φ p₁ := by dsimp only [g]; rw [one_smul, add_sub_cancel]
      have hg0 : g 0 = φ p₀ := by dsimp only [g]; rw [zero_smul, add_zero]
      rw [← hg1, ← hg0, ← hftc, intervalIntegral_sum' Finset.univ _
        fun i _ ↦ (hcont_i i).intervalIntegrable 0 1]
      exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_mul_const _ _
    rw [hsub, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ hterm j

theorem viscousQuadRem_eq_integral {n : ℕ} {H : Euc n → Euc n → ℝ} {x p q : Euc n}
    (hH : ContDiff ℝ (2 : ℕ) (fun r ↦ H x r)) :
    H x (p + q) - H x p - inner ℝ (hamGradP H x p) q =
      ∑ i : Fin n, ∑ j : Fin n,
        (∫ r in (0 : ℝ)..1, (1 - r) * hamHessEntry H i j x (p + r • q)) *
          q.ofLp i * q.ofLp j := by
  let Φ : ℝ → ℝ := fun r ↦ H x (p + r • q) + (1 - r) * inner ℝ (hamGradP H x (p + r • q)) q
  let Φ' : ℝ → ℝ := fun r ↦ ∑ i : Fin n, ∑ j : Fin n,
    (1 - r) * hamHessEntry H i j x (p + r • q) * q.ofLp i * q.ofLp j
  have hcont_hess : ∀ i j : Fin n, Continuous fun r : ℝ ↦ hamHessEntry H i j x (p + r • q) := by
    intro i j
    let ψ : Euc n → ℝ := fun z ↦ PaperLib.Analysis.PDE.partialDeriv j (fun r ↦ H x r) z
    have hψ_cd : ContDiff ℝ (1 : ℕ) ψ := by
      have hfun : ψ = MultiIndex.partialDerivAlpha (Pi.single j 1) (fun r ↦ H x r) :=
        funext fun z ↦ (MultiIndex.partialDerivAlpha_single_one j _ z).symm
      rw [hfun]
      exact MultiIndex.ContDiff.partialDerivAlpha (m := (1 : WithTop ℕ∞)) hH (Pi.single j 1) (by
        rw [degree_single_one (d := n) j]; exact (Nat.cast_le (α := WithTop ℕ∞)).mpr le_rfl)
    have hcd0 : ContDiff ℝ (0 : ℕ) (fun z ↦ hamHessEntry H i j x z) := by
      have hfun : (fun z ↦ hamHessEntry H i j x z) =
          MultiIndex.partialDerivAlpha (Pi.single i 1) ψ :=
        funext fun z ↦ (MultiIndex.partialDerivAlpha_single_one i ψ z).symm
      rw [hfun]
      exact MultiIndex.ContDiff.partialDerivAlpha (m := (0 : WithTop ℕ∞)) hψ_cd (Pi.single i 1) (by
        rw [degree_single_one (d := n) i]; exact (Nat.cast_le (α := WithTop ℕ∞)).mpr le_rfl)
    exact (contDiff_zero.mp hcd0).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hcont_Φ' : Continuous Φ' :=
    continuous_sum_finset Finset.univ _ fun i _ ↦
      continuous_sum_finset Finset.univ _ fun j _ ↦
        ((((continuous_const.sub continuous_id).mul (hcont_hess i j)).mul continuous_const).mul
          continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (f := Φ) (f' := Φ')
    (fun r _ ↦ by
      have hl : HasDerivAt (fun s : ℝ ↦ p + s • q) q r := by
        simpa using ((hasDerivAt_id r).smul_const q).const_add p
      have h1 : HasDerivAt (fun s : ℝ ↦ H x (p + s • q))
          (inner ℝ (hamGradP H x (p + r • q)) q) r := by
        have hd := ((hH.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt r hl
        have hin : fderiv ℝ (fun z ↦ H x z) (p + r • q) q =
            inner ℝ (hamGradP H x (p + r • q)) q := by
          rw [fderiv_apply_eq_sum_partialDeriv, PiLp.inner_apply]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [hamGradP]
        simpa only [Function.comp_def, hin] using hd
      have h2_lin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) r := by
        convert (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r) using 1 <;>
          first | (ext; rfl) | norm_num
      have h2_grad : HasDerivAt (fun s : ℝ ↦ inner ℝ (hamGradP H x (p + s • q)) q)
          (∑ i : Fin n, ∑ j : Fin n,
            hamHessEntry H i j x (p + r • q) * q.ofLp i * q.ofLp j) r := by
        have hsum_eq : (fun s : ℝ ↦ inner ℝ (hamGradP H x (p + s • q)) q) =
            fun s : ℝ ↦ ∑ j : Fin n,
              PaperLib.Analysis.PDE.partialDeriv j (fun r' ↦ H x r') (p + s • q) * q.ofLp j :=
          funext fun s ↦ by
            rw [PiLp.inner_apply]
            exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [hamGradP]; simp [mul_comm]
        have hterm_d : ∀ j : Fin n, HasDerivAt
            (fun s : ℝ ↦ PaperLib.Analysis.PDE.partialDeriv j (fun r' ↦ H x r') (p + s • q) *
              q.ofLp j)
            (∑ i : Fin n, hamHessEntry H i j x (p + r • q) * q.ofLp i * q.ofLp j) r := fun j ↦ by
          let ψ : Euc n → ℝ := fun z ↦ PaperLib.Analysis.PDE.partialDeriv j (fun r' ↦ H x r') z
          have hψ_cd : ContDiff ℝ (1 : ℕ) ψ := by
            have hfun : ψ = MultiIndex.partialDerivAlpha (Pi.single j 1) (fun r' ↦ H x r') :=
              funext fun z ↦ (MultiIndex.partialDerivAlpha_single_one j _ z).symm
            rw [hfun]
            exact MultiIndex.ContDiff.partialDerivAlpha (m := (1 : WithTop ℕ∞)) hH (Pi.single j 1)
              (by rw [degree_single_one (d := n) j]
                  exact (Nat.cast_le (α := WithTop ℕ∞)).mpr le_rfl)
          have hd := ((hψ_cd.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt r hl
          have hdm := hd.mul_const (q.ofLp j)
          have heq_d : fderiv ℝ ψ (p + r • q) q * q.ofLp j =
              ∑ i : Fin n, hamHessEntry H i j x (p + r • q) * q.ofLp i * q.ofLp j := by
            rw [fderiv_apply_eq_sum_partialDeriv, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [ψ, hamHessEntry]; ring
          simpa only [Function.comp_def, heq_d] using hdm
        rw [Finset.sum_comm]
        have hsum_d := HasDerivAt.fun_sum (u := Finset.univ)
          (A := fun j s ↦ PaperLib.Analysis.PDE.partialDeriv j (fun r' ↦ H x r') (p + s • q) *
            q.ofLp j)
          (fun j _ ↦ hterm_d j)
        exact hsum_d.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ congrFun hsum_eq s)
      have heq_deriv : inner ℝ (hamGradP H x (p + r • q)) q +
          ((-1) * inner ℝ (hamGradP H x (p + r • q)) q +
            (1 - r) * ∑ i : Fin n, ∑ j : Fin n,
              hamHessEntry H i j x (p + r • q) * q.ofLp i * q.ofLp j) = Φ' r := by
        dsimp only [Φ']
        rw [Finset.mul_sum]
        have : ∑ i : Fin n, (1 - r) * ∑ j : Fin n, hamHessEntry H i j x (p + r • q) *
            q.ofLp i * q.ofLp j = Φ' r := by
          dsimp only [Φ']
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
      convert (h1.add (h2_lin.mul h2_grad)).congr_deriv heq_deriv using 1)
    (hcont_Φ'.intervalIntegrable 0 1)
  have hΦ_1 : Φ 1 = H x (p + q) := by dsimp only [Φ]; simp
  have hΦ_0 : Φ 0 = H x p + inner ℝ (hamGradP H x p) q := by dsimp only [Φ]; simp
  have hsub : H x (p + q) - H x p - inner ℝ (hamGradP H x p) q = Φ 1 - Φ 0 := by
    rw [hΦ_1, hΦ_0]; ring
  rw [hsub, ← hftc]
  dsimp only [Φ']
  rw [intervalIntegral_sum' Finset.univ
    (fun i r ↦ ∑ j : Fin n, (1 - r) * hamHessEntry H i j x (p + r • q) * q.ofLp i * q.ofLp j)
    fun i _ ↦ (continuous_sum_finset Finset.univ _ fun j _ ↦
      (((continuous_const.sub continuous_id).mul (hcont_hess i j)).mul continuous_const).mul
        continuous_const).intervalIntegrable 0 1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral_sum' Finset.univ
    (fun j r ↦ (1 - r) * hamHessEntry H i j x (p + r • q) * q.ofLp i * q.ofLp j) fun j _ ↦
      ((((continuous_const.sub continuous_id).mul (hcont_hess i j)).mul continuous_const).mul
        continuous_const).intervalIntegrable 0 1]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]

/-! ### Nonlinear Drift-Difference and Quadratic Remainder Estimates -/
private lemma spatialNorm_mul_le (n s : ℕ) :
    ∃ C > 0, ∀ (T : ℝ) {u₁ u₂ : Euc n → ℝ → ℝ},
      HasBoundedSpatialDerivs n T s u₁ →
      HasBoundedSpatialDerivs n T s u₂ →
      HasBoundedSpatialDerivs n T s (fun x t ↦ u₁ x t * u₂ x t) ∧
        spatialNorm n T s (fun x t ↦ u₁ x t * u₂ x t) ≤
          C * (spatialNorm n T 0 u₁ * spatialNorm n T s u₂ +
            spatialNorm n T s u₁ * spatialNorm n T 0 u₂) := by
  obtain ⟨C, hC, hmul⟩ := spatialHolderNorm_mul_zero_le n s le_rfl zero_lt_one
  refine ⟨C, hC, fun T {u₁ u₂} hu₁ hu₂ ↦ ?_⟩
  have h1 : HasFiniteSpatialHolder n T s 0 u₁ :=
    (hasFiniteSpatialHolder_iff _).mpr ⟨hu₁, fun h0 ↦ absurd rfl h0⟩
  have h2 : HasFiniteSpatialHolder n T s 0 u₂ :=
    (hasFiniteSpatialHolder_iff _).mpr ⟨hu₂, fun h0 ↦ absurd rfl h0⟩
  obtain ⟨hprod, hbd⟩ := hmul T h1 h2
  simp only [spatialHolderNorm_zero_exp] at hbd
  exact ⟨hprod.bounded, hbd⟩
private lemma spatialNorm_gradCoord_le {n k : ℕ} {T : ℝ} {w : Euc n → ℝ → ℝ}
    (hw : HasBoundedSpatialDerivs n T (k + 1) w) (i : Fin n) :
    HasBoundedSpatialDerivs n T k (fun x t ↦ (spatialGradVec w x t).ofLp i) ∧
      spatialNorm n T k (fun x t ↦ (spatialGradVec w x t).ofLp i) ≤
        (n : ℝ) * spatialNorm n T (k + 1) w := by
  have hproj_eq : (fun x t ↦ (spatialGradVec w x t).ofLp i) =
      fun x t ↦ (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ) (spatialGradVec w x t) :=
    funext fun _ ↦ funext fun _ ↦ rfl
  rw [hproj_eq]
  refine ⟨hw.spatialGradVec.of_clm _, ?_⟩
  have h1 := spatialNorm_clm_le (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ) hw.spatialGradVec
  have h2 := (mul_le_mul_of_nonneg_right (norm_proj_le_one' n i)
    (spatialNorm_nonneg n T k (spatialGradVec w))).trans_eq (one_mul _)
  exact (h1.trans h2).trans (spatialNorm_spatialGradVec_le hw)
private lemma spatialHolderNorm_gradCoord_le {n k : ℕ} {T σ : ℝ} {w : Euc n → ℝ → ℝ}
    (hw : HasFiniteSpatialHolder n T (k + 1) σ w) (i : Fin n) :
    HasFiniteSpatialHolder n T k σ (fun x t ↦ (spatialGradVec w x t).ofLp i) ∧
      spatialHolderNorm n T k σ (fun x t ↦ (spatialGradVec w x t).ofLp i) ≤
        (n : ℝ) * spatialHolderNorm n T (k + 1) σ w := by
  have hproj_eq : (fun x t ↦ (spatialGradVec w x t).ofLp i) =
      fun x t ↦ (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ) (spatialGradVec w x t) :=
    funext fun _ ↦ funext fun _ ↦ rfl
  rw [hproj_eq]
  obtain ⟨hgv, hgv_le⟩ := spatialHolderNorm_spatialGradVec_le hw
  refine ⟨hgv.of_clm _, ?_⟩
  have h1 := spatialHolderNorm_clm_le (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ) hgv
  have h2 := (mul_le_mul_of_nonneg_right (norm_proj_le_one' n i)
    (spatialHolderNorm_nonneg n T k σ (spatialGradVec w))).trans_eq (one_mul _)
  exact (h1.trans h2).trans hgv_le
private lemma scale_one_add_pow {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    (1 + a * x + a * y) ^ k ≤ (max a 1) ^ k * (1 + x + y) ^ k := by
  rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ k
  have hm1 : 1 ≤ max a 1 := le_max_right a 1
  have hma : a ≤ max a 1 := le_max_left a 1
  nlinarith
private lemma hamHessEntry_param_zero_le {n : ℕ} {T R M_H : ℝ} {H : Euc n → Euc n → ℝ}
    (hH : HasBoundedJointDerivsOnBall n n 2 R M_H H) {w_r : ℝ → ℝ}
    (hw_bd : ∀ r ∈ Set.Icc (0 : ℝ) 1, |w_r r| ≤ 1) {v₀ v₁ : Euc n → ℝ → Euc n}
    (hball : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖v₀ x t + r • v₁ x t‖ ≤ R)
    (i j : Fin n) (x : Euc n) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖∫ r in (0 : ℝ)..1, w_r r * hamHessEntry H i j x (v₀ x t + r • v₁ x t)‖ ≤ M_H := by
  have hhess_bd := ((hasBoundedJointDerivsOnBall_iff n n 0 R M_H _).mp
    (hH.hamHessEntry i j)).2.2
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_H) (a := 0) (b := 1)
    fun r hr ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hr; have hr_cc := Set.Ioc_subset_Icc_self hr
      have h0 : ‖hamHessEntry H i j x (v₀ x t + r • v₁ x t)‖ ≤ M_H := by
        have hjp := hhess_bd 0 0 (by simp) x _ (hball r hr_cc x t ht)
        rwa [jointPartial_def, MultiIndex.partialDerivAlpha_zero,
          MultiIndex.partialDerivAlpha_zero] at hjp
      rw [Real.norm_eq_abs, abs_mul]; rw [Real.norm_eq_abs] at h0
      exact (mul_le_mul (hw_bd r hr_cc) h0 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa only [sub_zero, abs_one, mul_one] using hnorm
private lemma gradCoord_mul_zero_le {n : ℕ} {T : ℝ} {u₁ u₂ : Euc n → ℝ → ℝ}
    (hu₁ : HasBoundedSpatialDerivs n T 1 u₁) (hu₂ : HasBoundedSpatialDerivs n T 1 u₂)
    (i j : Fin n) :
    spatialNorm n T 0 (fun x t ↦ (spatialGradVec u₁ x t).ofLp i * (spatialGradVec u₂ x t).ofLp j) ≤
      (n : ℝ) ^ 2 * (spatialNorm n T 1 u₁ * spatialNorm n T 1 u₂) :=
  spatialNorm_le (mul_nonneg (sq_nonneg _)
      (mul_nonneg (spatialNorm_nonneg n T 1 u₁) (spatialNorm_nonneg n T 1 u₂)))
    fun α hα x t ht ↦ by
      have hα0 := multiIndex_eq_zero_of_degree_eq_zero
        (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hα))
      subst hα0; rw [spatialPartial_zero, Real.norm_eq_abs, abs_mul]
      have hi_le := ((PiLp.norm_apply_le (spatialGradVec u₁ x t) i).trans
        (norm_le_spatialNorm hu₁.spatialGradVec x ht)).trans (spatialNorm_spatialGradVec_le hu₁)
      have hj_le := ((PiLp.norm_apply_le (spatialGradVec u₂ x t) j).trans
        (norm_le_spatialNorm hu₂.spatialGradVec x ht)).trans (spatialNorm_spatialGradVec_le hu₂)
      rw [Real.norm_eq_abs] at hi_le hj_le
      calc |(spatialGradVec u₁ x t).ofLp i| * |(spatialGradVec u₂ x t).ofLp j|
          ≤ ((n : ℝ) * spatialNorm n T 1 u₁) * ((n : ℝ) * spatialNorm n T 1 u₂) :=
            mul_le_mul hi_le hj_le (abs_nonneg _)
              (mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg n T 1 u₁))
        _ = (n : ℝ) ^ 2 * (spatialNorm n T 1 u₁ * spatialNorm n T 1 u₂) := by ring
private lemma hessParam_spatialNorm_le {n m : ℕ} {T R M_H : ℝ} {H : Euc n → Euc n → ℝ}
    (hH : HasBoundedJointDerivsOnBall n n (m + 2) R M_H H) {w_r : ℝ → ℝ}
    (hw_cont : ContinuousOn w_r (Set.Icc 0 1)) (hw_bd : ∀ r ∈ Set.Icc (0 : ℝ) 1, |w_r r| ≤ 1)
    {v₀ v₁ : Euc n → ℝ → ℝ}
    (hv₀ : HasBoundedSpatialDerivs n T (m + 1) v₀) (hv₁ : HasBoundedSpatialDerivs n T (m + 1) v₁)
    (hball : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialGradVec v₀ x t + r • spatialGradVec v₁ x t‖ ≤ R)
    (i j : Fin n) :
    HasBoundedSpatialDerivs n T m (fun x t ↦ ∫ r in (0 : ℝ)..1,
        w_r r * hamHessEntry H i j x (spatialGradVec v₀ x t + r • spatialGradVec v₁ x t)) ∧
      spatialNorm n T 0 (fun x t ↦ ∫ r in (0 : ℝ)..1,
          w_r r * hamHessEntry H i j x (spatialGradVec v₀ x t + r • spatialGradVec v₁ x t)) ≤
        M_H ∧
      spatialNorm n T m (fun x t ↦ ∫ r in (0 : ℝ)..1,
          w_r r * hamHessEntry H i j x (spatialGradVec v₀ x t + r • spatialGradVec v₁ x t)) ≤
        (spatialNorm_param_integral_le n n m).choose * (max (n : ℝ) 1) ^ (m + 1) * M_H *
          (1 + spatialNorm n T 1 v₀ + spatialNorm n T 1 v₁) ^ m *
          (1 + spatialNorm n T (m + 1) v₀ + spatialNorm n T (m + 1) v₁) := by
  have hspec := (spatialNorm_param_integral_le n n m).choose_spec
  set C_p := (spatialNorm_param_integral_le n n m).choose
  set A_n : ℝ := max (n : ℝ) 1
  have hM0 := ((hasBoundedJointDerivsOnBall_iff n n (m + 2) R M_H H).mp hH).1
  have hpi := hspec.2 T R M_H hw_cont hw_bd ((hH.hamHessEntry i j).mono le_rfl)
    hv₀.spatialGradVec hv₁.spatialGradVec hball
  let G : Euc n → ℝ → ℝ := fun x t ↦ ∫ r in (0 : ℝ)..1,
    w_r r * hamHessEntry H i j x (spatialGradVec v₀ x t + r • spatialGradVec v₁ x t)
  have h0_le : spatialNorm n T 0 G ≤ M_H := spatialNorm_le hM0 fun α hα x t ht ↦ by
    have hα0 := multiIndex_eq_zero_of_degree_eq_zero
      (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hα))
    subst hα0; rw [spatialPartial_zero, Real.norm_eq_abs]
    exact hamHessEntry_param_zero_le (hH.mono (by omega)) hw_bd hball i j x ht
  have hm_le : spatialNorm n T m G ≤ C_p * A_n ^ (m + 1) * M_H *
      (1 + spatialNorm n T 1 v₀ + spatialNorm n T 1 v₁) ^ m *
      (1 + spatialNorm n T (m + 1) v₀ + spatialNorm n T (m + 1) v₁) := by
    refine hpi.2.trans ?_
    have h0₀ := spatialNorm_spatialGradVec_le (hv₀.mono (by omega : 1 ≤ m + 1))
    have h0₁ := spatialNorm_spatialGradVec_le (hv₁.mono (by omega : 1 ≤ m + 1))
    have hm₀ := spatialNorm_spatialGradVec_le hv₀; have hm₁ := spatialNorm_spatialGradVec_le hv₁
    have hpow0 : (1 + spatialNorm n T 0 (spatialGradVec v₀) +
        spatialNorm n T 0 (spatialGradVec v₁)) ^ m ≤
        A_n ^ m * (1 + spatialNorm n T 1 v₀ + spatialNorm n T 1 v₁) ^ m :=
      (pow_le_pow_left₀ (one_add_two_nn (spatialNorm_nonneg n T 0 (spatialGradVec v₀))
          (spatialNorm_nonneg n T 0 (spatialGradVec v₁))) (by linarith) m).trans
        (scale_one_add_pow (Nat.cast_nonneg n) (spatialNorm_nonneg n T 1 v₀)
          (spatialNorm_nonneg n T 1 v₁) m)
    have h1m : 1 + spatialNorm n T m (spatialGradVec v₀) +
        spatialNorm n T m (spatialGradVec v₁) ≤
        A_n * (1 + spatialNorm n T (m + 1) v₀ + spatialNorm n T (m + 1) v₁) := by
      have hsc := scale_one_add_pow (Nat.cast_nonneg n)
        (spatialNorm_nonneg n T (m + 1) v₀) (spatialNorm_nonneg n T (m + 1) v₁) 1
      simp only [pow_one] at hsc
      exact (by linarith :
        1 + spatialNorm n T m (spatialGradVec v₀) + spatialNorm n T m (spatialGradVec v₁) ≤
        1 + (n : ℝ) * spatialNorm n T (m + 1) v₀ + (n : ℝ) * spatialNorm n T (m + 1) v₁).trans hsc
    have hmb := mul_le_mul hpow0 h1m
      (one_add_two_nn (spatialNorm_nonneg n T m (spatialGradVec v₀))
        (spatialNorm_nonneg n T m (spatialGradVec v₁)))
      (mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) m)
        (pow_nonneg (one_add_two_nn (spatialNorm_nonneg n T 1 v₀)
          (spatialNorm_nonneg n T 1 v₁)) m))
    refine le_trans (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_left hmb (mul_nonneg hspec.1.le hM0)).trans_eq ?_)
    rw [pow_succ]; ring
  exact ⟨hpi.1, h0_le, hm_le⟩
private lemma double_sum_eq_prod_univ {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), f p.1 p.2) =
      ∑ i : Fin n, ∑ j : Fin n, f i j := by
  rw [← Finset.univ_product_univ, Finset.sum_product]
private lemma card_prod_fin_univ (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).card : ℝ) = (n : ℝ) ^ 2 := by
  simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring

private lemma viscousQuadRem_eq_sum_hess {n s : ℕ} {H : Euc n → Euc n → ℝ}
    (hH_cd : ContDiff ℝ (s : ℕ) (Function.uncurry H)) (hs : 2 ≤ s)
    (u h : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) :
    (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
      (∫ r in (0 : ℝ)..1, (1 - r) *
        hamHessEntry H p.1 p.2 x (spatialGradVec u x t + r • spatialGradVec h x t)) *
        ((spatialGradVec h x t).ofLp p.1 * (spatialGradVec h x t).ofLp p.2)) =
    viscousQuadRem H u h x t := by
  have hH2 : ContDiff ℝ (2 : ℕ) (fun q ↦ H x q) :=
    (hH_cd.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr hs)).comp
      (contDiff_const.prodMk contDiff_id)
  rw [viscousQuadRem, viscousQuadRem_eq_integral hH2, ← double_sum_eq_prod_univ]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- `C^m` spatial estimate on the linearized drift error `(D_pH(x, Du) - D_pH(x, Dũ)) · Dh`. -/
theorem driftDiff_spatialNorm_le (n m : ℕ) :
    ∃ C > 0, ∀ (T R M_H : ℝ) {H : Euc n → Euc n → ℝ},
      HasBoundedJointDerivsOnBall n n (m + 2) R M_H H → ∀ {u uTilde h : Euc n → ℝ → ℝ},
      HasBoundedSpatialDerivs n T (m + 1) u →
      HasBoundedSpatialDerivs n T (m + 1) uTilde →
      HasBoundedSpatialDerivs n T (m + 1) h →
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
        ‖spatialGradVec uTilde x t + r • (spatialGradVec u x t - spatialGradVec uTilde x t)‖ ≤ R) →
      HasBoundedSpatialDerivs n T m (fun x t ↦
          inner ℝ (hamGradP H x (spatialGradVec u x t) - hamGradP H x (spatialGradVec uTilde x t))
            (spatialGradVec h x t)) ∧
        spatialNorm n T m (fun x t ↦
            inner ℝ (hamGradP H x (spatialGradVec u x t) - hamGradP H x (spatialGradVec uTilde x t))
              (spatialGradVec h x t)) ≤
          C * M_H * (1 + spatialNorm n T 1 uTilde +
              spatialNorm n T 1 (fun x t ↦ u x t - uTilde x t)) ^ m *
            (1 + spatialNorm n T (m + 1) uTilde +
              spatialNorm n T (m + 1) (fun x t ↦ u x t - uTilde x t)) *
            (spatialNorm n T (m + 1) (fun x t ↦ u x t - uTilde x t) * spatialNorm n T 1 h +
              spatialNorm n T 1 (fun x t ↦ u x t - uTilde x t) * spatialNorm n T (m + 1) h) := by
  let C_p := (spatialNorm_param_integral_le n n m).choose
  have hC_p := (spatialNorm_param_integral_le n n m).choose_spec.1
  obtain ⟨C_m, hC_m, hmul⟩ := spatialNorm_mul_le n m
  let A_n : ℝ := max (n : ℝ) 1
  have hAn_ge1 : 1 ≤ A_n := le_max_right _ _
  let C_ij : ℝ := (n : ℝ) ^ 2 * C_m * (C_m + C_p * A_n ^ (m + 1))
  let C_tot : ℝ := (n : ℝ) ^ 2 * C_ij + 1
  refine ⟨C_tot, by positivity, fun T R M_H {H} hH {u uTilde h} hu huT hh hball ↦ ?_⟩
  have hM0 := ((hasBoundedJointDerivsOnBall_iff n n (m + 2) R M_H H).mp hH).1
  have hH_cd := ((hasBoundedJointDerivsOnBall_iff n n (m + 2) R M_H H).mp hH).2.1
  let d : Euc n → ℝ → ℝ := fun x t ↦ u x t - uTilde x t
  have hd : HasBoundedSpatialDerivs n T (m + 1) d := hu.sub huT
  have hball' : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialGradVec uTilde x t + r • spatialGradVec d x t‖ ≤ R := fun r hr x t ht ↦ by
    rw [spatialGradVec_sub_pt ((bd_contDiff_ns hu ht).differentiable (by norm_num) x)
      ((bd_contDiff_ns huT ht).differentiable (by norm_num) x)]
    exact hball r hr x t ht
  let J : Fin n → Fin n → Euc n → ℝ → ℝ := fun i j x t ↦
    ∫ r in (0 : ℝ)..1, (1 : ℝ) *
      hamHessEntry H i j x (spatialGradVec uTilde x t + r • spatialGradVec d x t)
  let term : Fin n × Fin n → Euc n → ℝ → ℝ := fun p x t ↦
    J p.1 p.2 x t * ((spatialGradVec d x t).ofLp p.1 * (spatialGradVec h x t).ofLp p.2)
  let Q_fac : ℝ := M_H * (1 + spatialNorm n T 1 uTilde + spatialNorm n T 1 d) ^ m *
    (1 + spatialNorm n T (m + 1) uTilde + spatialNorm n T (m + 1) d) *
    (spatialNorm n T (m + 1) d * spatialNorm n T 1 h +
      spatialNorm n T 1 d * spatialNorm n T (m + 1) h)
  have hQ_nn : 0 ≤ Q_fac :=
    mul_nonneg (mul_nonneg (mul_nonneg hM0 (pow_nonneg (one_add_two_nn
        (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _)) _))
      (one_add_two_nn (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _)))
      (add_nonneg (mul_nonneg (spatialNorm_nonneg n T (m + 1) d) (spatialNorm_nonneg n T 1 h))
        (mul_nonneg (spatialNorm_nonneg n T 1 d) (spatialNorm_nonneg n T (m + 1) h)))
  have hpow_ge1 : (1 : ℝ) ≤ (1 + spatialNorm n T 1 uTilde + spatialNorm n T 1 d) ^ m *
      (1 + spatialNorm n T (m + 1) uTilde + spatialNorm n T (m + 1) d) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith [spatialNorm_nonneg n T 1 uTilde, spatialNorm_nonneg n T 1 d]))
      (by linarith [spatialNorm_nonneg n T (m + 1) uTilde, spatialNorm_nonneg n T (m + 1) d])
  have hterm : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
      HasBoundedSpatialDerivs n T m (term p) ∧
        spatialNorm n T m (term p) ≤ C_ij * Q_fac := fun p _ ↦ by
    obtain ⟨i, j⟩ := p
    obtain ⟨hJ_bd, hJ0, hJm⟩ := hessParam_spatialNorm_le hH (continuousOn_const (c := (1 : ℝ)))
      (fun _ _ ↦ by norm_num) huT hd hball' i j
    obtain ⟨hdi_bd, hdi_m⟩ := spatialNorm_gradCoord_le hd i
    obtain ⟨hhj_bd, hhj_m⟩ := spatialNorm_gradCoord_le hh j
    obtain ⟨_, hdi_0⟩ := spatialNorm_gradCoord_le (hd.mono (by omega : 1 ≤ m + 1)) i
    obtain ⟨_, hhj_0⟩ := spatialNorm_gradCoord_le (hh.mono (by omega : 1 ≤ m + 1)) j
    obtain ⟨hdh_bd, hdh_m⟩ := hmul T hdi_bd hhj_bd
    have hdh_0 := gradCoord_mul_zero_le (hd.mono (by omega : 1 ≤ m + 1))
      (hh.mono (by omega : 1 ≤ m + 1)) i j
    obtain ⟨hfull_bd, hfull_m⟩ := hmul T hJ_bd hdh_bd
    refine ⟨hfull_bd, hfull_m.trans ?_⟩
    have hdh_m' : spatialNorm n T m _ ≤ C_m * (n : ℝ) ^ 2 *
        (spatialNorm n T 1 d * spatialNorm n T (m + 1) h +
          spatialNorm n T (m + 1) d * spatialNorm n T 1 h) :=
      (hdh_m.trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hdi_0 hhj_m (spatialNorm_nonneg _ _ _ _)
          (mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg n T 1 d)))
        (mul_le_mul hdi_m hhj_0 (spatialNorm_nonneg _ _ _ _)
          (mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg n T (m + 1) d))))
        hC_m.le)).trans_eq (by ring)
    have ht1 : spatialNorm n T 0 (J i j) * spatialNorm n T m
        (fun x t ↦ (spatialGradVec d x t).ofLp i * (spatialGradVec h x t).ofLp j) ≤
        C_m * (n : ℝ) ^ 2 * Q_fac := by
      refine (mul_le_mul hJ0 hdh_m' (spatialNorm_nonneg _ _ _ _) hM0).trans ?_
      dsimp only [Q_fac]
      rw [show M_H * (C_m * (n : ℝ) ^ 2 * (spatialNorm n T 1 d * spatialNorm n T (m + 1) h +
          spatialNorm n T (m + 1) d * spatialNorm n T 1 h)) = C_m * (n : ℝ) ^ 2 *
          (M_H * 1 * (spatialNorm n T (m + 1) d * spatialNorm n T 1 h +
            spatialNorm n T 1 d * spatialNorm n T (m + 1) h)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC_m.le (sq_nonneg _))
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_ge1 hM0)
        (add_nonneg (mul_nonneg (spatialNorm_nonneg n T (m + 1) d) (spatialNorm_nonneg n T 1 h))
          (mul_nonneg (spatialNorm_nonneg n T 1 d) (spatialNorm_nonneg n T (m + 1) h)))
    have ht2 : spatialNorm n T m (J i j) * spatialNorm n T 0
        (fun x t ↦ (spatialGradVec d x t).ofLp i * (spatialGradVec h x t).ofLp j) ≤
        (C_p * A_n ^ (m + 1) * (n : ℝ) ^ 2) * Q_fac := by
      change spatialNorm n T m (J i j) ≤ C_p * A_n ^ (m + 1) * M_H *
        (1 + spatialNorm n T 1 uTilde + spatialNorm n T 1 d) ^ m *
        (1 + spatialNorm n T (m + 1) uTilde + spatialNorm n T (m + 1) d) at hJm
      have hAn_nn := le_trans zero_le_one hAn_ge1
      have hpow_nn := pow_nonneg (one_add_two_nn (spatialNorm_nonneg n T 1 uTilde)
        (spatialNorm_nonneg n T 1 d)) m
      have h1m_nn := one_add_two_nn (spatialNorm_nonneg n T (m + 1) uTilde)
        (spatialNorm_nonneg n T (m + 1) d)
      refine (mul_le_mul hJm hdh_0 (spatialNorm_nonneg _ _ _ _) (mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg hC_p.le (pow_nonneg hAn_nn _)) hM0) hpow_nn) h1m_nn)).trans ?_
      dsimp only [Q_fac]
      rw [show (C_p * A_n ^ (m + 1) * M_H * (1 + spatialNorm n T 1 uTilde + spatialNorm n T 1 d) ^ m
            * (1 + spatialNorm n T (m + 1) uTilde + spatialNorm n T (m + 1) d)) *
            ((n : ℝ) ^ 2 * (spatialNorm n T 1 d * spatialNorm n T 1 h)) =
          (C_p * A_n ^ (m + 1) * (n : ℝ) ^ 2) * (M_H * (1 + spatialNorm n T 1 uTilde +
            spatialNorm n T 1 d) ^ m * (1 + spatialNorm n T (m + 1) uTilde +
            spatialNorm n T (m + 1) d) * (spatialNorm n T 1 d * spatialNorm n T 1 h)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_right (spatialNorm_mono hd (by omega)) (spatialNorm_nonneg _ _ _ _))
          (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _)))
        (mul_nonneg (mul_nonneg hM0 hpow_nn) h1m_nn))
        (mul_nonneg (mul_nonneg hC_p.le (pow_nonneg hAn_nn _)) (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hC_m.le).trans_eq
      (by dsimp only [C_ij]; ring)
  obtain ⟨hsum_bd, hsum_norm⟩ := hasBoundedSpatialDerivs_finset_sum Finset.univ term
    (fun p hp ↦ (hterm p hp).1) (C_ij * Q_fac) (mul_nonneg (by positivity) hQ_nn)
    (fun p hp ↦ (hterm p hp).2)
  have heq_Icc : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), term p x t) =
      inner ℝ (hamGradP H x (spatialGradVec u x t) - hamGradP H x (spatialGradVec uTilde x t))
        (spatialGradVec h x t) := fun x t ht ↦ by
    have hH2 : ContDiff ℝ (2 : ℕ) (fun q ↦ H x q) :=
      (hH_cd.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega : 2 ≤ m + 2))).comp
        (contDiff_const.prodMk contDiff_id)
    rw [inner_hamGradP_sub_eq_integral hH2,
      ← spatialGradVec_sub_pt ((bd_contDiff_ns hu ht).differentiable (by norm_num) x)
        ((bd_contDiff_ns huT ht).differentiable (by norm_num) x),
      ← double_sum_eq_prod_univ]
    exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [term, J]; simp only [one_mul]; ring
  have hfin_le : spatialNorm n T m
      (fun x t ↦ ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), term p x t) ≤ C_tot * Q_fac := by
    refine hsum_norm.trans ?_; rw [card_prod_fin_univ, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hQ_nn
    dsimp only [C_tot]; linarith
  refine ⟨hsum_bd.congr heq_Icc, (spatialNorm_congr heq_Icc).symm.trans_le ?_⟩
  simpa only [Q_fac, d, mul_assoc] using hfin_le

/-- `C^m` spatial estimate on the quadratic Taylor remainder `viscousQuadRem H u h`. -/
theorem viscousQuadRem_spatialNorm_le (n m : ℕ) :
    ∃ C > 0, ∀ (T R M_H : ℝ) {H : Euc n → Euc n → ℝ},
      HasBoundedJointDerivsOnBall n n (m + 2) R M_H H → ∀ {u h : Euc n → ℝ → ℝ},
      HasBoundedSpatialDerivs n T (m + 1) u →
      HasBoundedSpatialDerivs n T (m + 1) h →
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
        ‖spatialGradVec u x t + r • spatialGradVec h x t‖ ≤ R) →
      HasBoundedSpatialDerivs n T m (viscousQuadRem H u h) ∧
        spatialNorm n T m (viscousQuadRem H u h) ≤
          C * M_H * ((1 + spatialNorm n T 1 u + spatialNorm n T 1 h) ^ m *
            (1 + spatialNorm n T (m + 1) u + spatialNorm n T (m + 1) h) *
            (spatialNorm n T 1 h) ^ 2 +
            spatialNorm n T (m + 1) h * spatialNorm n T 1 h) := by
  let C_p := (spatialNorm_param_integral_le n n m).choose
  have hC_p := (spatialNorm_param_integral_le n n m).choose_spec.1
  obtain ⟨C_m, hC_m, hmul⟩ := spatialNorm_mul_le n m
  let A_n : ℝ := max (n : ℝ) 1
  have hAn_ge1 : 1 ≤ A_n := le_max_right _ _
  let C_ij : ℝ := (n : ℝ) ^ 2 * C_m * (2 * C_m + C_p * A_n ^ (m + 1))
  let C_tot : ℝ := (n : ℝ) ^ 2 * C_ij + 1
  refine ⟨C_tot, by positivity, fun T R M_H {H} hH {u h} hu hh hball ↦ ?_⟩
  have hM0 := ((hasBoundedJointDerivsOnBall_iff n n (m + 2) R M_H H).mp hH).1
  have hH_cd := ((hasBoundedJointDerivsOnBall_iff n n (m + 2) R M_H H).mp hH).2.1
  let K : Fin n → Fin n → Euc n → ℝ → ℝ := fun i j x t ↦
    ∫ r in (0 : ℝ)..1, (1 - r) *
      hamHessEntry H i j x (spatialGradVec u x t + r • spatialGradVec h x t)
  let term : Fin n × Fin n → Euc n → ℝ → ℝ := fun p x t ↦
    K p.1 p.2 x t * ((spatialGradVec h x t).ofLp p.1 * (spatialGradVec h x t).ofLp p.2)
  let Q_fac : ℝ := M_H * ((1 + spatialNorm n T 1 u + spatialNorm n T 1 h) ^ m *
    (1 + spatialNorm n T (m + 1) u + spatialNorm n T (m + 1) h) * (spatialNorm n T 1 h) ^ 2 +
    spatialNorm n T (m + 1) h * spatialNorm n T 1 h)
  have hQ_nn : 0 ≤ Q_fac := mul_nonneg hM0 (add_nonneg
    (mul_nonneg (mul_nonneg (pow_nonneg (one_add_two_nn (spatialNorm_nonneg n T 1 u)
        (spatialNorm_nonneg n T 1 h)) _)
      (one_add_two_nn (spatialNorm_nonneg n T (m + 1) u) (spatialNorm_nonneg n T (m + 1) h)))
      (sq_nonneg _))
    (mul_nonneg (spatialNorm_nonneg n T (m + 1) h) (spatialNorm_nonneg n T 1 h)))
  have hterm : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
      HasBoundedSpatialDerivs n T m (term p) ∧
        spatialNorm n T m (term p) ≤ C_ij * Q_fac := fun p _ ↦ by
    obtain ⟨i, j⟩ := p
    obtain ⟨hK_bd, hK0, hKm⟩ := hessParam_spatialNorm_le hH unit_one_sub_contOn
      unit_one_sub_abs_le hu hh hball i j
    obtain ⟨hhi_bd, hhi_m⟩ := spatialNorm_gradCoord_le hh i
    obtain ⟨hhj_bd, hhj_m⟩ := spatialNorm_gradCoord_le hh j
    obtain ⟨_, hhi_0⟩ := spatialNorm_gradCoord_le (hh.mono (by omega : 1 ≤ m + 1)) i
    obtain ⟨_, hhj_0⟩ := spatialNorm_gradCoord_le (hh.mono (by omega : 1 ≤ m + 1)) j
    obtain ⟨hhh_bd, hhh_m⟩ := hmul T hhi_bd hhj_bd
    have hhh_0 := gradCoord_mul_zero_le (hh.mono (by omega : 1 ≤ m + 1))
      (hh.mono (by omega : 1 ≤ m + 1)) i j
    obtain ⟨hfull_bd, hfull_m⟩ := hmul T hK_bd hhh_bd
    refine ⟨hfull_bd, hfull_m.trans ?_⟩
    have hhh_m' : spatialNorm n T m _ ≤
        2 * C_m * (n : ℝ) ^ 2 * (spatialNorm n T (m + 1) h * spatialNorm n T 1 h) :=
      (hhh_m.trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hhi_0 hhj_m (spatialNorm_nonneg _ _ _ _)
          (mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg n T 1 h)))
        (mul_le_mul hhi_m hhj_0 (spatialNorm_nonneg _ _ _ _)
          (mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg n T (m + 1) h))))
        hC_m.le)).trans_eq (by ring)
    have hpow_nn := pow_nonneg (one_add_two_nn (spatialNorm_nonneg n T 1 u)
      (spatialNorm_nonneg n T 1 h)) m
    have h1m_nn := one_add_two_nn (spatialNorm_nonneg n T (m + 1) u)
      (spatialNorm_nonneg n T (m + 1) h)
    have ht1 : spatialNorm n T 0 (K i j) * spatialNorm n T m
        (fun x t ↦ (spatialGradVec h x t).ofLp i * (spatialGradVec h x t).ofLp j) ≤
        2 * C_m * (n : ℝ) ^ 2 * Q_fac := by
      refine (mul_le_mul hK0 hhh_m' (spatialNorm_nonneg _ _ _ _) hM0).trans ?_
      dsimp only [Q_fac]
      rw [show M_H * (2 * C_m * (n : ℝ) ^ 2 *
          (spatialNorm n T (m + 1) h * spatialNorm n T 1 h)) = 2 * C_m * (n : ℝ) ^ 2 *
          (M_H * (spatialNorm n T (m + 1) h * spatialNorm n T 1 h)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (mul_nonneg (mul_nonneg hpow_nn h1m_nn) (sq_nonneg (spatialNorm n T 1 h)))) hM0)
        (by positivity)
    have ht2 : spatialNorm n T m (K i j) * spatialNorm n T 0
        (fun x t ↦ (spatialGradVec h x t).ofLp i * (spatialGradVec h x t).ofLp j) ≤
        C_p * A_n ^ (m + 1) * (n : ℝ) ^ 2 * Q_fac := by
      change spatialNorm n T m (K i j) ≤ C_p * A_n ^ (m + 1) * M_H *
        (1 + spatialNorm n T 1 u + spatialNorm n T 1 h) ^ m *
        (1 + spatialNorm n T (m + 1) u + spatialNorm n T (m + 1) h) at hKm
      rw [← sq] at hhh_0
      have hAn_nn : 0 ≤ A_n := le_trans zero_le_one hAn_ge1
      refine (mul_le_mul hKm hhh_0 (spatialNorm_nonneg _ _ _ _) (mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg hC_p.le (pow_nonneg hAn_nn _)) hM0) hpow_nn) h1m_nn)).trans ?_
      dsimp only [Q_fac]
      rw [show (C_p * A_n ^ (m + 1) * M_H * (1 + spatialNorm n T 1 u + spatialNorm n T 1 h) ^ m *
            (1 + spatialNorm n T (m + 1) u + spatialNorm n T (m + 1) h)) *
            ((n : ℝ) ^ 2 * (spatialNorm n T 1 h) ^ 2) = C_p * A_n ^ (m + 1) * (n : ℝ) ^ 2 *
            (M_H * ((1 + spatialNorm n T 1 u + spatialNorm n T 1 h) ^ m *
              (1 + spatialNorm n T (m + 1) u + spatialNorm n T (m + 1) h) *
              (spatialNorm n T 1 h) ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (spatialNorm_nonneg n T (m + 1) h) (spatialNorm_nonneg n T 1 h))) hM0)
        (mul_nonneg (mul_nonneg hC_p.le (pow_nonneg hAn_nn _)) (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hC_m.le).trans_eq
      (by dsimp only [C_ij]; ring)
  obtain ⟨hsum_bd, hsum_norm⟩ := hasBoundedSpatialDerivs_finset_sum
    (Finset.univ : Finset (Fin n × Fin n)) term (fun p hp ↦ (hterm p hp).1)
    (C_ij * Q_fac) (mul_nonneg (by positivity) hQ_nn) (fun p hp ↦ (hterm p hp).2)
  have heq_Icc : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), term p x t) = viscousQuadRem H u h x t :=
    fun x t _ ↦ viscousQuadRem_eq_sum_hess hH_cd (by omega) u h x t
  have hfin_le : spatialNorm n T m
      (fun x t ↦ ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), term p x t) ≤ C_tot * Q_fac := by
    refine hsum_norm.trans ?_; rw [card_prod_fin_univ, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hQ_nn
    dsimp only [C_tot]; linarith
  refine ⟨hsum_bd.congr heq_Icc, (spatialNorm_congr heq_Icc).symm.trans_le ?_⟩
  simpa only [Q_fac, mul_assoc] using hfin_le

/-- `C^{s, σ}` spatial Hölder estimate on `viscousQuadRem H u h` for `1 ≤ s`. -/
theorem viscousQuadRem_spatialHolderNorm_le (n s : ℕ) (_hs : 1 ≤ s) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ (T R M_H : ℝ) {H : Euc n → Euc n → ℝ},
      HasBoundedJointDerivsOnBall n n (s + 3) R M_H H → ∀ {u h : Euc n → ℝ → ℝ},
      HasFiniteSpatialHolder n T (s + 1) σ u →
      HasFiniteSpatialHolder n T (s + 1) σ h →
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
        ‖spatialGradVec u x t + r • spatialGradVec h x t‖ ≤ R) →
      HasFiniteSpatialHolder n T s σ (viscousQuadRem H u h) ∧
        spatialHolderNorm n T s σ (viscousQuadRem H u h) ≤
          C * M_H * ((1 + spatialNorm n T 2 u + spatialNorm n T 2 h) ^ s *
            (1 + spatialHolderNorm n T (s + 1) σ u + spatialHolderNorm n T (s + 1) σ h) *
            (spatialNorm n T 1 h) ^ 2 +
            spatialHolderNorm n T (s + 1) σ h * spatialNorm n T 1 h) := by
  obtain ⟨C_p, hC_p, hparam⟩ := spatialHolderNorm_param_integral_le n n s hσ0 hσ1
  obtain ⟨C_m, hC_m, hmul⟩ := spatialHolderNorm_mul_zero_le n s hσ0 hσ1
  let B_n : ℝ := max ((1 + (n : ℝ)) * (n : ℝ)) 1
  let A_n : ℝ := max (n : ℝ) 1
  let C_ij : ℝ := (n : ℝ) ^ 2 * C_m * (2 * C_m + C_p * B_n ^ s * A_n)
  let C_tot : ℝ := (n : ℝ) ^ 2 * C_ij + 1
  refine ⟨C_tot, by positivity, fun T R M_H {H} hH {u h} hu hh hball ↦ ?_⟩
  have hM0 := ((hasBoundedJointDerivsOnBall_iff n n (s + 3) R M_H H).mp hH).1
  have hH_cd := ((hasBoundedJointDerivsOnBall_iff n n (s + 3) R M_H H).mp hH).2.1
  let K : Fin n → Fin n → Euc n → ℝ → ℝ := fun i j x t ↦
    ∫ r in (0 : ℝ)..1, (1 - r) *
      hamHessEntry H i j x (spatialGradVec u x t + r • spatialGradVec h x t)
  let term : Fin n × Fin n → Euc n → ℝ → ℝ := fun p x t ↦
    K p.1 p.2 x t * ((spatialGradVec h x t).ofLp p.1 * (spatialGradVec h x t).ofLp p.2)
  let Q_fac : ℝ := M_H * ((1 + spatialNorm n T 2 u + spatialNorm n T 2 h) ^ s *
    (1 + spatialHolderNorm n T (s + 1) σ u + spatialHolderNorm n T (s + 1) σ h) *
    (spatialNorm n T 1 h) ^ 2 + spatialHolderNorm n T (s + 1) σ h * spatialNorm n T 1 h)
  have hQ_nn : 0 ≤ Q_fac := mul_nonneg hM0 (add_nonneg
    (mul_nonneg (mul_nonneg (pow_nonneg (one_add_two_nn (spatialNorm_nonneg n T 2 u)
        (spatialNorm_nonneg n T 2 h)) _)
      (one_add_two_nn (spatialHolderNorm_nonneg n T (s + 1) σ u)
        (spatialHolderNorm_nonneg n T (s + 1) σ h))) (sq_nonneg _))
    (mul_nonneg (spatialHolderNorm_nonneg n T (s + 1) σ h) (spatialNorm_nonneg n T 1 h)))
  have hgv0_u := spatialHolderNorm_gradVec_zero_le hσ0 hσ1 hu.bounded _hs
  have hgv0_h := spatialHolderNorm_gradVec_zero_le hσ0 hσ1 hh.bounded _hs
  have hterm : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
      HasFiniteSpatialHolder n T s σ (term p) ∧
        spatialHolderNorm n T s σ (term p) ≤ C_ij * Q_fac := fun p _ ↦ by
    obtain ⟨i, j⟩ := p
    obtain ⟨hgu, hgsu⟩ := spatialHolderNorm_spatialGradVec_le hu
    obtain ⟨hgh, hgsh⟩ := spatialHolderNorm_spatialGradVec_le hh
    have hpi := hparam T R M_H unit_one_sub_contOn unit_one_sub_abs_le (hH.hamHessEntry i j)
      hgu hgh hball
    have hK0 : spatialNorm n T 0 (K i j) ≤ M_H := spatialNorm_le hM0 fun α hα x t ht ↦ by
      have hα0 := multiIndex_eq_zero_of_degree_eq_zero
        (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hα))
      subst hα0; rw [spatialPartial_zero, Real.norm_eq_abs]
      exact hamHessEntry_param_zero_le (hH.mono (by omega)) unit_one_sub_abs_le hball i j x ht
    have hKs : spatialHolderNorm n T s σ (K i j) ≤ C_p * B_n ^ s * A_n * M_H *
        (1 + spatialNorm n T 2 u + spatialNorm n T 2 h) ^ s *
        (1 + spatialHolderNorm n T (s + 1) σ u + spatialHolderNorm n T (s + 1) σ h) := by
      refine hpi.2.trans ?_
      have hpow0 : (1 + spatialHolderNorm n T 0 σ (spatialGradVec u) +
          spatialHolderNorm n T 0 σ (spatialGradVec h)) ^ s ≤
          B_n ^ s * (1 + spatialNorm n T 2 u + spatialNorm n T 2 h) ^ s :=
        (pow_le_pow_left₀ (one_add_two_nn (spatialHolderNorm_nonneg _ _ _ _ _)
            (spatialHolderNorm_nonneg _ _ _ _ _)) (by linarith) s).trans
          (scale_one_add_pow (by positivity : 0 ≤ (1 + (n : ℝ)) * (n : ℝ))
            (spatialNorm_nonneg n T 2 u) (spatialNorm_nonneg n T 2 h) s)
      have h1s : 1 + spatialHolderNorm n T s σ (spatialGradVec u) +
          spatialHolderNorm n T s σ (spatialGradVec h) ≤
          A_n * (1 + spatialHolderNorm n T (s + 1) σ u +
            spatialHolderNorm n T (s + 1) σ h) := by
        have hsc := scale_one_add_pow (Nat.cast_nonneg n)
          (spatialHolderNorm_nonneg n T (s + 1) σ u) (spatialHolderNorm_nonneg n T (s + 1) σ h) 1
        simp only [pow_one] at hsc
        exact (by linarith :
          1 + spatialHolderNorm n T s σ (spatialGradVec u) +
            spatialHolderNorm n T s σ (spatialGradVec h) ≤
          1 + (n : ℝ) * spatialHolderNorm n T (s + 1) σ u +
            (n : ℝ) * spatialHolderNorm n T (s + 1) σ h).trans hsc
      have hmb := mul_le_mul hpow0 h1s
        (one_add_two_nn (spatialHolderNorm_nonneg _ _ _ _ _) (spatialHolderNorm_nonneg _ _ _ _ _))
        (mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) s)
          (pow_nonneg (one_add_two_nn (spatialNorm_nonneg _ _ _ _)
            (spatialNorm_nonneg _ _ _ _)) s))
      refine le_trans (le_of_eq (by ring))
        ((mul_le_mul_of_nonneg_left hmb (mul_nonneg hC_p.le hM0)).trans_eq (by ring))
    obtain ⟨hhi_bd, hhi_s⟩ := spatialHolderNorm_gradCoord_le hh i
    obtain ⟨hhj_bd, hhj_s⟩ := spatialHolderNorm_gradCoord_le hh j
    obtain ⟨_, hhi_0⟩ := spatialNorm_gradCoord_le (hh.bounded.mono (by omega : 1 ≤ s + 1)) i
    obtain ⟨_, hhj_0⟩ := spatialNorm_gradCoord_le (hh.bounded.mono (by omega : 1 ≤ s + 1)) j
    obtain ⟨hhh_bd, hhh_s⟩ := hmul T hhi_bd hhj_bd
    have hhh_0 := gradCoord_mul_zero_le (hh.bounded.mono (by omega : 1 ≤ s + 1))
      (hh.bounded.mono (by omega : 1 ≤ s + 1)) i j
    obtain ⟨hfull_bd, hfull_s⟩ := hmul T hpi.1 hhh_bd
    refine ⟨hfull_bd, hfull_s.trans ?_⟩
    have hhh_s' : spatialHolderNorm n T s σ _ ≤
        2 * C_m * (n : ℝ) ^ 2 * (spatialHolderNorm n T (s + 1) σ h * spatialNorm n T 1 h) :=
      (hhh_s.trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hhi_0 hhj_s (spatialHolderNorm_nonneg _ _ _ _ _)
          (mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg n T 1 h)))
        (mul_le_mul hhi_s hhj_0 (spatialNorm_nonneg _ _ _ _)
          (mul_nonneg (Nat.cast_nonneg n) (spatialHolderNorm_nonneg n T (s + 1) σ h))))
        hC_m.le)).trans_eq (by ring)
    have hpow_nn := pow_nonneg (one_add_two_nn (spatialNorm_nonneg n T 2 u)
      (spatialNorm_nonneg n T 2 h)) s
    have h1m_nn := one_add_two_nn (spatialHolderNorm_nonneg n T (s + 1) σ u)
      (spatialHolderNorm_nonneg n T (s + 1) σ h)
    have ht1 : spatialNorm n T 0 (K i j) * spatialHolderNorm n T s σ
        (fun x t ↦ (spatialGradVec h x t).ofLp i * (spatialGradVec h x t).ofLp j) ≤
        2 * C_m * (n : ℝ) ^ 2 * Q_fac := by
      refine (mul_le_mul hK0 hhh_s' (spatialHolderNorm_nonneg _ _ _ _ _) hM0).trans ?_
      dsimp only [Q_fac]
      rw [show M_H * (2 * C_m * (n : ℝ) ^ 2 *
          (spatialHolderNorm n T (s + 1) σ h * spatialNorm n T 1 h)) = 2 * C_m * (n : ℝ) ^ 2 *
          (M_H * (spatialHolderNorm n T (s + 1) σ h * spatialNorm n T 1 h)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (mul_nonneg (mul_nonneg hpow_nn h1m_nn) (sq_nonneg _))) hM0) (by positivity)
    have ht2 : spatialHolderNorm n T s σ (K i j) * spatialNorm n T 0
        (fun x t ↦ (spatialGradVec h x t).ofLp i * (spatialGradVec h x t).ofLp j) ≤
        C_p * B_n ^ s * A_n * (n : ℝ) ^ 2 * Q_fac := by
      have hBn_nn := le_trans zero_le_one (le_max_right ((1 + (n : ℝ)) * (n : ℝ)) 1)
      have hAn_nn := le_trans zero_le_one (le_max_right (n : ℝ) 1)
      rw [← sq] at hhh_0
      refine (mul_le_mul hKs hhh_0 (spatialNorm_nonneg _ _ _ _) (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg hC_p.le (pow_nonneg hBn_nn _)) hAn_nn) hM0)
        hpow_nn) h1m_nn)).trans ?_
      dsimp only [Q_fac]
      rw [show (C_p * B_n ^ s * A_n * M_H * (1 + spatialNorm n T 2 u + spatialNorm n T 2 h) ^ s *
            (1 + spatialHolderNorm n T (s + 1) σ u + spatialHolderNorm n T (s + 1) σ h)) *
            ((n : ℝ) ^ 2 * (spatialNorm n T 1 h) ^ 2) = C_p * B_n ^ s * A_n * (n : ℝ) ^ 2 *
            (M_H * ((1 + spatialNorm n T 2 u + spatialNorm n T 2 h) ^ s *
              (1 + spatialHolderNorm n T (s + 1) σ u + spatialHolderNorm n T (s + 1) σ h) *
              (spatialNorm n T 1 h) ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) (spatialNorm_nonneg _ _ _ _))) hM0)
        (mul_nonneg (mul_nonneg (mul_nonneg hC_p.le (pow_nonneg hBn_nn _)) hAn_nn) (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hC_m.le).trans_eq
      (by dsimp only [C_ij]; ring)
  obtain ⟨hsum_bd, hsum_norm⟩ := hasFiniteSpatialHolder_finset_sum Finset.univ term
    (fun p hp ↦ (hterm p hp).1) (C_ij * Q_fac) (mul_nonneg (by positivity) hQ_nn)
    (fun p hp ↦ (hterm p hp).2)
  have heq_Icc : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), term p x t) = viscousQuadRem H u h x t :=
    fun x t _ ↦ viscousQuadRem_eq_sum_hess hH_cd (by omega) u h x t
  have hfin_le : spatialHolderNorm n T s σ
      (fun x t ↦ ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), term p x t) ≤ C_tot * Q_fac := by
    refine hsum_norm.trans ?_; rw [card_prod_fin_univ, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hQ_nn; dsimp only [C_tot]; linarith
  refine ⟨hsum_bd.congr heq_Icc, (spatialHolderNorm_congr heq_Icc).symm.trans_le ?_⟩
  simpa only [Q_fac, mul_assoc] using hfin_le

/-- Continuous extension of `f_ε[u + h]` to `\overline Q_T` given by Eq. (6.17)
(`GGKTZ_revised.tex:1950-1960`). -/
@[expose] def residualExtension {n Nstar : ℕ} (K : SmoothingKernel n Nstar) (θ : ℝ)
    (H : Euc n → Euc n → ℝ) (g : Euc n → ℝ) (u R h : Euc n → ℝ → ℝ)
    (x : Euc n) (t : ℝ) : ℝ :=
  (R x t - smoothOp K θ R x t) +
    inner ℝ (hamGradP H x (spatialGradVec u x t) -
      hamGradP H x (spatialGradVec (smoothedIterate K θ g u) x t)) (spatialGradVec h x t) +
    viscousQuadRem H u h x t

/-! ### Proposition 6.8: Sharp One-Step Nash--Moser Estimate -/

/-- Proposition 6.8 (One-step Nash--Moser estimate, `GGKTZ_revised.tex:1980-2030`).
For `m ≥ 1`, `N ≥ m + 2`, `σ ∈ [0, 1)`, `N + σ ≤ N_* + 1`, `0 < ε ≤ 1`, `θ ≥ 1`, and
`H ∈ C_b^{m+2}(ℝⁿ × B(0, r))` locally, given a bounded continuous extension `R` of `f_ε[u]` to
`\overline Q_T` with `u, R` having jointly continuous bounded spatial derivatives through order
`N`, any smoothed Newton step satisfies `|h|_{m+1} ≤ C θ |R|_m`, `|h|_1 ≤ C |R|_m`, and the
one-step residual bound for the continuous extension `residualExtension K θ H g u R h`, with
`C` independent of `ε`, `θ`, and `|u|_{N, σ}`. -/
theorem proposition_6_8_onestep_estimate (n m N Nstar : ℕ) (hm : 1 ≤ m) (hN : m + 2 ≤ N)
    (K : SmoothingKernel n Nstar) {T σ M : ℝ} (hT : 0 < T) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hNstar : (N : ℝ) + σ ≤ (Nstar : ℝ) + 1) (hM : 0 ≤ M) (H : Euc n → Euc n → ℝ)
    (hH : HamLocalSmooth n (m + 2) H) (g : Euc n → ℝ)
    (hg : HasFiniteSpatialHolder n T N σ (fun x _ ↦ g x)) :
    ∃ C > 0, ∀ {ε θ : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ θ → ∀ {u R h : Euc n → ℝ → ℝ},
      IsClassicalParabolicSol n T u →
      spatialNorm n T (m + 1) u ≤ M →
      HasContBoundedSpatialDerivs n T N u →
      HasFiniteSpatialHolder n T N σ u →
      (∀ x : Euc n, ∀ t ∈ Set.Ioc 0 T, R x t = viscousResidual T ε H u x t) →
      HasContBoundedSpatialDerivs n T N R →
      spatialNorm n T 1 R ≤ 1 →
      HasFiniteSpatialHolder n T N σ R →
      SolvesViscousLin n T ε
        (fun x t ↦ hamGradP H x (spatialGradVec (smoothedIterate K θ g u) x t))
        (fun x t ↦ -smoothOp K θ R x t) h →
      HasContBoundedSpatialDerivs n T (m + 1) h ∧
        spatialNorm n T (m + 1) h ≤ C * θ * spatialNorm n T m R ∧
        spatialNorm n T 1 h ≤ C * spatialNorm n T m R ∧
        (∀ x : Euc n, ∀ t ∈ Set.Ioc 0 T,
          residualExtension K θ H g u R h x t =
            viscousResidual T ε H (fun y s ↦ u y s + h y s) x t) ∧
        HasBoundedSpatialDerivs n T m (residualExtension K θ H g u R h) ∧
        spatialNorm n T m (residualExtension K θ H g u R h) ≤
          C * θ ^ ((m : ℝ) - N - σ) * spatialHolderNorm n T N σ R +
            C * θ ^ ((m : ℝ) + 1 - N - σ) *
              spatialHolderNorm n T N σ (fun y s ↦ u y s - g y) * spatialNorm n T m R +
            C * θ * (spatialNorm n T m R) ^ 2 := by
  let g_fun : Euc n → ℝ → ℝ := fun x _ ↦ g x
  have hg_bd : HasBoundedSpatialDerivs n T (m + 2) g_fun := hg.bounded.mono hN
  have hg_cb : HasContBoundedSpatialDerivs n T (m + 2) g_fun := .of_time_indep hT hg_bd
  let M_g1 := spatialNorm n T (m + 1) g_fun; let M_g2 := spatialNorm n T (m + 2) g_fun
  have hMg1_nn : 0 ≤ M_g1 := spatialNorm_nonneg _ _ _ _
  have hMg2_nn : 0 ≤ M_g2 := spatialNorm_nonneg _ _ _ _
  let intK : ℝ := ∫ y : Euc n, |K.fn y|
  have hintK_nn : 0 ≤ intK := integral_nonneg fun _ ↦ abs_nonneg _
  let M_uTilde : ℝ := M_g1 + intK * (M + M_g1); have hMuT_nn : 0 ≤ M_uTilde := by positivity
  obtain ⟨C_sm2, hC_sm2, hsm2⟩ :=
    lemma_6_2_smoothing n Nstar (m + 1) (m + 2) (Nat.le_succ _) K le_rfl zero_lt_one
  let R₁ : ℝ := (n : ℝ) * max M M_uTilde + 1; have hR₁_nn : 0 ≤ R₁ := by positivity
  obtain ⟨M_H1, hM_H1⟩ := hH R₁ hR₁_nn
  have hM_H1_nn : 0 ≤ M_H1 :=
    ((hasBoundedJointDerivsOnBall_iff n n (m + 2) R₁ M_H1 H).mp hM_H1).1
  obtain ⟨C_c1, hC_c1, hcomp1⟩ := spatialNorm_comp_le n n 1
  obtain ⟨C_cm1, hC_cm1, hcomp_m1⟩ := spatialNorm_comp_le n n (m + 1)
  let M_b1 := C_c1 * ((n : ℝ) * M_H1) * (1 + R₁) ^ 1 * (1 + R₁)
  have hMb1_nn : 0 ≤ M_b1 := by positivity
  let C_b : ℝ := C_cm1 * ((n : ℝ) * M_H1) * (1 + R₁) ^ (m + 1) *
    (1 + (n : ℝ) * (M_g2 + C_sm2 * (M + M_g1)))
  have hCb_nn : 0 ≤ C_b := by positivity
  obtain ⟨C_fm, hC_fm, hsm_f⟩ :=
    lemma_6_2_smoothing n Nstar m (m + 1) (Nat.le_succ m) K le_rfl zero_lt_one
  obtain ⟨C_lm, hC_lm, hlin_m⟩ := lemma_6_4_linear_uniform n (m + 1) hT hMb1_nn
  obtain ⟨C_l1, hC_l1, hlin_1⟩ := lemma_6_4_linear_uniform n 1 hT hMb1_nn
  let C_h : ℝ := C_lm * (C_fm + C_b * intK)
  let C_h1 : ℝ := C_l1 * (1 + M_b1) * intK
  have hCh_nn : 0 ≤ C_h := by positivity
  have hCh1_nn : 0 ≤ C_h1 := by positivity
  let R₂ : ℝ := (n : ℝ) * (M + C_h1) + 1
  obtain ⟨M_H2, hM_H2⟩ := hH R₂ (by positivity)
  have hM_H2_nn : 0 ≤ M_H2 :=
    ((hasBoundedJointDerivsOnBall_iff n n (m + 2) R₂ M_H2 H).mp hM_H2).1
  obtain ⟨C_aR, hC_aR, haR⟩ := lemma_6_3_smoothing_approx n Nstar m N (by omega) K hσ0 hσ1 hNstar
  obtain ⟨C_aUm, hC_aUm, haUm⟩ :=
    lemma_6_3_smoothing_approx n Nstar (m + 1) N (by omega) K hσ0 hσ1 hNstar
  obtain ⟨C_aU1, hC_aU1, haU1⟩ := lemma_6_3_smoothing_approx n Nstar 1 N (by omega) K hσ0 hσ1 hNstar
  obtain ⟨C_dr, hC_dr, hdr⟩ := driftDiff_spatialNorm_le n m
  obtain ⟨C_qr, hC_qr, hqr⟩ := viscousQuadRem_spatialNorm_le n m
  let C_drift : ℝ := C_dr * M_H1 * (1 + M_uTilde + (M + M_uTilde)) ^ m *
    (1 + M_uTilde + (M + M_uTilde)) * (C_aUm * C_h1 + C_aU1 * C_h)
  let C_quad : ℝ := C_qr * M_H2 * ((1 + M + C_h1) ^ m *
    ((1 + M) * C_h1 ^ 2 + C_h * C_h1 ^ 2) + C_h * C_h1)
  have hCdrift_nn : 0 ≤ C_drift := by positivity
  have hCquad_nn : 0 ≤ C_quad := by positivity
  let C_tot : ℝ := max (max C_h C_h1) (max C_aR (max C_drift C_quad)) + 1
  refine ⟨C_tot, by positivity, fun {ε θ} hε0 _hε1 hθ1 {u R h} hu hu_low hu_cb hu_high
      hR_eq hR_cb hR1 hR_high hh ↦ ?_⟩
  let uTilde := smoothedIterate K θ g u
  have hu_cb0 := hu_cb.mono (Nat.zero_le N)
  have hug_bd : HasBoundedSpatialDerivs n T (m + 1) (fun y s ↦ u y s - g y) :=
    (hu_high.bounded.mono (by omega : m + 1 ≤ N)).sub (hg_bd.mono (Nat.le_succ _))
  have hug_cb0 : HasContBoundedSpatialDerivs n T 0 (fun y s ↦ u y s - g y) :=
    hu_cb0.sub (hg_cb.mono (Nat.zero_le _))
  have hS_cb : HasContBoundedSpatialDerivs n T (m + 2) (smoothOp K θ (fun y s ↦ u y s - g y)) :=
    .of_smoothOp K hθ1 (m + 2) hug_cb0
  have huT_cb : HasContBoundedSpatialDerivs n T (m + 2) uTilde :=
    (hg_cb.add hS_cb : HasContBoundedSpatialDerivs n T (m + 2)
      (fun x t ↦ g_fun x t + smoothOp K θ _ x t))
  have hS_m1 := lemma_6_2_smoothing_same K (θ := θ) (by linarith) le_rfl zero_lt_one
    ((hasFiniteSpatialHolder_iff _).mpr ⟨hug_bd, fun h0 ↦ absurd rfl h0⟩)
  simp only [spatialHolderNorm_zero_exp] at hS_m1
  have hug_norm : spatialNorm n T (m + 1) (fun y s ↦ u y s - g y) ≤ M + M_g1 :=
    (spatialNorm_sub_le (hu_high.bounded.mono (by omega)) (hg_bd.mono (Nat.le_succ _))).trans
      (add_le_add hu_low le_rfl)
  have huT_low : spatialNorm n T (m + 1) uTilde ≤ M_uTilde :=
    (spatialNorm_add_le (hg_bd.mono (Nat.le_succ _)) hS_m1.1.bounded).trans
      (add_le_add le_rfl (hS_m1.2.trans (mul_le_mul_of_nonneg_left hug_norm hintK_nn)))
  have hS_m2 := hsm2 T θ hθ1 (fun y s ↦ u y s - g y) hug_bd
  simp only [spatialHolderNorm_zero_exp, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hS_m2
  rw [show ((m : ℝ) + (2 : ℝ) + 0 - ((m : ℝ) + 1)) = 1 by ring, Real.rpow_one] at hS_m2
  have huT_m2 : spatialNorm n T (m + 2) uTilde ≤ M_g2 + C_sm2 * θ * (M + M_g1) :=
    (spatialNorm_add_le hg_bd hS_m2.1.bounded).trans (add_le_add le_rfl
      (hS_m2.2.trans (mul_le_mul_of_nonneg_left hug_norm (by positivity))))
  have hDu_R1 : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖spatialGradVec u x t‖ ≤ R₁ := fun x t ht ↦ by
    have hsp := (norm_le_spatialNorm (hu_high.bounded.mono (by omega : 1 ≤ N)).spatialGradVec x
      ht).trans (spatialNorm_spatialGradVec_le (hu_high.bounded.mono (by omega : 1 ≤ N)))
    have hm1 := mul_le_mul_of_nonneg_left
      ((spatialNorm_mono (hu_high.bounded.mono (by omega)) (by omega : 1 ≤ m + 1)).trans hu_low)
      (Nat.cast_nonneg n)
    have hR1_m : (n : ℝ) * M ≤ R₁ := by
      dsimp only [R₁]
      linarith [mul_le_mul_of_nonneg_left (le_max_left M M_uTilde) (Nat.cast_nonneg n)]
    exact (hsp.trans hm1).trans hR1_m
  have hgvT_bd := huT_cb.bounded.spatialGradVec
  have hDuT_bd1 : spatialNorm n T 1 (spatialGradVec uTilde) ≤ R₁ := by
    refine (spatialNorm_spatialGradVec_le (huT_cb.bounded.mono (by omega : 2 ≤ m + 2))).trans ?_
    have hm1 : spatialNorm n T 2 uTilde ≤ M_uTilde :=
      (spatialNorm_mono (huT_cb.bounded.mono (Nat.le_succ _)) (by omega : 2 ≤ m + 1)).trans huT_low
    have hnm := mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg n)
    dsimp only [R₁]
    linarith [mul_le_mul_of_nonneg_left (le_max_right M M_uTilde) (Nat.cast_nonneg n)]
  have hDuT_bd0 : spatialNorm n T 0 (spatialGradVec uTilde) ≤ R₁ :=
    (spatialNorm_mono (hgvT_bd.mono (by omega : 1 ≤ m + 1)) (Nat.zero_le 1)).trans hDuT_bd1
  have hDuT_R1 : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖spatialGradVec uTilde x t‖ ≤ R₁ :=
    fun x t ht ↦ (norm_le_spatialNorm (hgvT_bd.mono (Nat.zero_le _)) x ht).trans hDuT_bd0
  let b : Euc n → ℝ → Euc n := fun x t ↦ hamGradP H x (spatialGradVec uTilde x t)
  have hb_cb : HasContBoundedSpatialDerivs n T (m + 1) b :=
    HasContBoundedSpatialDerivs.comp_joint (m + 1) hM_H1.hamGradP huT_cb.spatialGradVec hDuT_R1
  have hb1_bd : spatialNorm n T 1 b ≤ M_b1 := by
    have hbc := hcomp1 T R₁ ((n : ℝ) * M_H1) (hamGradP H) (spatialGradVec uTilde)
      (hM_H1.hamGradP.mono (by omega : 1 ≤ m + 1))
      (hgvT_bd.mono (by omega : 1 ≤ m + 1)) hDuT_R1
    refine hbc.2.trans ?_; dsimp only [M_b1]
    have h0_nn := add_nonneg zero_le_one (spatialNorm_nonneg n T 0 (spatialGradVec uTilde))
    have h1_nn := add_nonneg zero_le_one (spatialNorm_nonneg n T 1 (spatialGradVec uTilde))
    refine mul_le_mul (mul_le_mul_of_nonneg_left (by simp only [pow_one]; linarith)
      (mul_nonneg hC_c1.le (mul_nonneg (Nat.cast_nonneg n) hM_H1_nn)))
      (by linarith) h1_nn (mul_nonneg (mul_nonneg hC_c1.le
        (mul_nonneg (Nat.cast_nonneg n) hM_H1_nn)) (by linarith))
  have hbm1_bd : spatialNorm n T (m + 1) b ≤ C_b * θ := by
    have hbc := hcomp_m1 T R₁ ((n : ℝ) * M_H1) (hamGradP H) (spatialGradVec uTilde)
      hM_H1.hamGradP hgvT_bd hDuT_R1
    refine hbc.2.trans ?_
    have h1m : 1 + spatialNorm n T (m + 1) (spatialGradVec uTilde) ≤
        (1 + (n : ℝ) * (M_g2 + C_sm2 * (M + M_g1))) * θ := by
      have hgv := spatialNorm_spatialGradVec_le huT_cb.bounded
      have hnm := mul_le_mul_of_nonneg_left huT_m2 (Nat.cast_nonneg n)
      have hMg2_mul : (n : ℝ) * M_g2 ≤ ((n : ℝ) * M_g2) * θ :=
        le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg n) hMg2_nn) hθ1
      linarith
    have h0_nn := add_nonneg zero_le_one (spatialNorm_nonneg n T 0 (spatialGradVec uTilde))
    have hm1_nn := add_nonneg zero_le_one (spatialNorm_nonneg n T (m + 1) (spatialGradVec uTilde))
    have hpow := pow_le_pow_left₀ h0_nn
      (by linarith : 1 + spatialNorm n T 0 (spatialGradVec uTilde) ≤ 1 + R₁) (m + 1)
    have hpre_nn := mul_nonneg hC_cm1.le (mul_nonneg (Nat.cast_nonneg n) hM_H1_nn)
    dsimp only [C_b]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow hpre_nn) h1m hm1_nn
      (mul_nonneg hpre_nn (pow_nonneg (by linarith) _))).trans_eq (by ring)
  let f : Euc n → ℝ → ℝ := fun x t ↦ -smoothOp K θ R x t
  have hR_cb0 := hR_cb.mono (Nat.zero_le N)
  have hf_cb : HasContBoundedSpatialDerivs n T (m + 1) f :=
    ((HasContBoundedSpatialDerivs.of_smoothOp K hθ1 (m + 1) hR_cb0).const_smul (-1 : ℝ)).congr
      fun _ _ _ ↦ by simp only [f, neg_one_smul]
  have hf_neg : ∀ x t, t ∈ Set.Icc 0 T → f x t = (-1 : ℝ) • smoothOp K θ R x t :=
    fun _ _ _ ↦ by simp [f]
  have hf_m1 : spatialNorm n T (m + 1) f ≤ C_fm * θ * spatialNorm n T m R := by
    have hsm := hsm_f T θ hθ1 R (hR_high.bounded.mono (by omega : m ≤ N))
    simp only [spatialHolderNorm_zero_exp, Nat.cast_add, Nat.cast_one] at hsm
    rw [show ((m : ℝ) + 1 + 0 - (m : ℝ)) = 1 by ring, Real.rpow_one] at hsm
    rw [spatialNorm_congr hf_neg]
    exact ((spatialNorm_smul_le (-1 : ℝ) hsm.1.bounded).trans_eq (by norm_num)).trans hsm.2
  have hf_1_R1 : spatialNorm n T 1 f ≤ intK * spatialNorm n T 1 R := by
    have hsm := lemma_6_2_smoothing_same K (θ := θ) (by linarith) le_rfl zero_lt_one
      ((hasFiniteSpatialHolder_iff _).mpr ⟨hR_high.bounded.mono (by omega : 1 ≤ N),
        fun h0 ↦ absurd rfl h0⟩)
    simp only [spatialHolderNorm_zero_exp] at hsm; rw [spatialNorm_congr hf_neg]
    exact ((spatialNorm_smul_le (-1 : ℝ) hsm.1.bounded).trans_eq (by norm_num)).trans hsm.2
  have hR1_Rm : spatialNorm n T 1 R ≤ spatialNorm n T m R :=
    spatialNorm_mono (hR_high.bounded.mono (by omega : m ≤ N)) hm
  have hf_1_Rm := (hf_1_R1.trans (mul_le_mul_of_nonneg_left hR1_Rm hintK_nn))
  have hh_m1_all := hlin_m hε0 _hε1 (by rwa [Nat.max_eq_left (by omega)])
    (by rwa [Nat.max_eq_left (by omega)]) hb1_bd hh
  have hh_cb_m1 := hh_m1_all.1
  have hh_bd_m1 := hh_cb_m1.bounded
  have hh_norm_m1 : spatialNorm n T (m + 1) h ≤ C_h * θ * spatialNorm n T m R :=
    hh_m1_all.2.trans ((mul_le_mul_of_nonneg_left (add_le_add hf_m1
      (mul_le_mul hbm1_bd hf_1_Rm (spatialNorm_nonneg _ _ _ _) (by positivity))) hC_lm.le).trans_eq
      (by dsimp only [C_h]; ring))
  have hh_1_all := hlin_1 hε0 _hε1 (hb_cb.mono (by omega : 1 ≤ m + 1))
    (hf_cb.mono (by omega : 1 ≤ m + 1)) hb1_bd hh
  have hh_norm_1_R1 : spatialNorm n T 1 h ≤ C_h1 * spatialNorm n T 1 R :=
    hh_1_all.2.trans ((mul_le_mul_of_nonneg_left (add_le_add hf_1_R1
      (mul_le_mul hb1_bd hf_1_R1 (spatialNorm_nonneg _ _ _ _) hMb1_nn)) hC_l1.le).trans_eq
      (by dsimp only [C_h1]; ring))
  have hh_norm_1_Rm := hh_norm_1_R1.trans (mul_le_mul_of_nonneg_left hR1_Rm hCh1_nn)
  have hh_norm_1_const : spatialNorm n T 1 h ≤ C_h1 :=
    (hh_norm_1_R1.trans (mul_le_mul_of_nonneg_left hR1 hCh1_nn)).trans_eq (mul_one _)
  let term1 : Euc n → ℝ → ℝ := fun x t ↦ R x t - smoothOp K θ R x t
  let term2 : Euc n → ℝ → ℝ := fun x t ↦ inner ℝ
    (hamGradP H x (spatialGradVec u x t) - hamGradP H x (spatialGradVec uTilde x t))
    (spatialGradVec h x t)
  let term3 := viscousQuadRem H u h
  have hres_eq : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      residualExtension K θ H g u R h x t = (term1 x t + term2 x t) + term3 x t :=
    fun _ _ _ ↦ rfl
  have hres_agree : ∀ x : Euc n, ∀ t ∈ Set.Ioc 0 T,
      residualExtension K θ H g u R h x t =
        viscousResidual T ε H (fun y s ↦ u y s + h y s) x t := by
    intro x t ht
    have hsm_eq : ∀ s ∈ Set.Ioc 0 T,
        smoothOp K θ R x s = smoothOp K θ (viscousResidual T ε H u) x s := fun s hs ↦ by
      simp only [smoothOp_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [hR_eq _ s hs])
    have hh' : SolvesViscousLin n T ε
        (fun y s ↦ hamGradP H y (spatialGradVec uTilde y s))
        (fun y s ↦ -smoothOp K θ (viscousResidual T ε H u) y s) h :=
      ⟨hh.classical, hh.init_zero, fun y s hs ↦ by
        have hsm_y : smoothOp K θ R y s = smoothOp K θ (viscousResidual T ε H u) y s := by
          simp only [smoothOp_def]
          exact integral_congr_ae
            (Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [hR_eq _ s hs])
        simpa only [hsm_y] using hh.eq_pde y s hs⟩
    dsimp only [residualExtension]
    rw [hR_eq x t ht, hsm_eq t ht]
    exact (lemma_6_7_residual_identity hT K H g hu hh' ht).symm
  obtain ⟨ht1_bd, ht1_norm⟩ := haR T θ hθ1 R hR_high
  have hball_dr : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialGradVec uTilde x t + r • (spatialGradVec u x t - spatialGradVec uTilde x t)‖ ≤ R₁ :=
    fun r hr x t ht ↦ by
      rw [show spatialGradVec uTilde x t + r • (spatialGradVec u x t - spatialGradVec uTilde x t) =
        (1 - r) • spatialGradVec uTilde x t + r • spatialGradVec u x t by module]
      have h1 := norm_add_le ((1 - r) • spatialGradVec uTilde x t) (r • spatialGradVec u x t)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hr.2] : 0 ≤ 1 - r), abs_of_nonneg hr.1] at h1
      linarith [mul_le_mul_of_nonneg_left (hDuT_R1 x t ht) (by linarith [hr.2] : (0 : ℝ) ≤ 1 - r),
        mul_le_mul_of_nonneg_left (hDu_R1 x t ht) hr.1]
  obtain ⟨ht2_bd, ht2_norm⟩ := hdr T R₁ M_H1 hM_H1 (hu_high.bounded.mono (by omega : m + 1 ≤ N))
    (huT_cb.bounded.mono (Nat.le_succ _)) hh_bd_m1 hball_dr
  have hum_eq : (fun x t ↦ u x t - uTilde x t) =
      fun x t ↦ (u x t - g x) - smoothOp K θ (fun y s ↦ u y s - g y) x t :=
    funext fun _ ↦ funext fun _ ↦ by dsimp only [uTilde, smoothedIterate]; ring
  have hug_high : HasFiniteSpatialHolder n T N σ (fun y s ↦ u y s - g y) := hu_high.sub hg
  obtain ⟨_, haUm_le⟩ := haUm T θ hθ1 (fun y s ↦ u y s - g y) hug_high
  obtain ⟨_, haU1_le⟩ := haU1 T θ hθ1 (fun y s ↦ u y s - g y) hug_high
  rw [← hum_eq] at haUm_le haU1_le
  have haU1_theta : θ ^ ((1 : ℝ) - N - σ) * θ ≤ θ ^ ((m : ℝ) + 1 - N - σ) := by
    have hadd : θ ^ ((1 : ℝ) - N - σ) * θ = θ ^ (((1 : ℝ) - N - σ) + 1) := by
      rw [Real.rpow_add (by linarith : 0 < θ), Real.rpow_one]
    rw [hadd]
    exact Real.rpow_le_rpow_of_exponent_le hθ1
      (by have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; linarith)
  have hu_sub_m1 : spatialNorm n T (m + 1) (fun x t ↦ u x t - uTilde x t) ≤ M + M_uTilde :=
    (spatialNorm_sub_le (hu_high.bounded.mono (by omega))
      (huT_cb.bounded.mono (Nat.le_succ _))).trans (add_le_add hu_low huT_low)
  have hu_sub_1 : spatialNorm n T 1 (fun x t ↦ u x t - uTilde x t) ≤ M + M_uTilde :=
    (spatialNorm_mono ((hu_high.bounded.mono (by omega : m + 1 ≤ N)).sub
      (huT_cb.bounded.mono (Nat.le_succ _))) (by omega : 1 ≤ m + 1)).trans hu_sub_m1
  have huT_1 : spatialNorm n T 1 uTilde ≤ M_uTilde :=
    (spatialNorm_mono (huT_cb.bounded.mono (Nat.le_succ _)) (by omega : 1 ≤ m + 1)).trans huT_low
  have ht2_fin : spatialNorm n T m term2 ≤
      C_drift * θ ^ ((m : ℝ) + 1 - N - σ) *
        spatialHolderNorm n T N σ (fun y s ↦ u y s - g y) * spatialNorm n T m R := by
    refine ht2_norm.trans ?_
    rw [show (((m + 1 : ℕ) : ℝ) - N - σ) = (m : ℝ) + 1 - N - σ by
      simp only [Nat.cast_add, Nat.cast_one]] at haUm_le
    simp only [Nat.cast_one] at haU1_le
    have hp1 : spatialNorm n T (m + 1) (fun x t ↦ u x t - uTilde x t) * spatialNorm n T 1 h ≤
        C_aUm * C_h1 * (θ ^ ((m : ℝ) + 1 - N - σ) *
          spatialHolderNorm n T N σ (fun y s ↦ u y s - g y) * spatialNorm n T m R) :=
      (mul_le_mul haUm_le hh_norm_1_Rm (spatialNorm_nonneg _ _ _ _)
        (mul_nonneg (mul_nonneg hC_aUm.le (Real.rpow_nonneg (by linarith) _))
          (spatialHolderNorm_nonneg _ _ _ _ _))).trans_eq (by ring)
    have hmul_c := (mul_le_mul haU1_le hh_norm_m1 (spatialNorm_nonneg _ _ _ _)
      (mul_nonneg (mul_nonneg hC_aU1.le (Real.rpow_nonneg (by linarith) _))
        (spatialHolderNorm_nonneg _ _ _ _ _))).trans_eq (by ring :
        C_aU1 * θ ^ ((1 : ℝ) - N - σ) * spatialHolderNorm n T N σ (fun y s ↦ u y s - g y) *
          (C_h * θ * spatialNorm n T m R) =
        C_aU1 * C_h * ((θ ^ ((1 : ℝ) - N - σ) * θ) *
          spatialHolderNorm n T N σ (fun y s ↦ u y s - g y) * spatialNorm n T m R))
    have hp2 : spatialNorm n T 1 (fun x t ↦ u x t - uTilde x t) * spatialNorm n T (m + 1) h ≤
        C_aU1 * C_h * (θ ^ ((m : ℝ) + 1 - N - σ) *
          spatialHolderNorm n T N σ (fun y s ↦ u y s - g y) * spatialNorm n T m R) :=
      hmul_c.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right haU1_theta (spatialHolderNorm_nonneg _ _ _ _ _))
        (spatialNorm_nonneg _ _ _ _)) (mul_nonneg hC_aU1.le hCh_nn))
    have h0sub_nn := one_add_two_nn (spatialNorm_nonneg n T 1 uTilde)
      (spatialNorm_nonneg n T 1 (fun x t ↦ u x t - uTilde x t))
    have hm1sub_nn := one_add_two_nn (spatialNorm_nonneg n T (m + 1) uTilde)
      (spatialNorm_nonneg n T (m + 1) (fun x t ↦ u x t - uTilde x t))
    have hpref_nn := mul_nonneg hC_dr.le hM_H1_nn
    have hprod_sum_nn := add_nonneg
      (mul_nonneg (spatialNorm_nonneg n T (m + 1) (fun x t ↦ u x t - uTilde x t))
        (spatialNorm_nonneg n T 1 h))
      (mul_nonneg (spatialNorm_nonneg n T 1 (fun x t ↦ u x t - uTilde x t))
        (spatialNorm_nonneg n T (m + 1) h))
    have hfac1 := pow_le_pow_left₀ h0sub_nn (add_le_add (add_le_add_right huT_1 1) hu_sub_1) m
    have hfac2 := add_le_add (add_le_add_right huT_low 1) hu_sub_m1
    have hfac3 := (add_le_add hp1 hp2).trans_eq (by ring :
      C_aUm * C_h1 * (θ ^ ((m : ℝ) + 1 - N - σ) *
          spatialHolderNorm n T N σ (fun y s ↦ u y s - g y) * spatialNorm n T m R) +
        C_aU1 * C_h * (θ ^ ((m : ℝ) + 1 - N - σ) *
          spatialHolderNorm n T N σ (fun y s ↦ u y s - g y) * spatialNorm n T m R) =
      (C_aUm * C_h1 + C_aU1 * C_h) * (θ ^ ((m : ℝ) + 1 - N - σ) *
          spatialHolderNorm n T N σ (fun y s ↦ u y s - g y) * spatialNorm n T m R))
    have h12 := mul_le_mul (mul_le_mul_of_nonneg_left hfac1 hpref_nn) hfac2 hm1sub_nn
      (mul_nonneg hpref_nn (pow_nonneg (by linarith : 0 ≤ 1 + M_uTilde + (M + M_uTilde)) m))
    exact (mul_le_mul h12 hfac3 hprod_sum_nn (mul_nonneg (mul_nonneg hpref_nn
      (pow_nonneg (by linarith : 0 ≤ 1 + M_uTilde + (M + M_uTilde)) m))
      (by linarith : 0 ≤ 1 + M_uTilde + (M + M_uTilde)))).trans_eq
      (by dsimp only [C_drift]; ring)
  have hball_qr : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialGradVec u x t + r • spatialGradVec h x t‖ ≤ R₂ := fun r hr x t ht ↦ by
    have hdu : ‖spatialGradVec u x t‖ ≤ (n : ℝ) * M :=
      ((norm_le_spatialNorm (hu_high.bounded.mono (by omega : 1 ≤ N)).spatialGradVec x ht).trans
        (spatialNorm_spatialGradVec_le (hu_high.bounded.mono (by omega : 1 ≤ N)))).trans
        (mul_le_mul_of_nonneg_left ((spatialNorm_mono (hu_high.bounded.mono (by omega))
          (by omega : 1 ≤ m + 1)).trans hu_low) (Nat.cast_nonneg n))
    have hdh : ‖spatialGradVec h x t‖ ≤ (n : ℝ) * C_h1 :=
      ((norm_le_spatialNorm (hh_bd_m1.mono (by omega : 1 ≤ m + 1)).spatialGradVec x ht).trans
        (spatialNorm_spatialGradVec_le (hh_bd_m1.mono (by omega : 1 ≤ m + 1)))).trans
        (mul_le_mul_of_nonneg_left hh_norm_1_const (Nat.cast_nonneg n))
    have hr_le : |r| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
    have hsum : ‖spatialGradVec u x t + r • spatialGradVec h x t‖ ≤
        ‖spatialGradVec u x t‖ + |r| * ‖spatialGradVec h x t‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using
        norm_add_le (spatialGradVec u x t) (r • spatialGradVec h x t)
    have hsc := add_le_add hdu (mul_le_mul hr_le hdh (norm_nonneg _) zero_le_one)
    dsimp only [R₂]; linarith
  obtain ⟨ht3_bd, ht3_norm⟩ := hqr T R₂ M_H2 hM_H2
    (hu_high.bounded.mono (by omega : m + 1 ≤ N)) hh_bd_m1 hball_qr
  have hu_1_M : spatialNorm n T 1 u ≤ M :=
    (spatialNorm_mono (hu_high.bounded.mono (by omega)) (by omega : 1 ≤ m + 1)).trans hu_low
  have ht3_fin : spatialNorm n T m term3 ≤ C_quad * θ * (spatialNorm n T m R) ^ 2 := by
    refine ht3_norm.trans ?_
    have hsq1 : (spatialNorm n T 1 h) ^ 2 ≤ C_h1 ^ 2 * (spatialNorm n T m R) ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (spatialNorm_nonneg _ _ _ _) hh_norm_1_Rm 2
    have hsq2 : (spatialNorm n T 1 h) ^ 2 ≤ C_h1 ^ 2 * spatialNorm n T m R :=
      ((sq (spatialNorm n T 1 h) ▸ mul_le_mul hh_norm_1_R1 hh_norm_1_const
        (spatialNorm_nonneg _ _ _ _) (mul_nonneg hCh1_nn (spatialNorm_nonneg _ _ _ _))).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_left hR1_Rm (sq_nonneg _))
    have halg_sq : ∀ p q r x : ℝ, p * q * x * (r * x) = p * r * (q * x ^ 2) :=
      fun _ _ _ _ ↦ by ring
    have ha1 := (mul_le_mul (add_le_add_right hu_low 1) hsq1 (sq_nonneg _) (by linarith)).trans
      ((le_of_eq (mul_assoc (1 + M) (C_h1 ^ 2) _).symm).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hθ1)
          (mul_nonneg (by linarith : 0 ≤ 1 + M) (sq_nonneg C_h1))))
    have ha2 := (mul_le_mul hh_norm_m1 hsq2 (sq_nonneg _)
      (mul_nonneg (mul_nonneg hCh_nn (by linarith)) (spatialNorm_nonneg _ _ _ _))).trans_eq
      (halg_sq C_h θ (C_h1 ^ 2) (spatialNorm n T m R))
    have hp3 := (mul_le_mul hh_norm_m1 hh_norm_1_Rm (spatialNorm_nonneg _ _ _ _)
      (mul_nonneg (mul_nonneg hCh_nn (by linarith)) (spatialNorm_nonneg _ _ _ _))).trans_eq
      (halg_sq C_h θ C_h1 (spatialNorm n T m R))
    have h01_uh := one_add_two_nn (spatialNorm_nonneg n T 1 u) (spatialNorm_nonneg n T 1 h)
    have hp1 := pow_le_pow_left₀ h01_uh (add_le_add (add_le_add_right hu_1_M 1) hh_norm_1_const) m
    have hm1_uh := one_add_two_nn (spatialNorm_nonneg n T (m + 1) u)
      (spatialNorm_nonneg n T (m + 1) h)
    have hdist := ((add_mul (1 + spatialNorm n T (m + 1) u) (spatialNorm n T (m + 1) h)
        ((spatialNorm n T 1 h) ^ 2)).le.trans (add_le_add ha1 ha2)).trans_eq
      (add_mul ((1 + M) * C_h1 ^ 2) (C_h * C_h1 ^ 2) _).symm
    have hprod := add_le_add (mul_le_mul hp1 hdist (mul_nonneg hm1_uh (sq_nonneg _))
      (pow_nonneg (add_nonneg (add_nonneg zero_le_one hM) hCh1_nn) m)) hp3
    rw [← mul_assoc ((1 + spatialNorm n T 1 u + spatialNorm n T 1 h) ^ m)] at hprod
    refine (mul_le_mul_of_nonneg_left hprod (mul_nonneg hC_qr.le hM_H2_nn)).trans_eq ?_
    dsimp only [C_quad]; ring
  have hres_bd : HasBoundedSpatialDerivs n T m (residualExtension K θ H g u R h) :=
    ((ht1_bd.add ht2_bd).add ht3_bd).congr fun x t ht ↦ (hres_eq x t ht).symm
  have hres_norm : spatialNorm n T m (residualExtension K θ H g u R h) ≤
      C_tot * θ ^ ((m : ℝ) - N - σ) * spatialHolderNorm n T N σ R +
        C_tot * θ ^ ((m : ℝ) + 1 - N - σ) *
          spatialHolderNorm n T N σ (fun y s ↦ u y s - g y) * spatialNorm n T m R +
        C_tot * θ * (spatialNorm n T m R) ^ 2 := by
    rw [spatialNorm_congr hres_eq]
    refine ((spatialNorm_add_le (ht1_bd.add ht2_bd) ht3_bd).trans
      (add_le_add_left (spatialNorm_add_le ht1_bd ht2_bd) _)).trans ?_
    have hCaR : C_aR ≤ C_tot :=
      (le_max_of_le_right (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
    have hCdr : C_drift ≤ C_tot :=
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))).trans
        (le_add_of_nonneg_right zero_le_one)
    have hCqu : C_quad ≤ C_tot :=
      (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))).trans
        (le_add_of_nonneg_right zero_le_one)
    have hθ_nn : 0 ≤ θ := zero_le_one.trans hθ1
    have h1 := ht1_norm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      hCaR (Real.rpow_nonneg hθ_nn _)) (spatialHolderNorm_nonneg _ _ _ _ _))
    have h2 := ht2_fin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCdr (Real.rpow_nonneg hθ_nn _))
      (spatialHolderNorm_nonneg _ _ _ _ _)) (spatialNorm_nonneg _ _ _ _))
    have h3 := ht3_fin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      hCqu hθ_nn) (sq_nonneg _))
    exact add_le_add (add_le_add h1 h2) h3
  have hCh_le : C_h ≤ C_tot :=
    (le_max_of_le_left (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
  have hCh1_le : C_h1 ≤ C_tot :=
    (le_max_of_le_left (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨hh_cb_m1, hh_norm_m1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      hCh_le (zero_le_one.trans hθ1)) (spatialNorm_nonneg _ _ _ _)),
    hh_norm_1_Rm.trans (mul_le_mul_of_nonneg_right hCh1_le (spatialNorm_nonneg _ _ _ _)),
    hres_agree, hres_bd, hres_norm⟩

end

end

end Papers.arxiv_2611_15678
