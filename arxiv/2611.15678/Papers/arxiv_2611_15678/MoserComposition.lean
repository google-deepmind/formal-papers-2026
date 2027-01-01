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

public import Papers.arxiv_2611_15678.SpatialTame

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Moser Composition Estimates in Spatial Hölder Spaces

This module formalizes joint spatial-argument mixed partial derivatives `jointPartial F α β`
and proves the tame Moser composition estimate (`spatialHolderNorm_comp_le`) for smooth maps
`F : Euc n → Euc m → E` composed with `u : Euc n → ℝ → Euc m` taking values in a closed ball.
-/

namespace Papers.arxiv_2611_15678

public section

/-! ### Joint partial derivatives and ball bounds -/

/-- Mixed partial derivative `D_x^α D_p^β F(x, p)` of a function `F : Euc n → Euc m → E`. -/
@[expose] noncomputable def jointPartial {n m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Euc n → Euc m → E) (α : MultiIndex n) (β : MultiIndex m)
    (x : Euc n) (p : Euc m) : E :=
  α.partialDerivAlpha (fun y ↦ β.partialDerivAlpha (fun q ↦ F y q) p) x

lemma jointPartial_def {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Euc n → Euc m → E) (α : MultiIndex n) (β : MultiIndex m)
    (x : Euc n) (p : Euc m) :
    jointPartial F α β x p =
      α.partialDerivAlpha (fun y ↦ β.partialDerivAlpha (fun q ↦ F y q) p) x :=
  rfl

/-- `F : Euc n → Euc m → E` has `C^s` joint regularity and uniform bound `M ≥ 0` on all
mixed partials `D_x^α D_p^β F(x, p)` of total order `|α| + |β| ≤ s` for `‖p‖ ≤ R`. -/
def HasBoundedJointDerivsOnBall (n m s : ℕ) (R M : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Euc n → Euc m → E) : Prop :=
  0 ≤ M ∧
    ContDiff ℝ (s : ℕ) (Function.uncurry F) ∧
      ∀ (α : MultiIndex n) (β : MultiIndex m), α.degree + β.degree ≤ s →
        ∀ (x : Euc n) (p : Euc m), ‖p‖ ≤ R → ‖jointPartial F α β x p‖ ≤ M

lemma hasBoundedJointDerivsOnBall_iff (n m s : ℕ) (R M : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Euc n → Euc m → E) :
    HasBoundedJointDerivsOnBall n m s R M F ↔
      0 ≤ M ∧
        ContDiff ℝ (s : ℕ) (Function.uncurry F) ∧
          ∀ (α : MultiIndex n) (β : MultiIndex m), α.degree + β.degree ≤ s →
            ∀ (x : Euc n) (p : Euc m), ‖p‖ ≤ R → ‖jointPartial F α β x p‖ ≤ M :=
  Iff.rfl

lemma HasBoundedJointDerivsOnBall.mono {n m s₁ s₂ : ℕ} {R M : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Euc n → Euc m → E}
    (hF : HasBoundedJointDerivsOnBall n m s₂ R M F) (hs : s₁ ≤ s₂) :
    HasBoundedJointDerivsOnBall n m s₁ R M F := by
  rw [hasBoundedJointDerivsOnBall_iff] at hF ⊢
  refine ⟨hF.1, hF.2.1.of_le (Nat.cast_le.mpr (by omega)), fun α β hdeg x p hp ↦ ?_⟩
  exact hF.2.2 α β (hdeg.trans hs) x p hp

/-! ### Gradient norm from coordinate partials and smoothness of mixed partials -/

lemma norm_fderiv_le_of_partialDeriv_le {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Euc k → E} {x : Euc k} {M : ℝ}
    (hM : 0 ≤ M) (hp : ∀ i : Fin k, ‖PaperLib.Analysis.PDE.partialDeriv i g x‖ ≤ M) :
    ‖fderiv ℝ g x‖ ≤ (k : ℝ) * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg k) hM) fun v ↦ ?_
  have heval : (fderiv ℝ g x) v =
      ∑ i : Fin k, v.ofLp i • PaperLib.Analysis.PDE.partialDeriv i g x := by
    conv_lhs => rw [euc_eq_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, PaperLib.Analysis.PDE.partialDeriv_def]
  rw [heval]
  calc
    ‖∑ i : Fin k, v.ofLp i • PaperLib.Analysis.PDE.partialDeriv i g x‖
      ≤ ∑ i : Fin k, ‖v.ofLp i • PaperLib.Analysis.PDE.partialDeriv i g x‖ := norm_sum_le _ _
    _ = ∑ i : Fin k, ‖v.ofLp i‖ * ‖PaperLib.Analysis.PDE.partialDeriv i g x‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ norm_smul _ _
    _ ≤ ∑ _i : Fin k, ‖v‖ * M :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul (PiLp.norm_apply_le v i) (hp i) (norm_nonneg _) (norm_nonneg v)
    _ = (k : ℝ) * M * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring

private lemma partialDeriv_x_eq_fderiv {n m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Euc n → Euc m → E}
    (hF : ContDiff ℝ (1 : ℕ) (Function.uncurry F)) (i : Fin n) (x : Euc n) (p : Euc m) :
    PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ F y p) x =
      (fderiv ℝ (Function.uncurry F) (x, p)) (EuclideanSpace.single i 1, (0 : Euc m)) := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry F) (x, p) :=
    (hF.differentiable one_ne_zero).differentiableAt
  have hpair : HasFDerivAt (fun y : Euc n ↦ (y, p))
      ((ContinuousLinearMap.id ℝ (Euc n)).prod (0 : Euc n →L[ℝ] Euc m)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)
  have hcomp0 := hdiff.hasFDerivAt.comp x hpair
  have hcomp : HasFDerivAt (fun y ↦ F y p)
      ((fderiv ℝ (Function.uncurry F) (x, p)).comp
        ((ContinuousLinearMap.id ℝ (Euc n)).prod (0 : Euc n →L[ℝ] Euc m))) x := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using hcomp0
  rw [PaperLib.Analysis.PDE.partialDeriv_def]
  dsimp only
  rw [hcomp.fderiv]
  rfl

private lemma partialDeriv_p_eq_fderiv {n m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Euc n → Euc m → E}
    (hF : ContDiff ℝ (1 : ℕ) (Function.uncurry F)) (j : Fin m) (x : Euc n) (p : Euc m) :
    PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ F x q) p =
      (fderiv ℝ (Function.uncurry F) (x, p)) ((0 : Euc n), EuclideanSpace.single j 1) := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry F) (x, p) :=
    (hF.differentiable one_ne_zero).differentiableAt
  have hpair : HasFDerivAt (fun q : Euc m ↦ (x, q))
      ((0 : Euc m →L[ℝ] Euc n).prod (ContinuousLinearMap.id ℝ (Euc m))) p :=
    (hasFDerivAt_const x p).prodMk (hasFDerivAt_id p)
  have hcomp : HasFDerivAt (fun q ↦ F x q)
      ((fderiv ℝ (Function.uncurry F) (x, p)).comp
        ((0 : Euc m →L[ℝ] Euc n).prod (ContinuousLinearMap.id ℝ (Euc m)))) p :=
    hdiff.hasFDerivAt (f := Function.uncurry F) |>.comp p hpair
  rw [PaperLib.Analysis.PDE.partialDeriv_def]
  dsimp only
  rw [hcomp.fderiv]
  rfl

lemma contDiff_partial_prod_x {n m r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Euc n → Euc m → E}
    (hF : ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry F)) (i : Fin n) :
    ContDiff ℝ (r : ℕ)
      (Function.uncurry fun x p ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ F y p) x) := by
  have hF1 : ContDiff ℝ (1 : ℕ) (Function.uncurry F) :=
    hF.of_le (Nat.cast_le.mpr (Nat.le_add_left 1 r))
  have hfun :
      Function.uncurry (fun x p ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ F y p) x) =
        fun z : Euc n × Euc m ↦
          (fderiv ℝ (Function.uncurry F) z) (EuclideanSpace.single i 1, (0 : Euc m)) := by
    ext z
    exact partialDeriv_x_eq_fderiv hF1 i z.1 z.2
  rw [hfun]
  have hfderiv : ContDiff ℝ (r : ℕ) (fderiv ℝ (Function.uncurry F)) :=
    hF.fderiv_right (by norm_cast)
  exact hfderiv.clm_apply contDiff_const

lemma contDiff_partial_prod_p {n m r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Euc n → Euc m → E}
    (hF : ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry F)) (j : Fin m) :
    ContDiff ℝ (r : ℕ)
      (Function.uncurry fun x p ↦ PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ F x q) p) := by
  have hF1 : ContDiff ℝ (1 : ℕ) (Function.uncurry F) :=
    hF.of_le (Nat.cast_le.mpr (Nat.le_add_left 1 r))
  have hfun :
      Function.uncurry (fun x p ↦ PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ F x q) p) =
        fun z : Euc n × Euc m ↦
          (fderiv ℝ (Function.uncurry F) z) ((0 : Euc n), EuclideanSpace.single j 1) := by
    ext z
    exact partialDeriv_p_eq_fderiv hF1 j z.1 z.2
  rw [hfun]
  have hfderiv : ContDiff ℝ (r : ℕ) (fderiv ℝ (Function.uncurry F)) :=
    hF.fderiv_right (by norm_cast)
  exact hfderiv.clm_apply contDiff_const

private lemma multiIndex_decomp_pos {d : ℕ} {β : MultiIndex d} (hb : 1 ≤ β.degree) :
    ∃ (j : Fin d) (β' : MultiIndex d), β' + Pi.single j 1 = β ∧ β'.degree + 1 = β.degree := by
  rcases le_of_exists_pos hb with ⟨j, hj⟩
  refine ⟨j, β - Pi.single j 1, sub_single_add_single hj, ?_⟩
  have hle : Pi.single j 1 ≤ β := fun l ↦ by
    by_cases hl : l = j
    · subst hl; simpa using hj
    · simp [Pi.single_eq_of_ne hl]
  have hsub : MultiIndex.degree (β - Pi.single j 1) =
      β.degree - MultiIndex.degree (Pi.single j 1) :=
    degree_sub_of_le hle
  have hsing : MultiIndex.degree (Pi.single j 1) = 1 := by
    change ∑ l : Fin d, (Pi.single j 1 : Fin d → ℕ) l = 1
    simp
  omega

lemma contDiff_uncurry_p_beta {n m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (b : ℕ) (β : MultiIndex m), β.degree = b → ∀ {r : ℕ} {F : Euc n → Euc m → E},
      ContDiff ℝ ((r + b : ℕ) : WithTop ℕ∞) (Function.uncurry F) →
      ContDiff ℝ (r : ℕ)
        (Function.uncurry fun x p ↦ β.partialDerivAlpha (fun q ↦ F x q) p)
  | 0, β, hβ, r, F, hF => by
    have hβ0 : β = 0 := by
      ext j
      exact Nat.eq_zero_of_le_zero <|
        (Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hβ
    subst hβ0
    simpa [Function.uncurry] using hF
  | b + 1, β, hβ, r, F, hF => by
    rcases multiIndex_decomp_pos (by omega : 1 ≤ β.degree) with ⟨j, β', hadd, hdeg⟩
    have hβ' : β'.degree = b := by omega
    have hF' : ContDiff ℝ (((r + 1) + b : ℕ) : WithTop ℕ∞) (Function.uncurry F) := by
      have hnat : (r + 1) + b = r + (b + 1) := by omega
      rwa [hnat]
    have hG : ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
        (Function.uncurry fun x p ↦ β'.partialDerivAlpha (fun q ↦ F x q) p) :=
      contDiff_uncurry_p_beta b β' hβ' hF'
    have hGj : ContDiff ℝ (r : ℕ)
        (Function.uncurry fun x p ↦
          PaperLib.Analysis.PDE.partialDeriv j
            (fun q ↦ β'.partialDerivAlpha (fun q' ↦ F x q') q) p) :=
      contDiff_partial_prod_p hG j
    have hcongr :
        Function.uncurry (fun x p ↦ β.partialDerivAlpha (fun q ↦ F x q) p) =
          Function.uncurry (fun x p ↦
            PaperLib.Analysis.PDE.partialDeriv j
              (fun q ↦ β'.partialDerivAlpha (fun q' ↦ F x q') q) p) := by
      ext z
      have hcd_p : ContDiffAt ℝ ((β'.degree + 1 : ℕ) : WithTop ℕ∞) (fun q ↦ F z.1 q) z.2 := by
        have hcomp : ContDiff ℝ ((r + (b + 1) : ℕ) : WithTop ℕ∞) (fun q ↦ F z.1 q) :=
          hF.comp (contDiff_const.prodMk contDiff_id)
        exact (hcomp.of_le (Nat.cast_le.mpr (by omega))).contDiffAt
      change β.partialDerivAlpha (fun q ↦ F z.1 q) z.2 =
        PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ β'.partialDerivAlpha (fun q' ↦ F z.1 q') q)
          z.2
      rw [← hadd]
      exact MultiIndex.partialDerivAlpha_add_single β' j hcd_p
    simpa only [hcongr] using hGj

/-! ### Symmetry of mixed partials and commutation -/

lemma partialDeriv_prod_symm {n m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Euc n → Euc m → E}
    (hF : ContDiff ℝ (2 : ℕ) (Function.uncurry F))
    (i : Fin n) (j : Fin m) (x : Euc n) (p : Euc m) :
    PaperLib.Analysis.PDE.partialDeriv i
        (fun y ↦ PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ F y q) p) x =
      PaperLib.Analysis.PDE.partialDeriv j
        (fun q ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ F y q) x) p := by
  have hF1 : ContDiff ℝ (1 : ℕ) (Function.uncurry F) := hF.of_le (by norm_cast)
  have hF' : ContDiff ℝ (1 : ℕ) (fderiv ℝ (Function.uncurry F)) := hF.fderiv_right (by norm_cast)
  have hdiff' : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry F)) (x, p) :=
    (hF'.differentiable one_ne_zero).differentiableAt
  have hfun_x : (fun y ↦ PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ F y q) p) =
      fun y ↦ (fderiv ℝ (Function.uncurry F) (y, p)) ((0 : Euc n), EuclideanSpace.single j 1) := by
    ext y; exact partialDeriv_p_eq_fderiv hF1 j y p
  have hfun_p : (fun q ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ F y q) x) =
      fun q ↦ (fderiv ℝ (Function.uncurry F) (x, q)) (EuclideanSpace.single i 1, (0 : Euc m)) := by
    ext q; exact partialDeriv_x_eq_fderiv hF1 i x q
  let ex : Euc n × Euc m := (EuclideanSpace.single i 1, 0)
  let ep : Euc n × Euc m := (0, EuclideanSpace.single j 1)
  have hlhs : PaperLib.Analysis.PDE.partialDeriv i
      (fun y ↦ PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ F y q) p) x =
      ((fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, p)) ex) ep := by
    rw [hfun_x]
    have hcomp : HasFDerivAt
        (fun y ↦ (fderiv ℝ (Function.uncurry F) (y, p)) ep)
        (((ContinuousLinearMap.apply ℝ E ep).comp
            (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, p))).comp
          ((ContinuousLinearMap.id ℝ (Euc n)).prod (0 : Euc n →L[ℝ] Euc m))) x := by
      have h1 : HasFDerivAt (fun y : Euc n ↦ (y, p))
          ((ContinuousLinearMap.id ℝ (Euc n)).prod (0 : Euc n →L[ℝ] Euc m)) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)
      have h2 := hdiff'.hasFDerivAt.comp x h1
      exact (ContinuousLinearMap.apply ℝ E ep).hasFDerivAt.comp x h2
    rw [PaperLib.Analysis.PDE.partialDeriv_def]
    dsimp only
    rw [hcomp.fderiv]
    rfl
  have hrhs : PaperLib.Analysis.PDE.partialDeriv j
      (fun q ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ F y q) x) p =
      ((fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, p)) ep) ex := by
    rw [hfun_p]
    have hcomp : HasFDerivAt
        (fun q ↦ (fderiv ℝ (Function.uncurry F) (x, q)) ex)
        (((ContinuousLinearMap.apply ℝ E ex).comp
            (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, p))).comp
          ((0 : Euc m →L[ℝ] Euc n).prod (ContinuousLinearMap.id ℝ (Euc m)))) p := by
      have h1 : HasFDerivAt (fun q : Euc m ↦ (x, q))
          ((0 : Euc m →L[ℝ] Euc n).prod (ContinuousLinearMap.id ℝ (Euc m))) p :=
        (hasFDerivAt_const x p).prodMk (hasFDerivAt_id p)
      have h2 := hdiff'.hasFDerivAt.comp p h1
      exact (ContinuousLinearMap.apply ℝ E ex).hasFDerivAt.comp p h2
    rw [PaperLib.Analysis.PDE.partialDeriv_def]
    dsimp only
    rw [hcomp.fderiv]
    rfl
  rw [hlhs, hrhs]
  have hsymm : IsSymmSndFDerivAt ℝ (Function.uncurry F) (x, p) :=
    hF.contDiffAt.isSymmSndFDerivAt (by simp)
  exact hsymm.eq ex ep

lemma partialDeriv_x_beta_comm {n m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (b : ℕ) (β : MultiIndex m), β.degree = b → ∀ {F : Euc n → Euc m → E},
      ContDiff ℝ ((b + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry F) →
      ∀ (i : Fin n) (x : Euc n) (p : Euc m),
        β.partialDerivAlpha (fun q ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ F y q) x) p =
          PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ β.partialDerivAlpha (fun q ↦ F y q) p) x
  | 0, β, hβ, _F, _hF, _i, _x, _p => by
    have hβ0 : β = 0 := by
      ext j
      exact Nat.eq_zero_of_le_zero <|
        (Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hβ
    subst hβ0
    simp only [MultiIndex.partialDerivAlpha_zero]
  | b + 1, β, hβ, F, hF, i, x, p => by
    rcases multiIndex_decomp_pos (by omega : 1 ≤ β.degree) with ⟨j, β', hadd, hdeg⟩
    have hβ' : β'.degree = b := by omega
    have hF_x : ContDiff ℝ ((b + 1 : ℕ) : WithTop ℕ∞)
        (Function.uncurry fun y q ↦ PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ F z q) y) := by
      simpa only [add_assoc] using contDiff_partial_prod_x hF i
    have hcd_rhs : ContDiffAt ℝ ((β'.degree + 1 : ℕ) : WithTop ℕ∞)
        (fun q ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ F y q) x) p := by
      have hslice : ContDiff ℝ ((b + 1 : ℕ) : WithTop ℕ∞)
          (fun q ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ F y q) x) :=
        hF_x.comp (contDiff_const.prodMk contDiff_id)
      exact (hslice.of_le (Nat.cast_le.mpr (by omega))).contDiffAt
    have hlhs :
        β.partialDerivAlpha (fun q ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ F y q) x) p =
          PaperLib.Analysis.PDE.partialDeriv j
            (β'.partialDerivAlpha
              (fun q ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ F y q) x)) p := by
      rw [← hadd]
      exact MultiIndex.partialDerivAlpha_add_single β' j hcd_rhs
    have hIH : (β'.partialDerivAlpha
        (fun q ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ F y q) x)) =
        fun q ↦ PaperLib.Analysis.PDE.partialDeriv i
          (fun y ↦ β'.partialDerivAlpha (fun q' ↦ F y q') q) x := by
      ext q
      exact partialDeriv_x_beta_comm b β' hβ' (hF.of_le (Nat.cast_le.mpr (by omega))) i x q
    let G : Euc n → Euc m → E := fun y q ↦ β'.partialDerivAlpha (fun q' ↦ F y q') q
    have hG : ContDiff ℝ (2 : ℕ) (Function.uncurry G) := by
      have hFb : ContDiff ℝ ((2 + b : ℕ) : WithTop ℕ∞) (Function.uncurry F) := by
        have hnat : 2 + b = b + 1 + 1 := by omega
        rwa [hnat]
      exact contDiff_uncurry_p_beta b β' hβ' hFb
    have hsymm := partialDeriv_prod_symm hG i j x p
    have hG_rew : ∀ y : Euc n,
        PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ G y q) p =
          β.partialDerivAlpha (fun q ↦ F y q) p := fun y ↦ by
      have hslice : ContDiff ℝ ((b + 1 + 1 : ℕ) : WithTop ℕ∞) (fun q ↦ F y q) :=
        hF.comp (contDiff_const.prodMk contDiff_id)
      have hcd_q : ContDiffAt ℝ ((β'.degree + 1 : ℕ) : WithTop ℕ∞) (fun q ↦ F y q) p :=
        (hslice.of_le (Nat.cast_le.mpr (by omega))).contDiffAt
      rw [← hadd]
      exact (MultiIndex.partialDerivAlpha_add_single β' j hcd_q).symm
    rw [hlhs, hIH, ← hsymm]
    congr 1
    ext y
    exact hG_rew y

lemma hasBoundedJointDerivsOnBall_partial_x {n m s : ℕ} {R M : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Euc n → Euc m → E}
    (hF : HasBoundedJointDerivsOnBall n m (s + 1) R M F) (i : Fin n) :
    HasBoundedJointDerivsOnBall n m s R M
      (fun x p ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ F y p) x) := by
  rw [hasBoundedJointDerivsOnBall_iff] at hF ⊢
  refine ⟨hF.1, contDiff_partial_prod_x hF.2.1 i, fun α β hdeg x p hp ↦ ?_⟩
  let G : Euc n → Euc m → E := fun z q ↦ β.partialDerivAlpha (fun r ↦ F z r) q
  have hβcd : ContDiff ℝ ((β.degree + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry F) :=
    hF.2.1.of_le (Nat.cast_le.mpr (by omega))
  have hinner : (fun y ↦ β.partialDerivAlpha
      (fun q ↦ PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ F z q) y) p) =
      PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ β.partialDerivAlpha (fun q ↦ F y q) p) := by
    ext y
    exact partialDeriv_x_beta_comm β.degree β rfl hβcd i y p
  have hG : ContDiff ℝ ((α.degree + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry G) := by
    have hF' : ContDiff ℝ (((α.degree + 1) + β.degree : ℕ) : WithTop ℕ∞) (Function.uncurry F) :=
      hF.2.1.of_le (Nat.cast_le.mpr (by omega))
    exact contDiff_uncurry_p_beta β.degree β rfl hF'
  have hcd_y : ContDiffAt ℝ ((α.degree + 1 : ℕ) : WithTop ℕ∞)
      (fun y ↦ β.partialDerivAlpha (fun q ↦ F y q) p) x :=
    (hG.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have hrew :
      jointPartial (fun x p ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ F y p) x) α β x p =
        jointPartial F (α + Pi.single i 1) β x p := by
    rw [jointPartial_def, jointPartial_def, hinner]
    exact (MultiIndex.partialDerivAlpha_add_single_inner α i hcd_y).symm
  have hdeg_add : (α + Pi.single i 1).degree + β.degree ≤ s + 1 := by
    have hadd : (α + Pi.single i 1).degree = α.degree + 1 := by
      change ∑ l : Fin n, (α l + (Pi.single i 1 : Fin n → ℕ) l) = (∑ l : Fin n, α l) + 1
      simp [Finset.sum_add_distrib]
    omega
  rw [hrew]
  exact hF.2.2 (α + Pi.single i 1) β hdeg_add x p hp

lemma hasBoundedJointDerivsOnBall_partial_p {n m s : ℕ} {R M : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Euc n → Euc m → E}
    (hF : HasBoundedJointDerivsOnBall n m (s + 1) R M F) (j : Fin m) :
    HasBoundedJointDerivsOnBall n m s R M
      (fun x p ↦ PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ F x q) p) := by
  rw [hasBoundedJointDerivsOnBall_iff] at hF ⊢
  refine ⟨hF.1, contDiff_partial_prod_p hF.2.1 j, fun α β hdeg x p hp ↦ ?_⟩
  have hcd_q : ∀ y : Euc n, ContDiffAt ℝ ((β.degree + 1 : ℕ) : WithTop ℕ∞) (fun q ↦ F y q) p :=
    fun y ↦ ((hF.2.1.comp (contDiff_const.prodMk contDiff_id)).of_le
      (Nat.cast_le.mpr (by omega))).contDiffAt
  have hrew :
      jointPartial (fun x p ↦ PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ F x q) p) α β x p =
        jointPartial F α (β + Pi.single j 1) x p := by
    rw [jointPartial_def, jointPartial_def]
    congr 1
    ext y
    exact (MultiIndex.partialDerivAlpha_add_single_inner β j (hcd_q y)).symm
  have hdeg_add : α.degree + (β + Pi.single j 1).degree ≤ s + 1 := by
    have hadd : (β + Pi.single j 1).degree = β.degree + 1 := by
      change ∑ l : Fin m, (β l + (Pi.single j 1 : Fin m → ℕ) l) = (∑ l : Fin m, β l) + 1
      simp [Finset.sum_add_distrib]
    omega
  rw [hrew]
  exact hF.2.2 α (β + Pi.single j 1) hdeg_add x p hp

/-! ### Chain rule and Moser composition estimate -/

private lemma jointPartial_single_x {n m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Euc n → Euc m → E}
    (hF : ContDiff ℝ (1 : ℕ) (Function.uncurry F)) (i : Fin n) (x : Euc n) (p : Euc m) :
    jointPartial F (Pi.single i 1) 0 x p =
      PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ F y p) x := by
  rw [jointPartial_def]
  simp only [MultiIndex.partialDerivAlpha_zero]
  have hcdAt : ContDiffAt ℝ ((0 + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ F y p) x :=
    (hF.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have h0 := MultiIndex.partialDerivAlpha_add_single (0 : MultiIndex n) i
    (by simpa using hcdAt)
  have hfun0 : MultiIndex.partialDerivAlpha (0 : MultiIndex n) (fun y ↦ F y p) = fun y ↦ F y p :=
    funext fun y ↦ MultiIndex.partialDerivAlpha_zero _ y
  rw [zero_add, hfun0] at h0
  exact h0

private lemma jointPartial_single_p {n m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Euc n → Euc m → E}
    (hF : ContDiff ℝ (1 : ℕ) (Function.uncurry F)) (j : Fin m) (x : Euc n) (p : Euc m) :
    jointPartial F 0 (Pi.single j 1) x p =
      PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ F x q) p := by
  rw [jointPartial_def, MultiIndex.partialDerivAlpha_zero]
  have hcdAt : ContDiffAt ℝ ((0 + 1 : ℕ) : WithTop ℕ∞) (fun q ↦ F x q) p :=
    (hF.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have h0 := MultiIndex.partialDerivAlpha_add_single (0 : MultiIndex m) j
    (by simpa using hcdAt)
  have hfun0 : MultiIndex.partialDerivAlpha (0 : MultiIndex m) (fun q ↦ F x q) = fun q ↦ F x q :=
    funext fun q ↦ MultiIndex.partialDerivAlpha_zero _ q
  rw [zero_add, hfun0] at h0
  exact h0

lemma partialDeriv_comp {n m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Euc n → Euc m → E}
    (hF : ContDiff ℝ (1 : ℕ) (Function.uncurry F)) {u : Euc n → Euc m}
    (hu : ContDiff ℝ (1 : ℕ) u) (i : Fin n) (x : Euc n) :
    PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ F y (u y)) x =
      jointPartial F (Pi.single i 1) 0 x (u x) +
        ∑ j : Fin m,
          PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y).ofLp j) x •
            jointPartial F 0 (Pi.single j 1) x (u x) := by
  have hdiffF : DifferentiableAt ℝ (Function.uncurry F) (x, u x) :=
    (hF.differentiable one_ne_zero).differentiableAt
  have hdiffu : DifferentiableAt ℝ u x := (hu.differentiable one_ne_zero).differentiableAt
  have hpair := (hasFDerivAt_id x).prodMk hdiffu.hasFDerivAt
  have hcomp0 := hdiffF.hasFDerivAt.comp x hpair
  have hcomp : HasFDerivAt (fun y ↦ F y (u y))
      ((fderiv ℝ (Function.uncurry F) (x, u x)).comp
        ((ContinuousLinearMap.id ℝ (Euc n)).prod (fderiv ℝ u x))) x := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using hcomp0
  let ei : Euc n := EuclideanSpace.single i 1
  let du : Euc m := (fderiv ℝ u x) ei
  have hvec : (ei, du) =
      (ei, (0 : Euc m)) + ∑ j : Fin m, du.ofLp j • ((0 : Euc n), EuclideanSpace.single j 1) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        add_zero]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, zero_add]
      exact euc_eq_sum_single du
  have hjx : jointPartial F (Pi.single i 1) 0 x (u x) =
      (fderiv ℝ (Function.uncurry F) (x, u x)) (ei, (0 : Euc m)) := by
    rw [jointPartial_single_x hF i x (u x)]
    exact partialDeriv_x_eq_fderiv hF i x (u x)
  have hjp : ∀ j : Fin m, jointPartial F 0 (Pi.single j 1) x (u x) =
      (fderiv ℝ (Function.uncurry F) (x, u x)) ((0 : Euc n), EuclideanSpace.single j 1) := by
    intro j
    rw [jointPartial_single_p hF j x (u x)]
    exact partialDeriv_p_eq_fderiv hF j x (u x)
  have hcoord : ∀ j : Fin m, du.ofLp j =
      PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y).ofLp j) x := by
    intro j
    let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m ↦ ℝ) j
    have hcj : HasFDerivAt (fun y ↦ (u y).ofLp j) (L.comp (fderiv ℝ u x)) x := by
      change HasFDerivAt (fun y ↦ L (u y)) (L.comp (fderiv ℝ u x)) x
      exact L.hasFDerivAt.comp x hdiffu.hasFDerivAt
    rw [PaperLib.Analysis.PDE.partialDeriv_def]
    dsimp only
    rw [hcj.fderiv]
    rfl
  rw [PaperLib.Analysis.PDE.partialDeriv_def]
  dsimp only
  rw [hcomp.fderiv]
  change (fderiv ℝ (Function.uncurry F) (x, u x)) (ei, du) = _
  rw [hvec, map_add, map_sum, hjx]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, hjp j, hcoord j]

private lemma spatialHolderNorm_comp_le_zero (n m : ℕ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ (T R M : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : Euc n → Euc m → E) (u : Euc n → ℝ → Euc m),
      HasBoundedJointDerivsOnBall n m 1 R M F →
      HasFiniteSpatialHolder n T 0 σ u →
      (∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖u x t‖ ≤ R) →
      HasFiniteSpatialHolder n T 0 σ (fun x t ↦ F x (u x t)) ∧
        spatialHolderNorm n T 0 σ (fun x t ↦ F x (u x t)) ≤
          C * M * (1 + spatialHolderNorm n T 0 σ u) := by
  refine ⟨(1 : ℝ) + n + m, by positivity, fun T R M E _ _ F u hF hu hball ↦ ?_⟩
  have hM0 : 0 ≤ M := hF.1
  have hF1 : ContDiff ℝ (1 : ℕ) (Function.uncurry F) := by simpa using hF.2.1
  have hcd_w : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ ((0 : ℕ) : WithTop ℕ∞) (fun y ↦ F y (u y t)) := by
    intro t ht
    have hcu : Continuous (fun y ↦ u y t) :=
      (((hasBoundedSpatialDerivs_iff _).mp
        ((hasFiniteSpatialHolder_iff _).mp hu).1).1 t ht).continuous
    rw [Nat.cast_zero, contDiff_zero]
    exact hF1.continuous.comp (continuous_id.prodMk hcu)
  have hpt : ∀ α ∈ MultiIndex.degreeLeFinset n 0, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialPartial α (fun y τ ↦ F y (u y τ)) x t‖ ≤ M := fun α hα x t ht ↦ by
    rw [MultiIndex.mem_degreeLeFinset_iff] at hα
    have hα0 : α = 0 := by
      ext l
      exact Nat.eq_zero_of_le_zero <|
        (Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans_eq
          (Nat.le_zero.mp hα)
    subst hα0
    simpa only [spatialPartial_zero, jointPartial_def, MultiIndex.partialDerivAlpha_zero] using
      hF.2.2 0 0 (by simp) x (u x t) (hball x t ht)
  have hdiff_split : ∀ (x y : Euc n) {t : ℝ}, t ∈ Set.Icc 0 T →
      ‖F x (u x t) - F y (u y t)‖ ≤
        (n : ℝ) * M * ‖x - y‖ + (m : ℝ) * M * ‖u x t - u y t‖ := fun x y {t} ht ↦ by
    have h1 : ‖F x (u x t) - F y (u x t)‖ ≤ (n : ℝ) * M * ‖x - y‖ := by
      let g : Euc n → E := fun z ↦ F z (u x t)
      have hcd_g : ContDiff ℝ (1 : ℕ) g := hF1.comp (contDiff_id.prodMk contDiff_const)
      have hdiff_g : ∀ z ∈ (Set.univ : Set (Euc n)), DifferentiableAt ℝ g z :=
        fun z _ ↦ (hcd_g.differentiable one_ne_zero).differentiableAt
      have hfderiv_g : ∀ z ∈ (Set.univ : Set (Euc n)), ‖fderiv ℝ g z‖ ≤ (n : ℝ) * M := fun z _ ↦ by
        refine norm_fderiv_le_of_partialDeriv_le hM0 fun i ↦ ?_
        rw [← jointPartial_single_x hF1 i z (u x t)]
        have hsing : MultiIndex.degree (Pi.single i 1) + (0 : MultiIndex m).degree ≤ 1 := by
          have hs1 : MultiIndex.degree (Pi.single i 1) = 1 := by
            change ∑ l : Fin n, (Pi.single i 1 : Fin n → ℕ) l = 1
            simp
          simp [hs1]
        exact hF.2.2 (Pi.single i 1) 0 hsing z (u x t) (hball x t ht)
      exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff_g hfderiv_g convex_univ
        (Set.mem_univ y) (Set.mem_univ x)
    have h2 : ‖F y (u x t) - F y (u y t)‖ ≤ (m : ℝ) * M * ‖u x t - u y t‖ := by
      let h : Euc m → E := fun q ↦ F y q
      have hcd_h : ContDiff ℝ (1 : ℕ) h := hF1.comp (contDiff_const.prodMk contDiff_id)
      have hdiff_h : ∀ q ∈ Metric.closedBall (0 : Euc m) R, DifferentiableAt ℝ h q :=
        fun q _ ↦ (hcd_h.differentiable one_ne_zero).differentiableAt
      have hfderiv_h : ∀ q ∈ Metric.closedBall (0 : Euc m) R, ‖fderiv ℝ h q‖ ≤ (m : ℝ) * M :=
        fun q hq ↦ by
          refine norm_fderiv_le_of_partialDeriv_le hM0 fun j ↦ ?_
          rw [← jointPartial_single_p hF1 j y q]
          have hsing : (0 : MultiIndex n).degree + MultiIndex.degree (Pi.single j 1) ≤ 1 := by
            have hs1 : MultiIndex.degree (Pi.single j 1) = 1 := by
              change ∑ l : Fin m, (Pi.single j 1 : Fin m → ℕ) l = 1
              simp
            simp [hs1]
          exact hF.2.2 0 (Pi.single j 1) hsing y q (mem_closedBall_zero_iff.mp hq)
      exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff_h hfderiv_h
        (convex_closedBall (0 : Euc m) R)
        (mem_closedBall_zero_iff.mpr (hball y t ht))
        (mem_closedBall_zero_iff.mpr (hball x t ht))
    have htri : ‖F x (u x t) - F y (u y t)‖ ≤
        ‖F x (u x t) - F y (u x t)‖ + ‖F y (u x t) - F y (u y t)‖ := by
      calc
        ‖F x (u x t) - F y (u y t)‖
          = ‖(F x (u x t) - F y (u x t)) + (F y (u x t) - F y (u y t))‖ := by
            congr 1; abel
        _ ≤ _ := norm_add_le _ _
    exact htri.trans (add_le_add h1 h2)
  have hu0 : 0 ≤ spatialHolderNorm n T 0 σ u := spatialHolderNorm_nonneg _ _ _ _ _
  let M₀ : ℝ := M * (1 + spatialHolderNorm n T 0 σ u)
  let H₀ : ℝ := ((n : ℝ) + m) * M * (1 + spatialHolderNorm n T 0 σ u)
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg hM0 (by linarith)
  have hH₀_nn : 0 ≤ H₀ := mul_nonneg (mul_nonneg (by positivity) hM0) (by linarith)
  have hM_bound : ∀ α ∈ MultiIndex.degreeLeFinset n 0, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialPartial α (fun y τ ↦ F y (u y τ)) x t‖ ≤ M₀ := fun α hα x t ht ↦
    (hpt α hα x t ht).trans (le_mul_of_one_le_right hM0 (by linarith))
  have hH_bound : ∀ (hσpos : 0 < σ), ∀ α ∈ MultiIndex.degreeLeFinset n 0,
      ∀ x y : Euc n, ∀ t ∈ Set.Icc 0 T, x ≠ y → ‖x - y‖ ≤ 1 →
      ‖spatialPartial α (fun z τ ↦ F z (u z τ)) x t -
        spatialPartial α (fun z τ ↦ F z (u z τ)) y t‖ ≤ H₀ * ‖x - y‖ ^ σ :=
    fun hσpos α hα x y t ht hne hle ↦ by
      rw [MultiIndex.mem_degreeLeFinset_iff] at hα
      have hα0 : α = 0 := by
        ext l
        exact Nat.eq_zero_of_le_zero <|
          (Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans_eq
            (Nat.le_zero.mp hα)
      subst hα0
      simp only [spatialPartial_zero]
      have hpow : ‖x - y‖ ≤ ‖x - y‖ ^ σ := by
        have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle hσ1.le
      have hdu : ‖u x t - u y t‖ ≤ spatialHolderNorm n T 0 σ u * ‖x - y‖ ^ σ := by
        simpa only [spatialPartial_zero] using
          norm_partial_sub_le_of_pos hu hσpos (MultiIndex.zero_mem_degreeLeFinset n 0) ht hle
      calc
        ‖F x (u x t) - F y (u y t)‖
          ≤ (n : ℝ) * M * ‖x - y‖ + (m : ℝ) * M * ‖u x t - u y t‖ := hdiff_split x y ht
        _ ≤ (n : ℝ) * M * ‖x - y‖ ^ σ +
            (m : ℝ) * M * (spatialHolderNorm n T 0 σ u * ‖x - y‖ ^ σ) :=
          add_le_add (mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg n) hM0))
            (mul_le_mul_of_nonneg_left hdu (mul_nonneg (Nat.cast_nonneg m) hM0))
        _ = ((n : ℝ) * M + (m : ℝ) * M * spatialHolderNorm n T 0 σ u) * ‖x - y‖ ^ σ := by ring
        _ ≤ H₀ * ‖x - y‖ ^ σ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
          dsimp [H₀]
          nlinarith [show (0 : ℝ) ≤ (n : ℝ) * M by positivity,
            show (0 : ℝ) ≤ (m : ℝ) * M by positivity]
  have hfin : HasFiniteSpatialHolder n T 0 σ (fun x t ↦ F x (u x t)) := by
    rw [hasFiniteSpatialHolder_iff, hasBoundedSpatialDerivs_iff]
    refine ⟨⟨hcd_w, M, hpt⟩, fun hσ ↦ ⟨H₀, ?_⟩⟩
    exact hH_bound (lt_of_le_of_ne hσ0 (Ne.symm hσ))
  refine ⟨hfin, ?_⟩
  by_cases hσ : σ = 0
  · subst hσ
    rw [spatialHolderNorm_zero_exp]
    exact (spatialNorm_le hM₀_nn hM_bound).trans <| by
      dsimp [M₀]
      nlinarith [show (0 : ℝ) ≤ M * (1 + spatialHolderNorm n T 0 0 u) from hM₀_nn]
  · have hσpos : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm hσ)
    have hnorm := spatialHolderNorm_le hσ hM₀_nn hH₀_nn hM_bound (hH_bound hσpos)
    calc
      spatialHolderNorm n T 0 σ (fun x t ↦ F x (u x t)) ≤ M₀ + H₀ := hnorm
      _ = ((1 : ℝ) + n + m) * M * (1 + spatialHolderNorm n T 0 σ u) := by
        dsimp [M₀, H₀]; ring

private lemma spatialNorm_comp_le_zero (n m : ℕ) :
    ∃ C > 0, ∀ (T R M : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : Euc n → Euc m → E) (u : Euc n → ℝ → Euc m),
      HasBoundedJointDerivsOnBall n m 0 R M F →
      HasFiniteSpatialHolder n T 0 0 u →
      (∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖u x t‖ ≤ R) →
      HasFiniteSpatialHolder n T 0 0 (fun x t ↦ F x (u x t)) ∧
        spatialHolderNorm n T 0 0 (fun x t ↦ F x (u x t)) ≤
          C * M * (1 + spatialHolderNorm n T 0 0 u) := by
  refine ⟨(1 : ℝ) + n + m, by positivity, fun T R M E _ _ F u hF hu hball ↦ ?_⟩
  have hM0 : 0 ≤ M := hF.1
  have hF0 : Continuous (Function.uncurry F) := by
    have hcd : ContDiff ℝ (0 : ℕ) (Function.uncurry F) := hF.2.1
    rw [Nat.cast_zero, contDiff_zero] at hcd
    exact hcd
  have hcd_w : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ ((0 : ℕ) : WithTop ℕ∞) (fun y ↦ F y (u y t)) := by
    intro t ht
    have hcu : Continuous (fun y ↦ u y t) :=
      (((hasBoundedSpatialDerivs_iff _).mp
        ((hasFiniteSpatialHolder_iff _).mp hu).1).1 t ht).continuous
    rw [Nat.cast_zero, contDiff_zero]
    exact hF0.comp (continuous_id.prodMk hcu)
  have hpt : ∀ α ∈ MultiIndex.degreeLeFinset n 0, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialPartial α (fun y τ ↦ F y (u y τ)) x t‖ ≤ M := fun α hα x t ht ↦ by
    rw [MultiIndex.mem_degreeLeFinset_iff] at hα
    have hα0 : α = 0 := by
      ext l
      exact Nat.eq_zero_of_le_zero <|
        (Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans_eq
          (Nat.le_zero.mp hα)
    subst hα0
    simpa only [spatialPartial_zero, jointPartial_def, MultiIndex.partialDerivAlpha_zero] using
      hF.2.2 0 0 (by simp) x (u x t) (hball x t ht)
  have hfin : HasFiniteSpatialHolder n T 0 0 (fun x t ↦ F x (u x t)) := by
    rw [hasFiniteSpatialHolder_iff, hasBoundedSpatialDerivs_iff]
    exact ⟨⟨hcd_w, M, hpt⟩, fun h ↦ absurd rfl h⟩
  refine ⟨hfin, ?_⟩
  rw [spatialHolderNorm_zero_exp]
  refine (spatialNorm_le hM0 hpt).trans ?_
  have hu0 : 0 ≤ spatialHolderNorm n T 0 0 u := spatialHolderNorm_nonneg _ _ _ _ _
  have hC1 : (1 : ℝ) ≤ (1 : ℝ) + n + m := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  calc
    M = 1 * M * 1 := by ring
    _ ≤ ((1 : ℝ) + n + m) * M * (1 + spatialHolderNorm n T 0 0 u) := by
      gcongr; linarith

private lemma spatialHolderNorm_comp_le_zero_gen (n m k₀ : ℕ) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) (hk₀ : k₀ = 1 ∨ (k₀ = 0 ∧ σ = 0)) :
    ∃ C > 0, ∀ (T R M : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : Euc n → Euc m → E) (u : Euc n → ℝ → Euc m),
      HasBoundedJointDerivsOnBall n m k₀ R M F →
      HasFiniteSpatialHolder n T 0 σ u →
      (∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖u x t‖ ≤ R) →
      HasFiniteSpatialHolder n T 0 σ (fun x t ↦ F x (u x t)) ∧
        spatialHolderNorm n T 0 σ (fun x t ↦ F x (u x t)) ≤
          C * M * (1 + spatialHolderNorm n T 0 σ u) := by
  rcases hk₀ with rfl | ⟨rfl, rfl⟩
  · exact spatialHolderNorm_comp_le_zero n m hσ0 hσ1
  · exact spatialNorm_comp_le_zero n m

private lemma spatialHolderNorm_comp_le_aux (n m s k₀ : ℕ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hk₀ : k₀ = 1 ∨ (k₀ = 0 ∧ σ = 0)) :
    ∃ C > 0, ∀ (T R M : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : Euc n → Euc m → E) (u : Euc n → ℝ → Euc m),
      HasBoundedJointDerivsOnBall n m (s + k₀) R M F →
      HasFiniteSpatialHolder n T s σ u →
      (∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖u x t‖ ≤ R) →
      HasFiniteSpatialHolder n T s σ (fun x t ↦ F x (u x t)) ∧
        spatialHolderNorm n T s σ (fun x t ↦ F x (u x t)) ≤
          C * M * (1 + spatialHolderNorm n T 0 σ u) ^ s *
            (1 + spatialHolderNorm n T s σ u) := by
  induction s with
  | zero =>
    rcases spatialHolderNorm_comp_le_zero_gen n m k₀ hσ0 hσ1 hk₀ with ⟨C₀, hC₀, hcomp0⟩
    refine ⟨C₀, hC₀, fun T R M E _ _ F u hF hu hball ↦ ?_⟩
    have hF' : HasBoundedJointDerivsOnBall n m k₀ R M F := by simpa only [Nat.zero_add] using hF
    simpa only [pow_zero, mul_one] using hcomp0 T R M F u hF' hu hball
  | succ s ih =>
    rcases ih with ⟨Cs, hCs, hIH⟩
    rcases spatialHolderNorm_comp_le_zero_gen n m k₀ hσ0 hσ1 hk₀ with ⟨C₀, hC₀, hcomp0⟩
    rcases spatialHolderNorm_smul_le n s hσ0 hσ1 with ⟨Cprod, hCprod, hsmul⟩
    rcases spatialHolderNorm_le_interp_endpoints n 1 (s + 1) hσ0 hσ1 (by omega)
      (Nat.succ_pos s) with ⟨Ca, hCa, hIa⟩
    rcases spatialHolderNorm_le_interp_endpoints n s (s + 1) hσ0 hσ1 (Nat.le_succ s)
      (Nat.succ_pos s) with ⟨Cb, hCb, hIb⟩
    let Cterm : ℝ := Cprod * (2 * Cs * (1 + Ca * Cb) + 2 * C₀)
    let Cnext : ℝ := C₀ + (n : ℝ) * (Cs + (m : ℝ) * Cterm)
    have hCterm_pos : 0 < Cterm := by positivity
    have hCnext_pos : 0 < Cnext := by positivity
    refine ⟨Cnext, hCnext_pos, fun T R M E _ _ F u hF hu hball ↦ ?_⟩
    have hM0 : 0 ≤ M := hF.1
    have hu0_nn : 0 ≤ spatialHolderNorm n T 0 σ u := spatialHolderNorm_nonneg _ _ _ _ _
    have hus1_nn : 0 ≤ spatialHolderNorm n T (s + 1) σ u := spatialHolderNorm_nonneg _ _ _ _ _
    have h1u0_nn : 0 ≤ 1 + spatialHolderNorm n T 0 σ u := by linarith
    have h1us1_nn : 0 ≤ 1 + spatialHolderNorm n T (s + 1) σ u := by linarith
    have h1_le_pow : 1 ≤ (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) := one_le_pow₀ (by linarith)
    have h1_le_pows : 1 ≤ (1 + spatialHolderNorm n T 0 σ u) ^ s := one_le_pow₀ (by linarith)
    have hu_0_s1 : spatialHolderNorm n T 0 σ u ≤ spatialHolderNorm n T (s + 1) σ u :=
      spatialHolderNorm_mono hu (Nat.zero_le _)
    have hu_1_s1 : spatialHolderNorm n T 1 σ u ≤ spatialHolderNorm n T (s + 1) σ u :=
      spatialHolderNorm_mono hu (by omega)
    have hu_s_s1 : spatialHolderNorm n T s σ u ≤ spatialHolderNorm n T (s + 1) σ u :=
      spatialHolderNorm_mono hu (Nat.le_succ s)
    let w : Euc n → ℝ → E := fun x t ↦ F x (u x t)
    have hw0_all := hcomp0 T R M F u (hF.mono (by omega)) (hu.mono (Nat.zero_le _)) hball
    have hw0 : HasFiniteSpatialHolder n T 0 σ w := hw0_all.1
    have hw0_norm : spatialHolderNorm n T 0 σ w ≤
        C₀ * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
          (1 + spatialHolderNorm n T (s + 1) σ u) := by
      have h1 : spatialHolderNorm n T 0 σ w ≤ C₀ * M * (1 + spatialHolderNorm n T 0 σ u) :=
        hw0_all.2
      calc
        spatialHolderNorm n T 0 σ w ≤ C₀ * M * (1 + spatialHolderNorm n T 0 σ u) := h1
        _ = C₀ * M * (1 + spatialHolderNorm n T 0 σ u) * 1 := (mul_one _).symm
        _ ≤ C₀ * M * (1 + spatialHolderNorm n T 0 σ u) *
            ((1 + spatialHolderNorm n T 0 σ u) ^ s * (1 + spatialHolderNorm n T (s + 1) σ u)) :=
          mul_le_mul_of_nonneg_left
            (by nlinarith [pow_nonneg h1u0_nn s])
            (mul_nonneg (mul_nonneg hC₀.le hM0) h1u0_nn)
        _ = C₀ * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
            (1 + spatialHolderNorm n T (s + 1) σ u) := by
          rw [pow_succ]; ring
    have hF_succ : HasBoundedJointDerivsOnBall n m ((s + k₀) + 1) R M F := by
      have heq_deg : s + 1 + k₀ = s + k₀ + 1 := by omega
      simpa only [heq_deg] using hF
    have hcd_w : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ ((s + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ w y t) := by
      intro t ht
      have hcd_u : ContDiff ℝ ((s + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ u y t) :=
        ((hasBoundedSpatialDerivs_iff _).mp ((hasFiniteSpatialHolder_iff _).mp hu).1).1 t ht
      have hcd_F : ContDiff ℝ ((s + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry F) :=
        hF.2.1.of_le (Nat.cast_le.mpr (by omega))
      exact hcd_F.comp (contDiff_id.prodMk hcd_u)
    have hF1 : ContDiff ℝ (1 : ℕ) (Function.uncurry F) :=
      hF.2.1.of_le (Nat.cast_le.mpr (by omega))
    have hpair_prod :
        spatialHolderNorm n T 1 σ u * spatialHolderNorm n T s σ u ≤
          (Ca * Cb) * spatialHolderNorm n T 0 σ u * spatialHolderNorm n T (s + 1) σ u := by
      have ha := hIa T u hu
      have hb := hIb T u hu
      dsimp only at ha hb
      rw [Nat.cast_one] at ha
      have hθ0_a : 0 ≤ 1 - (1 : ℝ) / ((s + 1 : ℕ) : ℝ) := by
        have hpos : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
        have : (1 : ℝ) / ((s + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hpos (by positivity)
        linarith
      have hθ1_a : 0 ≤ (1 : ℝ) / ((s + 1 : ℕ) : ℝ) := by positivity
      have hθ0_b : 0 ≤ 1 - (s : ℝ) / ((s + 1 : ℕ) : ℝ) := by
        have hle : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ s
        have : (s : ℝ) / ((s + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hle (by positivity)
        linarith
      have hθ1_b : 0 ≤ (s : ℝ) / ((s + 1 : ℕ) : ℝ) := by positivity
      have hexp0 : (1 - (1 : ℝ) / ((s + 1 : ℕ) : ℝ)) + (1 - (s : ℝ) / ((s + 1 : ℕ) : ℝ)) = 1 := by
        have hs0 : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
        field_simp [hs0]
        push_cast
        ring
      have hexps1 : (1 : ℝ) / ((s + 1 : ℕ) : ℝ) + (s : ℝ) / ((s + 1 : ℕ) : ℝ) = 1 := by
        have hs0 : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
        field_simp [hs0]
        push_cast
        ring
      have hmul :
          spatialHolderNorm n T 1 σ u * spatialHolderNorm n T s σ u ≤
            (Ca * Cb) *
              ((spatialHolderNorm n T 0 σ u ^ (1 - (1 : ℝ) / ((s + 1 : ℕ) : ℝ)) *
                  spatialHolderNorm n T 0 σ u ^ (1 - (s : ℝ) / ((s + 1 : ℕ) : ℝ))) *
                (spatialHolderNorm n T (s + 1) σ u ^ ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) *
                  spatialHolderNorm n T (s + 1) σ u ^ ((s : ℝ) / ((s + 1 : ℕ) : ℝ)))) := by
        have ha_nn : 0 ≤ Ca * spatialHolderNorm n T 0 σ u ^ (1 - (1 : ℝ) / ((s + 1 : ℕ) : ℝ)) *
            spatialHolderNorm n T (s + 1) σ u ^ ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)) :=
          mul_nonneg (mul_nonneg hCa.le (Real.rpow_nonneg hu0_nn _)) (Real.rpow_nonneg hus1_nn _)
        calc
          spatialHolderNorm n T 1 σ u * spatialHolderNorm n T s σ u
            ≤ (Ca * spatialHolderNorm n T 0 σ u ^ (1 - (1 : ℝ) / ((s + 1 : ℕ) : ℝ)) *
                spatialHolderNorm n T (s + 1) σ u ^ ((1 : ℝ) / ((s + 1 : ℕ) : ℝ))) *
              (Cb * spatialHolderNorm n T 0 σ u ^ (1 - (s : ℝ) / ((s + 1 : ℕ) : ℝ)) *
                spatialHolderNorm n T (s + 1) σ u ^ ((s : ℝ) / ((s + 1 : ℕ) : ℝ))) := by
              exact mul_le_mul ha hb (spatialHolderNorm_nonneg _ _ _ _ _) ha_nn
          _ = (Ca * Cb) * _ := by ring
      rw [rpow_mul_rpow_eq_self hu0_nn hθ0_a hθ0_b hexp0,
        rpow_mul_rpow_eq_self hus1_nn hθ1_a hθ1_b hexps1] at hmul
      simpa only [mul_assoc] using hmul
    have hpartials : ∀ i : Fin n,
        HasFiniteSpatialHolder n T s σ
          (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x) ∧
          spatialHolderNorm n T s σ
            (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x) ≤
            (Cs + (m : ℝ) * Cterm) * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
              (1 + spatialHolderNorm n T (s + 1) σ u) := by
      intro i
      let G₁ : Euc n → Euc m → E := fun x p ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ F y p) x
      let G₂ : Fin m → Euc n → Euc m → E := fun j x p ↦
        PaperLib.Analysis.PDE.partialDeriv j (fun q ↦ F x q) p
      have hG₁_all := hIH T R M G₁ u (hasBoundedJointDerivsOnBall_partial_x hF_succ i)
        (hu.mono (Nat.le_succ s)) hball
      have hG₁_norm : spatialHolderNorm n T s σ (fun x t ↦ G₁ x (u x t)) ≤
          Cs * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
            (1 + spatialHolderNorm n T (s + 1) σ u) := by
        calc
          spatialHolderNorm n T s σ (fun x t ↦ G₁ x (u x t))
            ≤ Cs * M * (1 + spatialHolderNorm n T 0 σ u) ^ s *
                (1 + spatialHolderNorm n T s σ u) := hG₁_all.2
          _ ≤ Cs * M * ((1 + spatialHolderNorm n T 0 σ u) ^ s * (1 + spatialHolderNorm n T 0 σ u)) *
                (1 + spatialHolderNorm n T (s + 1) σ u) := by
              have hle1 :
                  (1 + spatialHolderNorm n T 0 σ u) ^ s * (1 + spatialHolderNorm n T s σ u) ≤
                  ((1 + spatialHolderNorm n T 0 σ u) ^ s * (1 + spatialHolderNorm n T 0 σ u)) *
                    (1 + spatialHolderNorm n T (s + 1) σ u) := by
                have h2 : 1 + spatialHolderNorm n T s σ u ≤
                    (1 + spatialHolderNorm n T 0 σ u) *
                      (1 + spatialHolderNorm n T (s + 1) σ u) := by
                  nlinarith
                calc
                  (1 + spatialHolderNorm n T 0 σ u) ^ s * (1 + spatialHolderNorm n T s σ u)
                    ≤ (1 + spatialHolderNorm n T 0 σ u) ^ s *
                        ((1 + spatialHolderNorm n T 0 σ u) *
                          (1 + spatialHolderNorm n T (s + 1) σ u)) :=
                      mul_le_mul_of_nonneg_left h2 (pow_nonneg h1u0_nn s)
                  _ = _ := by ring
              calc
                Cs * M * (1 + spatialHolderNorm n T 0 σ u) ^ s *
                    (1 + spatialHolderNorm n T s σ u)
                  = Cs * M * ((1 + spatialHolderNorm n T 0 σ u) ^ s *
                      (1 + spatialHolderNorm n T s σ u)) := by ring
                _ ≤ Cs * M * (((1 + spatialHolderNorm n T 0 σ u) ^ s *
                      (1 + spatialHolderNorm n T 0 σ u)) *
                        (1 + spatialHolderNorm n T (s + 1) σ u)) :=
                    mul_le_mul_of_nonneg_left hle1 (mul_nonneg hCs.le hM0)
                _ = _ := by ring
          _ = Cs * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
                (1 + spatialHolderNorm n T (s + 1) σ u) := by
              rw [pow_succ]
      let term : Fin m → Euc n → ℝ → E := fun j x t ↦
        PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y t).ofLp j) x • G₂ j x (u x t)
      have hterm_all : ∀ j : Fin m, HasFiniteSpatialHolder n T s σ (term j) ∧
          spatialHolderNorm n T s σ (term j) ≤
            Cterm * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
              (1 + spatialHolderNorm n T (s + 1) σ u) := by
        intro j
        have hF_pj := hasBoundedJointDerivsOnBall_partial_p hF_succ j
        have hG₂_s := hIH T R M (G₂ j) u hF_pj (hu.mono (Nat.le_succ s)) hball
        have hG₂_0 := hcomp0 T R M (G₂ j) u (hF_pj.mono (by omega)) (hu.mono (Nat.zero_le _)) hball
        have hdu_s : HasFiniteSpatialHolder n T s σ
            (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y t).ofLp j) x) :=
          hu.partial_coord i j
        refine ⟨HasFiniteSpatialHolder.bilinear
          (ContinuousLinearMap.lsmul ℝ ℝ (E := E)) hdu_s hG₂_s.1, ?_⟩
        have hbil := hsmul T hdu_s hG₂_s.1
        have hdu0_le : spatialHolderNorm n T 0 σ
            (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y t).ofLp j) x) ≤
            2 * spatialHolderNorm n T 1 σ u :=
          spatialHolderNorm_partial_coord_le hσ0 (hu.mono (by omega : 1 ≤ s + 1)) i j
        have hdus_le : spatialHolderNorm n T s σ
            (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y t).ofLp j) x) ≤
            2 * spatialHolderNorm n T (s + 1) σ u :=
          spatialHolderNorm_partial_coord_le hσ0 hu i j
        have hdu0_nn : 0 ≤ spatialHolderNorm n T 0 σ
            (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y t).ofLp j) x) :=
          spatialHolderNorm_nonneg _ _ _ _ _
        have hG₂0_nn : 0 ≤ spatialHolderNorm n T 0 σ (fun x t ↦ G₂ j x (u x t)) :=
          spatialHolderNorm_nonneg _ _ _ _ _
        have ht1 :
            spatialHolderNorm n T 0 σ
                (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y t).ofLp j) x) *
              spatialHolderNorm n T s σ (fun x t ↦ G₂ j x (u x t)) ≤
              (2 * Cs * (1 + Ca * Cb)) * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
                (1 + spatialHolderNorm n T (s + 1) σ u) := by
          have hmul1 :
              spatialHolderNorm n T 0 σ
                  (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y t).ofLp j) x) *
                spatialHolderNorm n T s σ (fun x t ↦ G₂ j x (u x t)) ≤
                (2 * spatialHolderNorm n T 1 σ u) *
                  (Cs * M * (1 + spatialHolderNorm n T 0 σ u) ^ s *
                    (1 + spatialHolderNorm n T s σ u)) :=
            mul_le_mul hdu0_le hG₂_s.2 (spatialHolderNorm_nonneg _ _ _ _ _)
              (mul_nonneg zero_le_two (spatialHolderNorm_nonneg _ _ _ _ _))
          have h1s_bound :
              spatialHolderNorm n T 1 σ u * (1 + spatialHolderNorm n T s σ u) ≤
                (1 + Ca * Cb) * (1 + spatialHolderNorm n T 0 σ u) *
                  (1 + spatialHolderNorm n T (s + 1) σ u) := by
            have hsum_le :
                spatialHolderNorm n T 1 σ u +
                  spatialHolderNorm n T 1 σ u * spatialHolderNorm n T s σ u ≤
                  (1 + Ca * Cb) * (1 + spatialHolderNorm n T 0 σ u) *
                    (1 + spatialHolderNorm n T (s + 1) σ u) := by
              have hu1_nn : 0 ≤ spatialHolderNorm n T 1 σ u := spatialHolderNorm_nonneg _ _ _ _ _
              have hterm1 : spatialHolderNorm n T 1 σ u ≤
                  (1 + spatialHolderNorm n T 0 σ u) * (1 + spatialHolderNorm n T (s + 1) σ u) := by
                nlinarith
              have hterm2 : Ca * Cb * spatialHolderNorm n T 0 σ u *
                  spatialHolderNorm n T (s + 1) σ u ≤
                  Ca * Cb * ((1 + spatialHolderNorm n T 0 σ u) *
                    (1 + spatialHolderNorm n T (s + 1) σ u)) := by
                rw [mul_assoc (Ca * Cb)]
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCa.le hCb.le)
                nlinarith
              linarith
            linarith
          calc
            spatialHolderNorm n T 0 σ
                (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y t).ofLp j) x) *
              spatialHolderNorm n T s σ (fun x t ↦ G₂ j x (u x t))
              ≤ 2 * Cs * M * (1 + spatialHolderNorm n T 0 σ u) ^ s *
                  (spatialHolderNorm n T 1 σ u * (1 + spatialHolderNorm n T s σ u)) := by
                  nlinarith
            _ ≤ 2 * Cs * M * (1 + spatialHolderNorm n T 0 σ u) ^ s *
                  ((1 + Ca * Cb) * (1 + spatialHolderNorm n T 0 σ u) *
                    (1 + spatialHolderNorm n T (s + 1) σ u)) :=
                  mul_le_mul_of_nonneg_left h1s_bound
                    (mul_nonneg (mul_nonneg (by positivity) hM0) (pow_nonneg h1u0_nn s))
            _ = (2 * Cs * (1 + Ca * Cb)) * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
                  (1 + spatialHolderNorm n T (s + 1) σ u) := by
                  rw [pow_succ]; ring
        have ht2 :
            spatialHolderNorm n T s σ
                (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y t).ofLp j) x) *
              spatialHolderNorm n T 0 σ (fun x t ↦ G₂ j x (u x t)) ≤
              (2 * C₀) * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
                (1 + spatialHolderNorm n T (s + 1) σ u) := by
          have hmul2 :
              spatialHolderNorm n T s σ
                  (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y t).ofLp j) x) *
                spatialHolderNorm n T 0 σ (fun x t ↦ G₂ j x (u x t)) ≤
                (2 * spatialHolderNorm n T (s + 1) σ u) *
                  (C₀ * M * (1 + spatialHolderNorm n T 0 σ u)) :=
            mul_le_mul hdus_le hG₂_0.2 hG₂0_nn (mul_nonneg zero_le_two hus1_nn)
          have hp1 : 1 + spatialHolderNorm n T 0 σ u ≤
              (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) := by
            calc
              1 + spatialHolderNorm n T 0 σ u
                = (1 + spatialHolderNorm n T 0 σ u) * 1 := (mul_one _).symm
              _ ≤ (1 + spatialHolderNorm n T 0 σ u) * (1 + spatialHolderNorm n T 0 σ u) ^ s :=
                  mul_le_mul_of_nonneg_left h1_le_pows h1u0_nn
              _ = (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) := (pow_succ' _ _).symm
          calc
            spatialHolderNorm n T s σ
                (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y t).ofLp j) x) *
              spatialHolderNorm n T 0 σ (fun x t ↦ G₂ j x (u x t))
              ≤ 2 * C₀ * M * (1 + spatialHolderNorm n T 0 σ u) *
                  (1 + spatialHolderNorm n T (s + 1) σ u) := by
                  nlinarith [mul_nonneg (mul_nonneg hC₀.le hM0) h1u0_nn]
            _ ≤ 2 * C₀ * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
                  (1 + spatialHolderNorm n T (s + 1) σ u) := by
                  refine mul_le_mul_of_nonneg_right ?_ h1us1_nn
                  exact mul_le_mul_of_nonneg_left hp1 (mul_nonneg (by norm_num; exact hC₀.le) hM0)
        calc
          spatialHolderNorm n T s σ (term j)
            ≤ Cprod * (2 * Cs * (1 + Ca * Cb) * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
                (1 + spatialHolderNorm n T (s + 1) σ u) +
                2 * C₀ * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
                (1 + spatialHolderNorm n T (s + 1) σ u)) :=
              hbil.trans (mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hCprod.le)
          _ = Cterm * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
              (1 + spatialHolderNorm n T (s + 1) σ u) := by
            dsimp [Cterm]; ring
      let rhs : Euc n → ℝ → E := fun x t ↦ G₁ x (u x t) + ∑ j : Fin m, term j x t
      have hrhs_fin : HasFiniteSpatialHolder n T s σ rhs :=
        hG₁_all.1.add (HasFiniteSpatialHolder.sum Finset.univ fun j _ ↦ (hterm_all j).1)
      have heq : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
          rhs x t = PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x := fun x t ht ↦ by
        have hcd_u : ContDiff ℝ (1 : ℕ) (fun y ↦ u y t) :=
          (((hasBoundedSpatialDerivs_iff _).mp
            ((hasFiniteSpatialHolder_iff _).mp hu).1).1 t ht).of_le
            (Nat.cast_le.mpr (by omega))
        dsimp only [rhs, G₁, term, G₂]
        rw [partialDeriv_comp hF1 hcd_u i x, jointPartial_single_x hF1 i x (u x t)]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [jointPartial_single_p hF1 j x (u x t)]
      refine ⟨hrhs_fin.congr heq, ?_⟩
      rw [← spatialHolderNorm_congr heq]
      have hsum_fin : ∀ j ∈ (Finset.univ : Finset (Fin m)),
          HasFiniteSpatialHolder n T s σ (term j) := fun j _ ↦ (hterm_all j).1
      have hadd := spatialHolderNorm_add_le hG₁_all.1
        (HasFiniteSpatialHolder.sum Finset.univ hsum_fin)
      have hsum_le : spatialHolderNorm n T s σ (fun x t ↦ ∑ j : Fin m, term j x t) ≤
          (m : ℝ) * Cterm * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
            (1 + spatialHolderNorm n T (s + 1) σ u) := by
        calc
          spatialHolderNorm n T s σ (fun x t ↦ ∑ j : Fin m, term j x t)
            ≤ ∑ j : Fin m, spatialHolderNorm n T s σ (term j) :=
              spatialHolderNorm_sum_le Finset.univ hsum_fin
          _ ≤ ∑ _j : Fin m, Cterm * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
                (1 + spatialHolderNorm n T (s + 1) σ u) :=
              Finset.sum_le_sum fun j _ ↦ (hterm_all j).2
          _ = (m : ℝ) * Cterm * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
                (1 + spatialHolderNorm n T (s + 1) σ u) := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              ring
      calc
        spatialHolderNorm n T s σ rhs
          ≤ spatialHolderNorm n T s σ (fun x t ↦ G₁ x (u x t)) +
              spatialHolderNorm n T s σ (fun x t ↦ ∑ j : Fin m, term j x t) := hadd
        _ ≤ Cs * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
              (1 + spatialHolderNorm n T (s + 1) σ u) +
              (m : ℝ) * Cterm * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
                (1 + spatialHolderNorm n T (s + 1) σ u) := add_le_add hG₁_norm hsum_le
        _ = (Cs + (m : ℝ) * Cterm) * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
              (1 + spatialHolderNorm n T (s + 1) σ u) := by ring
    have hw_fin : HasFiniteSpatialHolder n T (s + 1) σ w :=
      hasFiniteSpatialHolder_succ_of_partials hcd_w hw0 fun i ↦ (hpartials i).1
    refine ⟨hw_fin, ?_⟩
    calc
      spatialHolderNorm n T (s + 1) σ w
        ≤ spatialHolderNorm n T 0 σ w +
            ∑ i : Fin n, spatialHolderNorm n T s σ
              (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x) :=
          spatialHolderNorm_le_of_partials hw_fin
      _ ≤ C₀ * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
            (1 + spatialHolderNorm n T (s + 1) σ u) +
            ∑ _i : Fin n, (Cs + (m : ℝ) * Cterm) * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
              (1 + spatialHolderNorm n T (s + 1) σ u) :=
          add_le_add hw0_norm (Finset.sum_le_sum fun i _ ↦ (hpartials i).2)
      _ = Cnext * M * (1 + spatialHolderNorm n T 0 σ u) ^ (s + 1) *
            (1 + spatialHolderNorm n T (s + 1) σ u) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          dsimp [Cnext]
          ring

/-- Tame Moser composition estimate in spatial Hölder spaces `C^{s, σ}`: for `F` with
bounded joint derivatives through order `s + 1` on `ℝⁿ × B(0, R)` and `‖u‖_0 ≤ R`,
`|F(·, u)|_{s, σ} ≤ C * M * (1 + |u|_{0, σ})^s * (1 + |u|_{s, σ})`. -/
theorem spatialHolderNorm_comp_le (n m s : ℕ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ (T R M : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : Euc n → Euc m → E) (u : Euc n → ℝ → Euc m),
      HasBoundedJointDerivsOnBall n m (s + 1) R M F →
      HasFiniteSpatialHolder n T s σ u →
      (∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖u x t‖ ≤ R) →
      HasFiniteSpatialHolder n T s σ (fun x t ↦ F x (u x t)) ∧
        spatialHolderNorm n T s σ (fun x t ↦ F x (u x t)) ≤
          C * M * (1 + spatialHolderNorm n T 0 σ u) ^ s *
            (1 + spatialHolderNorm n T s σ u) :=
  spatialHolderNorm_comp_le_aux n m s 1 hσ0 hσ1 (Or.inl rfl)

/-- Sharp integer-order Moser composition estimate in `C^s`: for `F` with bounded joint
derivatives through order `s` on `ℝⁿ × B(0, R)` and `‖u‖_0 ≤ R`,
`|F(·, u)|_s ≤ C * M * (1 + |u|_0)^s * (1 + |u|_s)`. -/
theorem spatialNorm_comp_le (n m s : ℕ) :
    ∃ C > 0, ∀ (T R M : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : Euc n → Euc m → E) (u : Euc n → ℝ → Euc m),
      HasBoundedJointDerivsOnBall n m s R M F →
      HasBoundedSpatialDerivs n T s u →
      (∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ‖u x t‖ ≤ R) →
      HasBoundedSpatialDerivs n T s (fun x t ↦ F x (u x t)) ∧
        spatialNorm n T s (fun x t ↦ F x (u x t)) ≤
          C * M * (1 + spatialNorm n T 0 u) ^ s * (1 + spatialNorm n T s u) := by
  rcases spatialHolderNorm_comp_le_aux n m s 0 le_rfl zero_lt_one (Or.inr ⟨rfl, rfl⟩) with
    ⟨C, hC, haux⟩
  refine ⟨C, hC, fun T R M E _ _ F u hF hu hball ↦ ?_⟩
  have hF' : HasBoundedJointDerivsOnBall n m (s + 0) R M F := by simpa only [Nat.add_zero] using hF
  have hu' : HasFiniteSpatialHolder n T s 0 u :=
    (hasFiniteSpatialHolder_iff _).mpr ⟨hu, fun h ↦ absurd rfl h⟩
  obtain ⟨hfin, hnorm⟩ := haux T R M F u hF' hu' hball
  simp only [spatialHolderNorm_zero_exp] at hnorm
  exact ⟨((hasFiniteSpatialHolder_iff _).mp hfin).1, hnorm⟩

end

end Papers.arxiv_2611_15678
