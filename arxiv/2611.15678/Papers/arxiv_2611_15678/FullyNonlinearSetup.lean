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

public import PaperLib.Analysis.ParabolicCauchyRegularity.SchauderEstimate
public import Papers.arxiv_2611_15678.LocalQuadratic
public import Papers.arxiv_2611_15678.NewtonSetup
public import Papers.arxiv_2611_15678.SymmetricMatrix
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Section 5 Setup: Fully Nonlinear Equations, `AssumpFN`, and Newton Iteration

This file sets up Section 5 (`arXiv:2611.15678`, `GGKTZ_revised.tex:1134-1250`)
for uniformly parabolic
fully nonlinear PDEs `u_t + F(x, Du, D^2 u) = 0`:
- partial derivatives `gradPF`, `gradXF`, and `(p, X)` Hessian `hessJetF`;
- Assumption `AssumpFN` (`GGKTZ_revised.tex:1187-1208`);
- classical solutions `IsClassicalFNSol`;
- linearized Parabolic Hölder coefficients (`fnDiffCoeff`, `fnDriftCoeff`, `fnEllRhs`) and
  well-posedness of the Newton iteration (`fnNewtonStep`, `fnNewtonSeq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2611_15678

open Set Metric Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace ContinuousLinearMap
open scoped NNReal Real InnerProductSpace BigOperators BoundedContinuousFunction

section FullyNonlinearDefs

/-- Flatten `F : Euc n → Euc n → SymMat n → ℝ` onto `Euc n × Euc n × SymMat n`. -/
def fnFlat {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (q : Euc n × Euc n × SymMat n) : ℝ :=
  F q.1 q.2.1 q.2.2

@[simp]
lemma fnFlat_def {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (q : Euc n × Euc n × SymMat n) :
    fnFlat F q = F q.1 q.2.1 q.2.2 := by
  rw [fnFlat]

/-- Momentum gradient `D_p F(x, p, X) : Euc n`. -/
def gradPF {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (x p : Euc n) (X : SymMat n) : Euc n :=
  covectorToEucL n (fderiv ℝ (fun q ↦ F x q X) p)

/-- Matrix gradient `D_X F(x, p, X) : SymMat n` identified via Frobenius inner product:
`⟪gradXF F x p X, Y⟫_ℝ = fderiv ℝ (F x p) X Y`. -/
def gradXF {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (x p : Euc n) (X : SymMat n) : SymMat n :=
  (InnerProductSpace.toDual ℝ (SymMat n)).symm (fderiv ℝ (fun Z ↦ F x p Z) X)

/-- Bilinear Hessian `D²_{(p,X)} F(x, p, X)` of `(p, X) ↦ F(x, p, X)`. -/
def hessJetF {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (x p : Euc n) (X : SymMat n) :
    (Euc n × SymMat n) →L[ℝ] (Euc n × SymMat n) →L[ℝ] ℝ :=
  fderiv ℝ (fun z : Euc n × SymMat n ↦ fderiv ℝ (fun w : Euc n × SymMat n ↦ F x w.1 w.2) z)
    (p, X)

lemma gradPF_def {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (x p : Euc n) (X : SymMat n) :
    gradPF F x p X = covectorToEucL n (fderiv ℝ (fun q ↦ F x q X) p) := by
  rw [gradPF]

lemma gradXF_def {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (x p : Euc n) (X : SymMat n) :
    gradXF F x p X =
      (InnerProductSpace.toDual ℝ (SymMat n)).symm (fderiv ℝ (fun Z ↦ F x p Z) X) := by
  rw [gradXF]

lemma hessJetF_def {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (x p : Euc n) (X : SymMat n) :
    hessJetF F x p X = fderiv ℝ
      (fun z : Euc n × SymMat n ↦ fderiv ℝ (fun w : Euc n × SymMat n ↦ F x w.1 w.2) z)
      (p, X) := by
  rw [hessJetF]

@[simp]
lemma inner_gradPF {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (x p : Euc n) (X : SymMat n) (v : Euc n) :
    ⟪gradPF F x p X, v⟫_ℝ = fderiv ℝ (fun q ↦ F x q X) p v :=
  inner_covectorToEucL _ v

lemma gradPF_apply {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (x p : Euc n) (X : SymMat n) (i : Fin n) :
    gradPF F x p X i = fderiv ℝ (fun q ↦ F x q X) p (EuclideanSpace.single i 1) :=
  covectorToEucL_apply _ i

lemma gradXF_inner {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (x p : Euc n) (X Y : SymMat n) :
    ⟪gradXF F x p X, Y⟫_ℝ = fderiv ℝ (fun Z ↦ F x p Z) X Y := by
  simp [gradXF]

lemma gradXF_frobInner {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (x p : Euc n) (X Y : SymMat n) :
    SymMat.frobInner (gradXF F x p X) Y = fderiv ℝ (fun Z ↦ F x p Z) X Y := by
  rw [← SymMat.inner_eq_frobInner, gradXF_inner]

lemma norm_gradPF {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (x p : Euc n) (X : SymMat n) :
    ‖gradPF F x p X‖ = ‖fderiv ℝ (fun q ↦ F x q X) p‖ :=
  norm_covectorToEucL _

lemma gradXF_norm_eq {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ)
    (x p : Euc n) (X : SymMat n) :
    ‖gradXF F x p X‖ = ‖fderiv ℝ (fun Z ↦ F x p Z) X‖ := by
  simp [gradXF]

lemma fderiv_px_eq_grad {n : ℕ} {F : Euc n → Euc n → SymMat n → ℝ}
    (hdiff : Differentiable ℝ (fnFlat F)) (x p : Euc n) (X : SymMat n)
    (dp : Euc n) (dX : SymMat n) :
    fderiv ℝ (fun w : Euc n × SymMat n ↦ F x w.1 w.2) (p, X) (dp, dX) =
      ⟪gradPF F x p X, dp⟫_ℝ + SymMat.frobInner (gradXF F x p X) dX := by
  have hpx : DifferentiableAt ℝ (fun w : Euc n × SymMat n ↦ F x w.1 w.2) (p, X) := by
    have hcomp : (fun w : Euc n × SymMat n ↦ F x w.1 w.2) =
        (fnFlat F) ∘ (fun w ↦ (x, w)) := rfl
    rw [hcomp]
    exact (hdiff (x, p, X)).comp (p, X) (differentiableAt_const x |>.prodMk differentiableAt_id)
  have hsplit : (dp, dX) = (dp, 0) + (0, dX) := by ext <;> simp
  have hp_comp :
      HasFDerivAt (fun q : Euc n ↦ F x q X)
        ((fderiv ℝ (fun w : Euc n × SymMat n ↦ F x w.1 w.2) (p, X)).comp
          (ContinuousLinearMap.inl ℝ (Euc n) (SymMat n)))
        p := by
    have hmap : (fun q : Euc n ↦ F x q X) =
        (fun w : Euc n × SymMat n ↦ F x w.1 w.2) ∘ (fun q ↦ (q, X)) := rfl
    rw [hmap]
    exact hpx.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk (hasFDerivAt_const X p))
  have hX_comp :
      HasFDerivAt (fun Z : SymMat n ↦ F x p Z)
        ((fderiv ℝ (fun w : Euc n × SymMat n ↦ F x w.1 w.2) (p, X)).comp
          (ContinuousLinearMap.inr ℝ (Euc n) (SymMat n)))
        X := by
    have hmap : (fun Z : SymMat n ↦ F x p Z) =
        (fun w : Euc n × SymMat n ↦ F x w.1 w.2) ∘ (fun Z ↦ (p, Z)) := rfl
    rw [hmap]
    exact hpx.hasFDerivAt.comp X ((hasFDerivAt_const p X).prodMk (hasFDerivAt_id X))
  have hdp :
      fderiv ℝ (fun w : Euc n × SymMat n ↦ F x w.1 w.2) (p, X) (dp, 0) =
        ⟪gradPF F x p X, dp⟫_ℝ := by
    rw [inner_gradPF, hp_comp.fderiv]
    rfl
  have hdX :
      fderiv ℝ (fun w : Euc n × SymMat n ↦ F x w.1 w.2) (p, X) (0, dX) =
        SymMat.frobInner (gradXF F x p X) dX := by
    rw [gradXF_frobInner, hX_comp.fderiv]
    rfl
  rw [hsplit, map_add, hdp, hdX]

/-- Assumption 3 (`ass:fully-nonlinear`, `GGKTZ_revised.tex:1187-1208`):
1. `F ∈ C³(ℝⁿ × ℝⁿ × \cS(n))`,
2. For every `R > 0`, `(F, D_p F, D_X F, D²_{(p,X)} F)` have finite `C^1` bounds on `D_R`,
3. Uniform parabolicity: `0 < λ ≤ Λ` and `-Λ tr(Y) ≤ F(x, p, X + Y) - F(x, p, X) ≤ -λ tr(Y)`
   for every `Y ≥ 0`. -/
structure AssumpFN {n : ℕ} (F : Euc n → Euc n → SymMat n → ℝ) (lam Lam : ℝ) : Prop where
  lam_pos : 0 < lam
  lam_le_Lam : lam ≤ Lam
  smooth : ContDiff ℝ 3 (fnFlat F)
  local_C1_bound : ∀ R : ℝ, 0 < R → ∃ C ≥ 0, ∀ (x p : Euc n) (X : SymMat n),
    ‖p‖ < R → ‖X‖ < R →
      |F x p X| ≤ C ∧
      ‖fderiv ℝ (fnFlat F) (x, p, X)‖ ≤ C ∧
      ‖gradPF F x p X‖ ≤ C ∧
      ‖fderiv ℝ (fun q : Euc n × Euc n × SymMat n ↦ gradPF F q.1 q.2.1 q.2.2) (x, p, X)‖ ≤ C ∧
      ‖gradXF F x p X‖ ≤ C ∧
      ‖fderiv ℝ (fun q : Euc n × Euc n × SymMat n ↦ gradXF F q.1 q.2.1 q.2.2) (x, p, X)‖ ≤ C ∧
      ‖hessJetF F x p X‖ ≤ C ∧
      ‖fderiv ℝ (fun q : Euc n × Euc n × SymMat n ↦ hessJetF F q.1 q.2.1 q.2.2)
        (x, p, X)‖ ≤ C
  unifParabolic : ∀ (x p : Euc n) (X Y : SymMat n), SymMat.isPosSemidef Y →
    -Lam * SymMat.tr Y ≤ F x p (X + Y) - F x p X ∧
      F x p (X + Y) - F x p X ≤ -lam * SymMat.tr Y

lemma contDiff_fn_x_fixed {n : ℕ} {F : Euc n → Euc n → SymMat n → ℝ}
    (hF : ContDiff ℝ 3 (fnFlat F)) (x : Euc n) :
    ContDiff ℝ 3 (fun z : Euc n × SymMat n ↦ F x z.1 z.2) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

lemma contDiff_fn_X_fixed {n : ℕ} {F : Euc n → Euc n → SymMat n → ℝ}
    (hF : ContDiff ℝ 3 (fnFlat F)) (x p : Euc n) :
    ContDiff ℝ 3 (fun Z : SymMat n ↦ F x p Z) :=
  hF.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

lemma contDiff_fn_p_fixed {n : ℕ} {F : Euc n → Euc n → SymMat n → ℝ}
    (hF : ContDiff ℝ 3 (fnFlat F)) (x : Euc n) (X : SymMat n) :
    ContDiff ℝ 3 (fun q : Euc n ↦ F x q X) :=
  hF.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))

private def inclPL (n : ℕ) : Euc n →L[ℝ] (Euc n × Euc n × SymMat n) :=
  (0 : Euc n →L[ℝ] Euc n).prod ((ContinuousLinearMap.id ℝ (Euc n)).prod 0)

private def inclXL (n : ℕ) : SymMat n →L[ℝ] (Euc n × Euc n × SymMat n) :=
  (0 : SymMat n →L[ℝ] Euc n).prod ((0 : SymMat n →L[ℝ] Euc n).prod
    (ContinuousLinearMap.id ℝ (SymMat n)))

private def inclPXL (n : ℕ) : (Euc n × SymMat n) →L[ℝ] (Euc n × Euc n × SymMat n) :=
  (0 : (Euc n × SymMat n) →L[ℝ] Euc n).prod (ContinuousLinearMap.id ℝ (Euc n × SymMat n))

private def restrictMapL (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ φ.comp L
      map_add' := fun φ ψ ↦ ContinuousLinearMap.ext fun v ↦ rfl
      map_smul' := fun c φ ↦ ContinuousLinearMap.ext fun v ↦ rfl }
    1 fun φ ↦ by
      rw [one_mul]
      refine (ContinuousLinearMap.opNorm_comp_le φ L).trans ?_
      simpa using mul_le_mul_of_nonneg_left hL (norm_nonneg φ)

private lemma norm_inclPL_le (n : ℕ) : ‖inclPL n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simp [inclPL, norm_nonneg]

private lemma norm_inclXL_le (n : ℕ) : ‖inclXL n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Y ↦ by
    simp [inclXL, norm_nonneg]

private lemma norm_inclPXL_le (n : ℕ) : ‖inclPXL n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simp [inclPXL, norm_nonneg]

lemma contDiff_gradPF {n : ℕ} {F : Euc n → Euc n → SymMat n → ℝ}
    (hF : ContDiff ℝ 3 (fnFlat F)) :
    ContDiff ℝ 2 (fun q : Euc n × Euc n × SymMat n ↦ gradPF F q.1 q.2.1 q.2.2) := by
  have hdiff : Differentiable ℝ (fnFlat F) := hF.differentiable (by norm_num)
  let resP := restrictMapL (Euc n) (Euc n × Euc n × SymMat n) (inclPL n) (norm_inclPL_le n)
  have heq :
      (fun q : Euc n × Euc n × SymMat n ↦ gradPF F q.1 q.2.1 q.2.2) =
        fun q ↦ covectorToEucL n (resP (fderiv ℝ (fnFlat F) q)) := by
    funext q
    rw [gradPF_def]
    congr 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hcomp :
        HasFDerivAt ((fnFlat F) ∘ fun y : Euc n ↦ (q.1, y, q.2.2))
          ((fderiv ℝ (fnFlat F) q).comp (inclPL n)) q.2.1 :=
      (hdiff q).hasFDerivAt.comp q.2.1
        ((hasFDerivAt_const q.1 q.2.1).prodMk
          ((hasFDerivAt_id q.2.1).prodMk (hasFDerivAt_const q.2.2 q.2.1)))
    have hp : (fun y : Euc n ↦ F q.1 y q.2.2) = (fnFlat F) ∘ fun y ↦ (q.1, y, q.2.2) := rfl
    rw [hp, hcomp.fderiv]
    rfl
  rw [heq]
  exact (covectorToEucL n).contDiff.comp
    (resP.contDiff.comp (hF.fderiv_right (m := 2) (by norm_num)))

lemma contDiff_gradXF {n : ℕ} {F : Euc n → Euc n → SymMat n → ℝ}
    (hF : ContDiff ℝ 3 (fnFlat F)) :
    ContDiff ℝ 2 (fun q : Euc n × Euc n × SymMat n ↦ gradXF F q.1 q.2.1 q.2.2) := by
  have hdiff : Differentiable ℝ (fnFlat F) := hF.differentiable (by norm_num)
  let toDualInv : (SymMat n →L[ℝ] ℝ) →L[ℝ] SymMat n :=
    LinearMap.mkContinuous
      { toFun := fun φ ↦ (InnerProductSpace.toDual ℝ (SymMat n)).symm φ
        map_add' := fun φ ψ ↦ map_add _ φ ψ
        map_smul' := fun c φ ↦ by
          change (InnerProductSpace.toDual ℝ (SymMat n)).symm (c • φ) =
            c • (InnerProductSpace.toDual ℝ (SymMat n)).symm φ
          simp }
      1 fun φ ↦ by
        rw [one_mul]
        simp
  let resX := restrictMapL (SymMat n) (Euc n × Euc n × SymMat n) (inclXL n) (norm_inclXL_le n)
  have heq :
      (fun q : Euc n × Euc n × SymMat n ↦ gradXF F q.1 q.2.1 q.2.2) =
        fun q ↦ toDualInv (resX (fderiv ℝ (fnFlat F) q)) := by
    funext q
    rw [gradXF_def]
    have harg : fderiv ℝ (fun Z ↦ F q.1 q.2.1 Z) q.2.2 =
        resX (fderiv ℝ (fnFlat F) q) := by
      refine ContinuousLinearMap.ext fun Y ↦ ?_
      have hcomp :
          HasFDerivAt ((fnFlat F) ∘ fun Z : SymMat n ↦ (q.1, q.2.1, Z))
            ((fderiv ℝ (fnFlat F) q).comp (inclXL n)) q.2.2 :=
        (hdiff q).hasFDerivAt.comp q.2.2
          ((hasFDerivAt_const q.1 q.2.2).prodMk
            ((hasFDerivAt_const q.2.1 q.2.2).prodMk (hasFDerivAt_id q.2.2)))
      have hp : (fun Z : SymMat n ↦ F q.1 q.2.1 Z) =
          (fnFlat F) ∘ fun Z ↦ (q.1, q.2.1, Z) := rfl
      rw [hp, hcomp.fderiv]
      rfl
    rw [harg]
    rfl
  rw [heq]
  exact toDualInv.contDiff.comp (resX.contDiff.comp (hF.fderiv_right (m := 2) (by norm_num)))

lemma hessJetF_eq_restrict {n : ℕ} {F : Euc n → Euc n → SymMat n → ℝ}
    (hF : ContDiff ℝ 3 (fnFlat F)) (x p : Euc n) (X : SymMat n)
    (v₁ v₂ : Euc n × SymMat n) :
    hessJetF F x p X v₁ v₂ =
      fderiv ℝ (fun q ↦ fderiv ℝ (fnFlat F) q) (x, p, X) ((0 : Euc n), v₁) ((0 : Euc n), v₂) := by
  have hdiff : Differentiable ℝ (fnFlat F) := hF.differentiable (by norm_num)
  have hΦ_diff : DifferentiableAt ℝ
      (fun z : Euc n × SymMat n ↦ fderiv ℝ (fun w : Euc n × SymMat n ↦ F x w.1 w.2) z)
      (p, X) :=
    (((contDiff_fn_x_fixed hF x).fderiv_right (m := 2) (by norm_num)).differentiable
      (by norm_num)) (p, X)
  have hΦ_v₂ : HasFDerivAt
      (fun z : Euc n × SymMat n ↦
        (fderiv ℝ (fun w : Euc n × SymMat n ↦ F x w.1 w.2) z) v₂)
      ((ContinuousLinearMap.apply ℝ ℝ v₂).comp (hessJetF F x p X)) (p, X) := by
    have h1 := hΦ_diff.hasFDerivAt.clm_apply (hasFDerivAt_const v₂ (p, X))
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v₁' ↦ ?_
    simp [hessJetF]
  have hΨ_diff : HasFDerivAt
      (fun z : Euc n × SymMat n ↦ fderiv ℝ (fnFlat F) (x, z))
      ((fderiv ℝ (fun q ↦ fderiv ℝ (fnFlat F) q) (x, p, X)).comp (inclPXL n)) (p, X) := by
    have hD : HasFDerivAt (fun q ↦ fderiv ℝ (fnFlat F) q)
        (fderiv ℝ (fun q ↦ fderiv ℝ (fnFlat F) q) (x, p, X)) (x, p, X) :=
      ((hF.fderiv_right (m := 2) (by norm_num)).differentiable
        (by norm_num) (x, p, X)).hasFDerivAt
    have hL : HasFDerivAt (fun z : Euc n × SymMat n ↦ (x, z)) (inclPXL n) (p, X) :=
      (hasFDerivAt_const x (p, X)).prodMk (hasFDerivAt_id (p, X))
    exact hD.comp (p, X) hL
  have hΨ_v₂ : HasFDerivAt
      (fun z : Euc n × SymMat n ↦ fderiv ℝ (fnFlat F) (x, z) ((0 : Euc n), v₂))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : Euc n), v₂)).comp
        ((fderiv ℝ (fun q ↦ fderiv ℝ (fnFlat F) q) (x, p, X)).comp (inclPXL n))) (p, X) := by
    have h1 := hΨ_diff.clm_apply (hasFDerivAt_const ((0 : Euc n), v₂) (p, X))
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v₁' ↦ ?_
    simp [inclPXL]
  have hfun_eq :
      (fun z : Euc n × SymMat n ↦
        (fderiv ℝ (fun w : Euc n × SymMat n ↦ F x w.1 w.2) z) v₂) =
      (fun z : Euc n × SymMat n ↦ fderiv ℝ (fnFlat F) (x, z) ((0 : Euc n), v₂)) := by
    funext z
    have hcomp :
        HasFDerivAt ((fnFlat F) ∘ fun w : Euc n × SymMat n ↦ (x, w))
          ((fderiv ℝ (fnFlat F) (x, z)).comp (inclPXL n)) z :=
      (hdiff (x, z)).hasFDerivAt.comp z ((hasFDerivAt_const x z).prodMk (hasFDerivAt_id z))
    have hmap : (fun w : Euc n × SymMat n ↦ F x w.1 w.2) =
        (fnFlat F) ∘ fun w ↦ (x, w) := rfl
    rw [hmap, hcomp.fderiv]
    rfl
  rw [hfun_eq] at hΦ_v₂
  have hderiv_eq := hΦ_v₂.unique hΨ_v₂
  have hv₁ := ContinuousLinearMap.ext_iff.mp hderiv_eq v₁
  simpa [inclPXL] using hv₁

private def restrictJetBilin (n : ℕ)
    (B : (Euc n × Euc n × SymMat n) →L[ℝ] (Euc n × Euc n × SymMat n) →L[ℝ] ℝ) :
    (Euc n × SymMat n) →L[ℝ] (Euc n × SymMat n) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v₁ ↦ (B (inclPXL n v₁)).comp (inclPXL n)
      map_add' := fun v w ↦ ContinuousLinearMap.ext fun z ↦ by
        simp only [map_add, ContinuousLinearMap.comp_apply, _root_.add_apply]
      map_smul' := fun c v ↦ ContinuousLinearMap.ext fun z ↦ by
        simp only [map_smul, ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul,
          RingHom.id_apply] }
    ‖B‖ fun v₁ ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg v₁))
        fun v₂ ↦ ?_
      change ‖B (inclPXL n v₁) (inclPXL n v₂)‖ ≤ ‖B‖ * ‖v₁‖ * ‖v₂‖
      refine (ContinuousLinearMap.le_opNorm₂ B (inclPXL n v₁) (inclPXL n v₂)).trans ?_
      have hn1 : ‖inclPXL n v₁‖ ≤ ‖v₁‖ := by simp [inclPXL]
      have hn2 : ‖inclPXL n v₂‖ ≤ ‖v₂‖ := by simp [inclPXL]
      calc ‖B‖ * ‖inclPXL n v₁‖ * ‖inclPXL n v₂‖ ≤ ‖B‖ * ‖v₁‖ * ‖v₂‖ := by gcongr

private lemma restrictJetBilin_apply (n : ℕ)
    (B : (Euc n × Euc n × SymMat n) →L[ℝ] (Euc n × Euc n × SymMat n) →L[ℝ] ℝ)
    (v₁ v₂ : Euc n × SymMat n) :
    restrictJetBilin n B v₁ v₂ = B ((0 : Euc n), v₁) ((0 : Euc n), v₂) :=
  rfl

private def restrictJetBilinL (n : ℕ) :
    ((Euc n × Euc n × SymMat n) →L[ℝ] (Euc n × Euc n × SymMat n) →L[ℝ] ℝ) →L[ℝ]
      ((Euc n × SymMat n) →L[ℝ] (Euc n × SymMat n) →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := restrictJetBilin n
      map_add' := fun B₁ B₂ ↦ ContinuousLinearMap.ext fun v₁ ↦
        ContinuousLinearMap.ext fun v₂ ↦ by
          simp only [_root_.add_apply, restrictJetBilin_apply]
      map_smul' := fun c B ↦ ContinuousLinearMap.ext fun v₁ ↦
        ContinuousLinearMap.ext fun v₂ ↦ by
          simp only [_root_.smul_apply, smul_eq_mul, RingHom.id_apply, restrictJetBilin_apply] }
    1 fun B ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v₁ ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (norm_nonneg B) (norm_nonneg v₁)) fun v₂ ↦ ?_
      change ‖restrictJetBilin n B v₁ v₂‖ ≤ ‖B‖ * ‖v₁‖ * ‖v₂‖
      rw [restrictJetBilin_apply]
      refine (ContinuousLinearMap.le_opNorm₂ B _ _).trans ?_
      have hn1 : ‖((0 : Euc n), v₁)‖ = ‖v₁‖ := by simp
      have hn2 : ‖((0 : Euc n), v₂)‖ = ‖v₂‖ := by simp
      rw [hn1, hn2]

lemma contDiff_hessJetF {n : ℕ} {F : Euc n → Euc n → SymMat n → ℝ}
    (hF : ContDiff ℝ 3 (fnFlat F)) :
    ContDiff ℝ 1 (fun q : Euc n × Euc n × SymMat n ↦ hessJetF F q.1 q.2.1 q.2.2) := by
  have hF2 : ContDiff ℝ 1 (fun q : Euc n × Euc n × SymMat n ↦
      fderiv ℝ (fun r ↦ fderiv ℝ (fnFlat F) r) q) :=
    (hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have heq :
      (fun q : Euc n × Euc n × SymMat n ↦ hessJetF F q.1 q.2.1 q.2.2) =
        fun q ↦ restrictJetBilinL n (fderiv ℝ (fun r ↦ fderiv ℝ (fnFlat F) r) q) := by
    funext q
    refine ContinuousLinearMap.ext fun v₁ ↦ ContinuousLinearMap.ext fun v₂ ↦ ?_
    change hessJetF F q.1 q.2.1 q.2.2 v₁ v₂ =
      restrictJetBilin n (fderiv ℝ (fun r ↦ fderiv ℝ (fnFlat F) r) q) v₁ v₂
    rw [restrictJetBilin_apply]
    exact hessJetF_eq_restrict hF q.1 q.2.1 q.2.2 v₁ v₂
  rw [heq]
  exact (restrictJetBilinL n).contDiff.comp hF2

lemma AssumpFN.neg_gradXF_quadForm_bounds {n : ℕ} {F : Euc n → Euc n → SymMat n → ℝ}
    {lam Lam : ℝ} (hF : AssumpFN F lam Lam) (x p : Euc n) (X : SymMat n) (ξ : Euc n) :
    lam * ‖ξ‖ ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, (-SymMat.entry (gradXF F x p X) i j) * ξ i * ξ j ∧
    ∑ i : Fin n, ∑ j : Fin n, (-SymMat.entry (gradXF F x p X) i j) * ξ i * ξ j ≤
      Lam * ‖ξ‖ ^ 2 := by
  let Y : SymMat n := SymMat.rankOne ξ
  have hY_psd : SymMat.isPosSemidef Y := SymMat.rankOne_isPosSemidef ξ
  have hdiff : HasDerivAt (fun t : ℝ ↦ F x p (X + t • Y))
      (fderiv ℝ (fun Z ↦ F x p Z) X Y) 0 := by
    have hZ : HasFDerivAt (fun Z ↦ F x p Z) (fderiv ℝ (fun Z ↦ F x p Z) X) (X + (0 : ℝ) • Y) := by
      simpa [zero_smul, add_zero] using
        ((contDiff_fn_X_fixed hF.smooth x p).differentiable (by norm_num) X).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ X + t • Y) Y 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add X
    exact hZ.comp_hasDerivAt 0 hline
  have hquot : Filter.Tendsto
      (fun t : ℝ ↦ (F x p (X + t • Y) - F x p X) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fderiv ℝ (fun Z ↦ F x p Z) X Y)) := by
    have ht := hasDerivAt_iff_tendsto_slope.mp hdiff
    have ht_oi := ht.mono_left (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi 0) ↦ ne_of_gt ht))
    refine ht_oi.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [slope, smul_eq_mul, div_eq_inv_mul]
  have hlow : Filter.Eventually
      (fun t : ℝ ↦ -Lam * SymMat.tr Y ≤ (F x p (X + t • Y) - F x p X) / t)
      (nhdsWithin 0 (Set.Ioi 0)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hup := (hF.unifParabolic x p X (t • Y)
      (SymMat.smul_isPosSemidef ht_pos.le hY_psd)).1
    rw [SymMat.tr_smul] at hup
    have hdiv := div_le_div_of_nonneg_right hup ht_pos.le
    calc
      -Lam * SymMat.tr Y = (-Lam * (t * SymMat.tr Y)) / t := by
        field_simp [ne_of_gt ht_pos]
      _ ≤ (F x p (X + t • Y) - F x p X) / t := hdiv
  have hhigh : Filter.Eventually
      (fun t : ℝ ↦ (F x p (X + t • Y) - F x p X) / t ≤ -lam * SymMat.tr Y)
      (nhdsWithin 0 (Set.Ioi 0)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hup := (hF.unifParabolic x p X (t • Y)
      (SymMat.smul_isPosSemidef ht_pos.le hY_psd)).2
    rw [SymMat.tr_smul] at hup
    have hdiv := div_le_div_of_nonneg_right hup ht_pos.le
    calc
      (F x p (X + t • Y) - F x p X) / t ≤ (-lam * (t * SymMat.tr Y)) / t := hdiv
      _ = -lam * SymMat.tr Y := by field_simp [ne_of_gt ht_pos]
  have hge := ge_of_tendsto hquot hlow
  have hle := le_of_tendsto hquot hhigh
  have hval : fderiv ℝ (fun Z ↦ F x p Z) X Y =
      ∑ i : Fin n, ∑ j : Fin n, SymMat.entry (gradXF F x p X) i j * ξ i * ξ j := by
    rw [← gradXF_frobInner, SymMat.frobInner_rankOne]
  have hneg : ∑ i : Fin n, ∑ j : Fin n, (-SymMat.entry (gradXF F x p X) i j) * ξ i * ξ j =
      -(fderiv ℝ (fun Z ↦ F x p Z) X Y) := by
    rw [hval, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [SymMat.tr_rankOne] at hge hle
  rw [hneg]
  exact ⟨by linarith only [hle], by linarith only [hge]⟩

/-- MVT Lipschitz bound on `ℝⁿ × B̄(0, R) × B̄_{SymMat}(0, R)` from uniform `C^1` derivative
bounds on `ℝⁿ × B(0, R + 1) × B(0, R + 1)`. -/
lemma lipschitz_on_fnSlabBall {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : Euc n × Euc n × SymMat n → W} (hg_diff : Differentiable ℝ g)
    {R L : ℝ} (_hR : 0 ≤ R) (hL : 0 ≤ L)
    (hderiv : ∀ x p X, ‖p‖ < R + 1 → ‖X‖ < R + 1 → ‖fderiv ℝ g (x, p, X)‖ ≤ L)
    {x₁ x₂ : Euc n} {z₁ z₂ : Euc n × SymMat n}
    (hz₁ : ‖z₁‖ ≤ R) (hz₂ : ‖z₂‖ ≤ R) :
    ‖g (x₁, z₁) - g (x₂, z₂)‖ ≤ (2 * L) * (‖x₁ - x₂‖ + ‖z₁ - z₂‖) := by
  let S : Set (Euc n × Euc n × SymMat n) :=
    Set.univ ×ˢ Metric.closedBall (0 : Euc n) R ×ˢ Metric.closedBall (0 : SymMat n) R
  have hS_conv : Convex ℝ S :=
    convex_univ.prod ((convex_closedBall 0 R).prod (convex_closedBall 0 R))
  have hz₁S : (x₁, z₁) ∈ S := by
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using (norm_fst_le z₁).trans hz₁
    · simpa [Metric.mem_closedBall, dist_zero_right] using (norm_snd_le z₁).trans hz₁
  have hz₂S : (x₂, z₂) ∈ S := by
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using (norm_fst_le z₂).trans hz₂
    · simpa [Metric.mem_closedBall, dist_zero_right] using (norm_snd_le z₂).trans hz₂
  have hmv := hS_conv.norm_image_sub_le_of_norm_fderiv_le
    (fun q _ ↦ hg_diff q)
    (fun q hq ↦ by
      rcases hq with ⟨_, hp, hX⟩
      simp only [Metric.mem_closedBall, dist_zero_right] at hp hX
      exact hderiv q.1 q.2.1 q.2.2 (hp.trans_lt (by linarith)) (hX.trans_lt (by linarith)))
    hz₂S hz₁S
  have hprod : (x₁, z₁) - (x₂, z₂) = (x₁ - x₂, z₁ - z₂) := rfl
  have hnorm_le : ‖(x₁, z₁) - (x₂, z₂)‖ ≤ 2 * (‖x₁ - x₂‖ + ‖z₁ - z₂‖) := by
    rw [hprod, Prod.norm_mk]
    have hdx : ‖x₁ - x₂‖ ≤ ‖x₁ - x₂‖ + ‖z₁ - z₂‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hdz : ‖z₁ - z₂‖ ≤ ‖x₁ - x₂‖ + ‖z₁ - z₂‖ := le_add_of_nonneg_left (norm_nonneg _)
    have hmax : max ‖x₁ - x₂‖ ‖z₁ - z₂‖ ≤ ‖x₁ - x₂‖ + ‖z₁ - z₂‖ := max_le hdx hdz
    have h12 : ‖x₁ - x₂‖ + ‖z₁ - z₂‖ ≤ 2 * (‖x₁ - x₂‖ + ‖z₁ - z₂‖) := by
      nlinarith only [norm_nonneg (x₁ - x₂), norm_nonneg (z₁ - z₂)]
    exact hmax.trans h12
  exact hmv.trans (by
    calc L * ‖(x₁, z₁) - (x₂, z₂)‖ ≤ L * (2 * (‖x₁ - x₂‖ + ‖z₁ - z₂‖)) :=
        mul_le_mul_of_nonneg_left hnorm_le hL
      _ = (2 * L) * (‖x₁ - x₂‖ + ‖z₁ - z₂‖) := by ring)

end FullyNonlinearDefs

section FullyNonlinearNewton

/-- Classical `X_T` solution of Eq. `(5.1)` (`GGKTZ_revised.tex:1140-1146`):
`u_t + F(x, Du, D^2 u) = 0` on `ℝⁿ × [0, T]` and `u(·, 0) = g`. -/
structure IsClassicalFNSol {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (F : Euc n → Euc n → SymMat n → ℝ) (g : InitSpace n α) (u : XT n hT α) : Prop where
  init : u.spatialTrace (initTime hT) = g
  pde : ∀ p : Slab n T, timeDerivL u p + F (slabSpace p) (gradVec u p) (hessSymMat u p) = 0

lemma jetPair_bounds {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    (v : XT n hT α) :
    let K_jet : ℝ := ‖(gradVecHolderL (n := n) (hT := hT) hα₁ :
      XT n hT α →L[ℝ] HolderSpace α (Slab n T) (Euc n))‖ + (n : ℝ)
    let R : ℝ := K_jet * ‖v‖
    0 ≤ R ∧
    Continuous (fun p : Slab n T ↦ (gradVec v p, hessSymMat v p)) ∧
    (∀ p : Slab n T, ‖(gradVec v p, hessSymMat v p)‖ ≤ R) ∧
    ∀ p q : Slab n T,
      ‖(gradVec v p, hessSymMat v p) - (gradVec v q, hessSymMat v q)‖ ≤
        R * dist p q ^ (α : ℝ) := by
  intro K_jet R
  have hK0 : 0 ≤ K_jet := add_nonneg (norm_nonneg _) (Nat.cast_nonneg n)
  have hR0 : 0 ≤ R := mul_nonneg hK0 (norm_nonneg v)
  let gv := gradVecHolderL hα₁ v
  have hgv_le : ‖gv‖ ≤ ‖(gradVecHolderL (n := n) (hT := hT) hα₁ :
      XT n hT α →L[ℝ] HolderSpace α (Slab n T) (Euc n))‖ * ‖v‖ :=
    ContinuousLinearMap.le_opNorm _ v
  have hcont_g : Continuous (fun p : Slab n T ↦ gradVec v p) :=
    gv.continuous.congr fun p ↦ gradVecHolderL_apply hα₁ v p
  have hcont_h : Continuous (fun p : Slab n T ↦ hessSymMat v p) := continuous_hessSymMat v
  have hbdd : ∀ p : Slab n T, ‖(gradVec v p, hessSymMat v p)‖ ≤ R := by
    intro p
    rw [Prod.norm_mk, max_le_iff]
    refine ⟨?_, ?_⟩
    · calc ‖gradVec v p‖ = ‖gv p‖ := by rw [gradVecHolderL_apply]
        _ ≤ ‖gv‖ := gv.norm_apply_le p
        _ ≤ K_jet * ‖v‖ := by
          refine hgv_le.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
          exact le_add_of_nonneg_right (Nat.cast_nonneg n)
    · calc ‖hessSymMat v p‖ ≤ (n : ℝ) * ‖v‖ := hessSymMat_norm_le v p
        _ ≤ K_jet * ‖v‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg v)
  have hhol : ∀ p q : Slab n T,
      ‖(gradVec v p, hessSymMat v p) - (gradVec v q, hessSymMat v q)‖ ≤
        R * dist p q ^ (α : ℝ) := by
    intro p q
    have hsub :
        (gradVec v p, hessSymMat v p) - (gradVec v q, hessSymMat v q) =
          (gradVec v p - gradVec v q, hessSymMat v p - hessSymMat v q) := rfl
    rw [hsub, Prod.norm_mk, max_le_iff]
    refine ⟨?_, ?_⟩
    · have hd : ‖gv p - gv q‖ ≤ ‖gv‖ * dist p q ^ (α : ℝ) := by
        rw [← dist_eq_norm]
        simpa [Real.norm_eq_abs] using gv.holderWith_nnnorm.dist_le p q
      dsimp [gv] at hd
      rw [gradVecHolderL_apply, gradVecHolderL_apply] at hd
      refine hd.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
      exact hgv_le.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Nat.cast_nonneg n)) (norm_nonneg v))
    · refine (hessSymMat_sub_norm_le v p q).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg v)) (Real.rpow_nonneg dist_nonneg _)
  exact ⟨hR0, hcont_g.prodMk hcont_h, hbdd, hhol⟩

private def fnCompHolder {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : Euc n → Euc n → SymMat n → W)
    (hΦ_diff : Differentiable ℝ (fun q : Euc n × Euc n × SymMat n ↦ Φ q.1 q.2.1 q.2.2))
    (hΦ_bd : ∀ R : ℝ, 0 < R → ∃ C ≥ 0, ∀ x p X, ‖p‖ < R → ‖X‖ < R →
      ‖Φ x p X‖ ≤ C ∧
      ‖fderiv ℝ (fun q : Euc n × Euc n × SymMat n ↦ Φ q.1 q.2.1 q.2.2) (x, p, X)‖ ≤ C)
    (v : XT n hT α) : HolderSpace α (Slab n T) W :=
  let jb := jetPair_bounds hα₁ v
  let K_jet : ℝ := ‖(gradVecHolderL (n := n) (hT := hT) hα₁ :
    XT n hT α →L[ℝ] HolderSpace α (Slab n T) (Euc n))‖ + (n : ℝ)
  let R : ℝ := K_jet * ‖v‖
  have hR_pos : 0 < R + 1 := add_pos_of_nonneg_of_pos jb.1 zero_lt_one
  let B := Classical.choose (hΦ_bd (R + 1) hR_pos)
  have hB := Classical.choose_spec (hΦ_bd (R + 1) hR_pos)
  holderSpaceOfSlabLipNormed hα₁
    (fun p : Slab n T ↦ (gradVec v p, hessSymMat v p))
    (fun x z ↦ Φ x z.1 z.2)
    R B (2 * B) R
    hB.1 (by nlinarith only [hB.1]) jb.1 jb.2.1 jb.2.2.1 jb.2.2.2
    (fun x z hz ↦ (hB.2 x z.1 z.2 ((norm_fst_le z).trans_lt (hz.trans_lt (by linarith)))
      ((norm_snd_le z).trans_lt (hz.trans_lt (by linarith)))).1)
    (fun x y z w hz hw ↦ lipschitz_on_fnSlabBall hΦ_diff jb.1 hB.1
      (fun a b Y hb hY ↦ (hB.2 a b Y hb hY).2) hz hw)

private lemma fnCompHolder_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : Euc n → Euc n → SymMat n → W)
    (hΦ_diff : Differentiable ℝ (fun q : Euc n × Euc n × SymMat n ↦ Φ q.1 q.2.1 q.2.2))
    (hΦ_bd : ∀ R : ℝ, 0 < R → ∃ C ≥ 0, ∀ x p X, ‖p‖ < R → ‖X‖ < R →
      ‖Φ x p X‖ ≤ C ∧
      ‖fderiv ℝ (fun q : Euc n × Euc n × SymMat n ↦ Φ q.1 q.2.1 q.2.2) (x, p, X)‖ ≤ C)
    (v : XT n hT α) (p : Slab n T) :
    fnCompHolder hα₁ Φ hΦ_diff hΦ_bd v p = Φ (slabSpace p) (gradVec v p) (hessSymMat v p) := by
  dsimp [fnCompHolder]
  exact holderSpaceOfSlabLipNormed_apply hα₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p

private lemma norm_fnCompHolder_le {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : Euc n → Euc n → SymMat n → W)
    (hΦ_diff : Differentiable ℝ (fun q : Euc n × Euc n × SymMat n ↦ Φ q.1 q.2.1 q.2.2))
    (hΦ_bd : ∀ R : ℝ, 0 < R → ∃ C ≥ 0, ∀ x p X, ‖p‖ < R → ‖X‖ < R →
      ‖Φ x p X‖ ≤ C ∧
      ‖fderiv ℝ (fun q : Euc n × Euc n × SymMat n ↦ Φ q.1 q.2.1 q.2.2) (x, p, X)‖ ≤ C)
    (R₀ : ℝ) :
    ∃ M ≥ 0, ∀ v : XT n hT α, ‖v‖ ≤ R₀ →
      ‖fnCompHolder hα₁ Φ hΦ_diff hΦ_bd v‖ ≤ M := by
  let R₀' := max R₀ 0
  let K_jet : ℝ := ‖(gradVecHolderL (n := n) (hT := hT) hα₁ :
    XT n hT α →L[ℝ] HolderSpace α (Slab n T) (Euc n))‖ + (n : ℝ)
  let R : ℝ := K_jet * R₀'
  have hK0 : 0 ≤ K_jet := add_nonneg (norm_nonneg _) (Nat.cast_nonneg n)
  have hR0 : 0 ≤ R := mul_nonneg hK0 (le_max_right _ _)
  have hR_pos : 0 < R + 1 := add_pos_of_nonneg_of_pos hR0 zero_lt_one
  rcases hΦ_bd (R + 1) hR_pos with ⟨B, hB0, hB⟩
  refine ⟨B + max (2 * B) (2 * B * (1 + R)),
    add_nonneg hB0 (le_max_of_le_left (by positivity)), fun v hv ↦ ?_⟩
  have hv' : ‖v‖ ≤ R₀' := hv.trans (le_max_left _ _)
  have jb := jetPair_bounds hα₁ v
  have hbdd : ∀ p : Slab n T, ‖(gradVec v p, hessSymMat v p)‖ ≤ R := fun p ↦
    (jb.2.2.1 p).trans (mul_le_mul_of_nonneg_left hv' hK0)
  have hhol : ∀ p q : Slab n T,
      ‖(gradVec v p, hessSymMat v p) - (gradVec v q, hessSymMat v q)‖ ≤
        R * dist p q ^ (α : ℝ) := fun p q ↦
    (jb.2.2.2 p q).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv' hK0) (Real.rpow_nonneg dist_nonneg _))
  let h := holderSpaceOfSlabLipNormed hα₁
    (fun p : Slab n T ↦ (gradVec v p, hessSymMat v p))
    (fun x z ↦ Φ x z.1 z.2)
    R B (2 * B) R
    hB0 (by nlinarith only [hB0]) hR0 jb.2.1 hbdd hhol
    (fun x z hz ↦ (hB x z.1 z.2 ((norm_fst_le z).trans_lt (hz.trans_lt (by linarith)))
      ((norm_snd_le z).trans_lt (hz.trans_lt (by linarith)))).1)
    (fun x y z w hz hw ↦ lipschitz_on_fnSlabBall hΦ_diff hR0 hB0
      (fun a b Y hb hY ↦ (hB a b Y hb hY).2) hz hw)
  have heq : fnCompHolder hα₁ Φ hΦ_diff hΦ_bd v = h := by
    ext p
    rw [fnCompHolder_apply]
    simp [h]
  rw [heq]
  exact norm_holderSpaceOfSlabLipNormed_le hα₁ _ _ R B (2 * B) R
    hB0 (by nlinarith only [hB0]) hR0 jb.2.1 hbdd hhol _ _

/-- `p ↦ F(x, Dv(x, t), D²v(x, t))` in `HolderSpace α (Slab n T) ℝ`. -/
def fnValHolder {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (v : XT n hT α) : HolderSpace α (Slab n T) ℝ :=
  fnCompHolder hα₁ F (hF.smooth.differentiable (by norm_num))
    (fun R hR ↦ by
      rcases hF.local_C1_bound R hR with ⟨C, hC0, hC⟩
      exact ⟨C, hC0, fun x p X hp hX ↦
        ⟨by simpa [Real.norm_eq_abs] using (hC x p X hp hX).1, (hC x p X hp hX).2.1⟩⟩) v

/-- `p ↦ D_p F(x, Dv(x, t), D²v(x, t))` in `HolderSpace α (Slab n T) (Euc n)`. -/
def fnGradPHolder {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (v : XT n hT α) : HolderSpace α (Slab n T) (Euc n) :=
  fnCompHolder hα₁ (gradPF F) ((contDiff_gradPF hF.smooth).differentiable (by norm_num))
    (fun R hR ↦ by
      rcases hF.local_C1_bound R hR with ⟨C, hC0, hC⟩
      exact ⟨C, hC0, fun x p X hp hX ↦
        ⟨(hC x p X hp hX).2.2.1, (hC x p X hp hX).2.2.2.1⟩⟩) v

/-- `p ↦ D_X F(x, Dv(x, t), D²v(x, t))` in `HolderSpace α (Slab n T) (SymMat n)`. -/
def fnGradXHolder {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (v : XT n hT α) : HolderSpace α (Slab n T) (SymMat n) :=
  fnCompHolder hα₁ (gradXF F) ((contDiff_gradXF hF.smooth).differentiable (by norm_num))
    (fun R hR ↦ by
      rcases hF.local_C1_bound R hR with ⟨C, hC0, hC⟩
      exact ⟨C, hC0, fun x p X hp hX ↦
        ⟨(hC x p X hp hX).2.2.2.2.1, (hC x p X hp hX).2.2.2.2.2.1⟩⟩) v

@[simp]
lemma fnValHolder_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (v : XT n hT α) (p : Slab n T) :
    fnValHolder hα₁ hF v p = F (slabSpace p) (gradVec v p) (hessSymMat v p) :=
  fnCompHolder_apply hα₁ _ _ _ v p

@[simp]
lemma fnGradPHolder_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (v : XT n hT α) (p : Slab n T) :
    fnGradPHolder hα₁ hF v p = gradPF F (slabSpace p) (gradVec v p) (hessSymMat v p) :=
  fnCompHolder_apply hα₁ _ _ _ v p

@[simp]
lemma fnGradXHolder_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (v : XT n hT α) (p : Slab n T) :
    fnGradXHolder hα₁ hF v p = gradXF F (slabSpace p) (gradVec v p) (hessSymMat v p) :=
  fnCompHolder_apply hα₁ _ _ _ v p

private def fnCoordProjL (n : ℕ) (i : Fin n) : Euc n →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun v ↦ by
      change ‖v i‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact PiLp.norm_apply_le v i

/-- Linearized diffusion matrix `a^k_{ij} = -(D_X F[v])_{ij}` in `HolderSpace α (Slab n T) ℝ`. -/
def fnDiffCoeff {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (v : XT n hT α) (i j : Fin n) : HolderSpace α (Slab n T) ℝ :=
  -(HolderSpace.compLeftL (symMatEntryL n i j) (fnGradXHolder hα₁ hF v))

/-- Linearized drift vector `b^k_i = -(D_p F[v])_i` in `HolderSpace α (Slab n T) ℝ`. -/
def fnDriftCoeff {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (v : XT n hT α) (i : Fin n) : HolderSpace α (Slab n T) ℝ :=
  -(HolderSpace.compLeftL (fnCoordProjL n i) (fnGradPHolder hα₁ hF v))

@[simp]
lemma fnDiffCoeff_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (v : XT n hT α) (i j : Fin n) (p : Slab n T) :
    fnDiffCoeff hα₁ hF v i j p =
      -SymMat.entry (gradXF F (slabSpace p) (gradVec v p) (hessSymMat v p)) i j := by
  simp [fnDiffCoeff, HolderSpace.compLeftL_apply]

@[simp]
lemma fnDriftCoeff_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (v : XT n hT α) (i : Fin n) (p : Slab n T) :
    fnDriftCoeff hα₁ hF v i p =
      -gradPF F (slabSpace p) (gradVec v p) (hessSymMat v p) i := by
  rw [fnDriftCoeff, HolderSpace.neg_apply, HolderSpace.compLeftL_apply, fnGradPHolder_apply]
  rfl

private lemma norm_compLeftL_le {n : ℕ} {T : ℝ} {α : ℝ≥0}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (f : HolderSpace α (Slab n T) E) :
    ‖HolderSpace.compLeftL L f‖ ≤ 2 * ‖L‖ * ‖f‖ := by
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := ‖L‖ * ‖f‖)
    (K := ‖L‖₊ * ‖f‖₊) (mul_nonneg (norm_nonneg L) (norm_nonneg f))
    (fun p ↦ ?_) ?_).trans ?_
  · rw [HolderSpace.compLeftL_apply]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (f.norm_apply_le p) (norm_nonneg L))
  · refine holderWith_of_norm_le fun p q ↦ ?_
    simp only [HolderSpace.compLeftL_apply, ← map_sub]
    refine (L.le_opNorm _).trans ?_
    have hd : ‖f p - f q‖ ≤ ‖f‖ * dist p q ^ (α : ℝ) := by
      rw [← dist_eq_norm]
      simpa [Real.norm_eq_abs] using f.holderWith_nnnorm.dist_le p q
    refine (mul_le_mul_of_nonneg_left hd (norm_nonneg L)).trans ?_
    simp only [NNReal.coe_mul, coe_nnNorm]
    ring_nf
    rfl
  · simp only [NNReal.coe_mul, coe_nnNorm]
    nlinarith only

lemma exists_norm_fnDiff_drift_le {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (R₀ : ℝ) :
    ∃ M ≥ 0, ∀ v : XT n hT α, ‖v‖ ≤ R₀ →
      (∀ i j : Fin n, ‖fnDiffCoeff hα₁ hF v i j‖ ≤ M) ∧
      (∀ i : Fin n, ‖fnDriftCoeff hα₁ hF v i‖ ≤ M) := by
  obtain ⟨M_X, hMX0, hMX⟩ := norm_fnCompHolder_le (hT := hT) hα₁ (gradXF F)
    ((contDiff_gradXF hF.smooth).differentiable (by norm_num))
    (fun R hR ↦ by
      rcases hF.local_C1_bound R hR with ⟨C, hC0, hC⟩
      exact ⟨C, hC0, fun x p X hp hX ↦
        ⟨(hC x p X hp hX).2.2.2.2.1, (hC x p X hp hX).2.2.2.2.2.1⟩⟩) R₀
  obtain ⟨M_p, hMp0, hMp⟩ := norm_fnCompHolder_le (hT := hT) hα₁ (gradPF F)
    ((contDiff_gradPF hF.smooth).differentiable (by norm_num))
    (fun R hR ↦ by
      rcases hF.local_C1_bound R hR with ⟨C, hC0, hC⟩
      exact ⟨C, hC0, fun x p X hp hX ↦
        ⟨(hC x p X hp hX).2.2.1, (hC x p X hp hX).2.2.2.1⟩⟩) R₀
  refine ⟨2 * max M_X M_p, by positivity, fun v hv ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_⟩⟩
  · have hL : ‖symMatEntryL n i j‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
        rw [one_mul, Real.norm_eq_abs, symMatEntryL_apply]
        exact SymMat.abs_entry_le_norm A i j
    have hcomp := norm_compLeftL_le (symMatEntryL n i j) (fnGradXHolder hα₁ hF v)
    rw [fnDiffCoeff, norm_neg]
    refine hcomp.trans ?_
    have hm1 : 2 * ‖symMatEntryL n i j‖ * ‖fnGradXHolder hα₁ hF v‖ ≤
        2 * 1 * ‖fnGradXHolder hα₁ hF v‖ := by
      gcongr
    refine hm1.trans ?_
    have hm2 : ‖fnGradXHolder hα₁ hF v‖ ≤ max M_X M_p := (hMX v hv).trans (le_max_left _ _)
    linarith only [hm2]
  · have hL : ‖fnCoordProjL n i‖ ≤ 1 :=
      LinearMap.mkContinuous_norm_le _ zero_le_one fun v ↦ by
        change ‖v i‖ ≤ 1 * ‖v‖; rw [one_mul]; exact PiLp.norm_apply_le v i
    have hcomp := norm_compLeftL_le (fnCoordProjL n i) (fnGradPHolder hα₁ hF v)
    rw [fnDriftCoeff, norm_neg]
    refine hcomp.trans ?_
    have hm1 : 2 * ‖fnCoordProjL n i‖ * ‖fnGradPHolder hα₁ hF v‖ ≤
        2 * 1 * ‖fnGradPHolder hα₁ hF v‖ := by
      gcongr
    refine hm1.trans ?_
    have hm2 : ‖fnGradPHolder hα₁ hF v‖ ≤ max M_X M_p := (hMp v hv).trans (le_max_right _ _)
    linarith only [hm2]

lemma fnDiffCoeff_quadForm_bounds {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (v : XT n hT α) (p : Slab n T) (ξ : Euc n) :
    lam * ‖ξ‖ ^ 2 ≤
      (Matrix.of fun i j ↦ fnDiffCoeff hα₁ hF v i j p).toQuadraticForm' ξ ∧
    (Matrix.of fun i j ↦ fnDiffCoeff hα₁ hF v i j p).toQuadraticForm' ξ ≤
      Lam * ‖ξ‖ ^ 2 := by
  have hQ : (Matrix.of fun i j ↦ fnDiffCoeff hα₁ hF v i j p).toQuadraticForm' ξ =
      ∑ i : Fin n, ∑ j : Fin n,
        (-SymMat.entry (gradXF F (slabSpace p) (gradVec v p) (hessSymMat v p)) i j) *
          ξ i * ξ j := by
    rw [Matrix.toQuadraticForm'_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, fnDiffCoeff_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hQ]
  exact hF.neg_gradXF_quadForm_bounds (slabSpace p) (gradVec v p) (hessSymMat v p) ξ

/-- Negative of the Newton affine term:
`-ℓ[v](x, t) = -F[v] + D_p F[v] · Dv + D_X F[v] : D^2 v` in `HolderSpace α (Slab n T) ℝ`. -/
def fnEllRhs {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (v : XT n hT α) : HolderSpace α (Slab n T) ℝ :=
  -(fnValHolder hα₁ hF v) +
    (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ).compHolder₂
      (fnGradPHolder hα₁ hF v) (gradVecHolderL hα₁ v) +
    (innerSL ℝ : SymMat n →L[ℝ] SymMat n →L[ℝ] ℝ).compHolder₂
      (fnGradXHolder hα₁ hF v) (hessSymMatHolderL v)

@[simp]
lemma fnEllRhs_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (v : XT n hT α) (p : Slab n T) :
    fnEllRhs hα₁ hF v p =
      -F (slabSpace p) (gradVec v p) (hessSymMat v p) +
        ⟪gradPF F (slabSpace p) (gradVec v p) (hessSymMat v p), gradVec v p⟫_ℝ +
        SymMat.frobInner (gradXF F (slabSpace p) (gradVec v p) (hessSymMat v p))
          (hessSymMat v p) := by
  simp only [fnEllRhs, HolderSpace.add_apply, HolderSpace.neg_apply,
    ContinuousLinearMap.compHolder₂_apply, fnValHolder_apply, fnGradPHolder_apply,
    fnGradXHolder_apply, gradVecHolderL_apply, hessSymMatHolderL_apply]
  change -F (slabSpace p) (gradVec v p) (hessSymMat v p) +
      ⟪gradPF F (slabSpace p) (gradVec v p) (hessSymMat v p), gradVec v p⟫_ℝ +
      ⟪gradXF F (slabSpace p) (gradVec v p) (hessSymMat v p), hessSymMat v p⟫_ℝ = _
  rw [SymMat.inner_eq_frobInner]

/-- The frozen linearized parabolic operator at `v ∈ X_T`:
`w ↦ ∂ₜ w + D_p F[v] · Dw + D_X F[v] : D² w`. -/
def fnLinOp {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (v : XT n hT α) : XT n hT α →L[ℝ] HolderSpace α (Slab n T) ℝ :=
  euclideanParabolicOperatorL hα₁ (fnDiffCoeff hα₁ hF v) (fnDriftCoeff hα₁ hF v) 0

lemma fnLinOp_def {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (v : XT n hT α) :
    fnLinOp hα₁ hF v =
      euclideanParabolicOperatorL hα₁ (fnDiffCoeff hα₁ hF v) (fnDriftCoeff hα₁ hF v) 0 := by
  rw [fnLinOp]

@[simp]
lemma fnLinOp_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₁ : α ≤ 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (v w : XT n hT α) (p : Slab n T) :
    fnLinOp hα₁ hF v w p =
      timeDerivL w p +
        ⟪gradPF F (slabSpace p) (gradVec v p) (hessSymMat v p), gradVec w p⟫_ℝ +
        SymMat.frobInner (gradXF F (slabSpace p) (gradVec v p) (hessSymMat v p))
          (hessSymMat w p) := by
  rw [fnLinOp, euclideanParabolicOperatorL_apply]
  have hdrift :
      (∑ i : Fin n, fnDriftCoeff hα₁ hF v i p *
          spatialFDerivL w p (EuclideanSpace.single i 1)) =
        -⟪gradPF F (slabSpace p) (gradVec v p) (hessSymMat v p), gradVec w p⟫_ℝ := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [fnDriftCoeff_apply, RCLike.inner_apply, conj_trivial, gradVec_apply,
      neg_mul, mul_comm]
  have hdiff :
      (∑ i : Fin n, ∑ j : Fin n, fnDiffCoeff hα₁ hF v i j p *
          spatialSecondFDerivL w p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        -SymMat.frobInner (gradXF F (slabSpace p) (gradVec v p) (hessSymMat v p))
          (hessSymMat w p) := by
    rw [frobInner_hessSymMat, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [fnDiffCoeff_apply]
  simp only [HolderSpace.zero_apply, zero_mul, add_zero, hdrift, hdiff]
  ring

/-- One fully nonlinear Newton step Eq. `(5.5)` (`GGKTZ_revised.tex:1228-1238`), uniquely solving
`u^{k+1}_t + D_p F[u^k] · Du^{k+1} + D_X F[u^k] : D^2 u^{k+1} + ℓ^k = 0`, `u^{k+1}(·,0) = g`. -/
def fnNewtonStep {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (g : InitSpace n α) (v : XT n hT α) : XT n hT α :=
  (euclideanCauchyDataCLE hT hα₀ hα₁ (fnDiffCoeff hα₁.le hF v) (fnDriftCoeff hα₁.le hF v) 0
    hF.lam_pos (fun p ξ ↦ (fnDiffCoeff_quadForm_bounds hα₁.le hF v p ξ).1)).symm
      (fnEllRhs hα₁.le hF v, g)

lemma fnNewtonStep_init {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (g : InitSpace n α) (v : XT n hT α) :
    (fnNewtonStep hα₀ hα₁ hF g v).spatialTrace (initTime hT) = g := by
  rw [initTime_eq hT]
  exact ((euclideanCauchyDataCLE_symm_eq_iff hT hα₀ hα₁ (fnDiffCoeff hα₁.le hF v)
    (fnDriftCoeff hα₁.le hF v) 0 hF.lam_pos
    (fun p ξ ↦ (fnDiffCoeff_quadForm_bounds hα₁.le hF v p ξ).1)
    (fnEllRhs hα₁.le hF v) g (fnNewtonStep hα₀ hα₁ hF g v)).mp rfl).2

lemma fnNewtonStep_pde {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (g : InitSpace n α) (v : XT n hT α) :
    fnLinOp hα₁.le hF v (fnNewtonStep hα₀ hα₁ hF g v) = fnEllRhs hα₁.le hF v :=
  ((euclideanCauchyDataCLE_symm_eq_iff hT hα₀ hα₁ (fnDiffCoeff hα₁.le hF v)
    (fnDriftCoeff hα₁.le hF v) 0 hF.lam_pos
    (fun p ξ ↦ (fnDiffCoeff_quadForm_bounds hα₁.le hF v p ξ).1)
    (fnEllRhs hα₁.le hF v) g (fnNewtonStep hα₀ hα₁ hF g v)).mp rfl).1

lemma fnNewtonStep_unique {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (g : InitSpace n α) (v w : XT n hT α)
    (hpde : fnLinOp hα₁.le hF v w = fnEllRhs hα₁.le hF v)
    (hinit : w.spatialTrace (initTime hT) = g) :
    w = fnNewtonStep hα₀ hα₁ hF g v := by
  rw [initTime_eq hT] at hinit
  exact ((euclideanCauchyDataCLE_symm_eq_iff hT hα₀ hα₁ (fnDiffCoeff hα₁.le hF v)
    (fnDriftCoeff hα₁.le hF v) 0 hF.lam_pos
    (fun p ξ ↦ (fnDiffCoeff_quadForm_bounds hα₁.le hF v p ξ).1)
    (fnEllRhs hα₁.le hF v) g w).mpr ⟨hpde, hinit⟩).symm

/-- Recursive Newton iteration sequence `(u^k)_{k ≥ 0}` for Eq. `(5.5)`. -/
def fnNewtonSeq {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (g : InitSpace n α) (u0 : XT n hT α) : ℕ → XT n hT α
  | 0 => u0
  | k + 1 => fnNewtonStep hα₀ hα₁ hF g (fnNewtonSeq hα₀ hα₁ hF g u0 k)

@[simp]
lemma fnNewtonSeq_zero {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (g : InitSpace n α) (u0 : XT n hT α) :
    fnNewtonSeq hα₀ hα₁ hF g u0 0 = u0 := by
  rw [fnNewtonSeq]

@[simp]
lemma fnNewtonSeq_succ {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (g : InitSpace n α) (u0 : XT n hT α) (k : ℕ) :
    fnNewtonSeq hα₀ hα₁ hF g u0 (k + 1) =
      fnNewtonStep hα₀ hα₁ hF g (fnNewtonSeq hα₀ hα₁ hF g u0 k) := by
  rw [fnNewtonSeq]

end FullyNonlinearNewton

end Papers.arxiv_2611_15678
