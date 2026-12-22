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

public import Papers.arxiv_2611_15678.Notation

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Assumptions, Cutoff Modification, and the Newton Iteration

This file formalizes Assumptions `A1` and `A2` from Section 2.2 of GGKTZ, the smooth cutoff
modification of Remark 2 (`exists_modifiedHam_of_assumpA2`), classical solutions of the viscous
Hamilton--Jacobi Cauchy problem, and Definition 1 (`newtonStep`, `newtonSeq`) together with
well-posedness (Remark 3) and the Newton correction equation (Eq. (2.7)).
-/

public section

noncomputable section

namespace Papers.arxiv_2611_15678

open Set Metric Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal ENNReal BoundedContinuousFunction InnerProductSpace

/-! ### Partial Derivatives of the Hamiltonian -/

/-- Momentum gradient `D_p H(x, p) ∈ ℝⁿ`. -/
def gradP {n : ℕ} (H : Euc n → Euc n → ℝ) (x p : Euc n) : Euc n :=
  covectorToEucL n (fderiv ℝ (H x) p)

/-- Spatial gradient `D_x H(x, p) ∈ ℝⁿ`. -/
def gradX {n : ℕ} (H : Euc n → Euc n → ℝ) (x p : Euc n) : Euc n :=
  covectorToEucL n (fderiv ℝ (fun y ↦ H y p) x)

/-- Momentum Hessian `D²_{pp} H(x, p)` as a continuous bilinear form on `ℝⁿ`. -/
def hessPP {n : ℕ} (H : Euc n → Euc n → ℝ) (x p : Euc n) : Euc n →L[ℝ] Euc n →L[ℝ] ℝ :=
  fderiv ℝ (fun q ↦ fderiv ℝ (H x) q) p

theorem gradP_def {n : ℕ} (H : Euc n → Euc n → ℝ) (x p : Euc n) :
    gradP H x p = covectorToEucL n (fderiv ℝ (H x) p) := by
  rw [gradP]

theorem gradX_def {n : ℕ} (H : Euc n → Euc n → ℝ) (x p : Euc n) :
    gradX H x p = covectorToEucL n (fderiv ℝ (fun y ↦ H y p) x) := by
  rw [gradX]

theorem hessPP_def {n : ℕ} (H : Euc n → Euc n → ℝ) (x p : Euc n) :
    hessPP H x p = fderiv ℝ (fun q ↦ fderiv ℝ (H x) q) p := by
  rw [hessPP]

@[simp]
theorem inner_gradP {n : ℕ} (H : Euc n → Euc n → ℝ) (x p ξ : Euc n) :
    ⟪gradP H x p, ξ⟫_ℝ = fderiv ℝ (H x) p ξ :=
  inner_covectorToEucL _ ξ

theorem norm_gradP {n : ℕ} (H : Euc n → Euc n → ℝ) (x p : Euc n) :
    ‖gradP H x p‖ = ‖fderiv ℝ (H x) p‖ :=
  norm_covectorToEucL _

@[simp]
theorem inner_gradX {n : ℕ} (H : Euc n → Euc n → ℝ) (x p ξ : Euc n) :
    ⟪gradX H x p, ξ⟫_ℝ = fderiv ℝ (fun y ↦ H y p) x ξ :=
  inner_covectorToEucL _ ξ

theorem norm_gradX {n : ℕ} (H : Euc n → Euc n → ℝ) (x p : Euc n) :
    ‖gradX H x p‖ = ‖fderiv ℝ (fun y ↦ H y p) x‖ :=
  norm_covectorToEucL _

theorem gradP_eq_comp_fderiv {n : ℕ} {H : Euc n → Euc n → ℝ}
    (hdiff : Differentiable ℝ (Function.uncurry H)) (x p : Euc n) :
    gradP H x p =
      covectorToEucL n ((fderiv ℝ (Function.uncurry H) (x, p)).comp
        (ContinuousLinearMap.inr ℝ (Euc n) (Euc n))) := by
  have hslice : H x = (Function.uncurry H) ∘ fun q ↦ (x, q) := rfl
  have hf : fderiv ℝ (H x) p =
      (fderiv ℝ (Function.uncurry H) (x, p)).comp
        (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)) := by
    rw [hslice]
    have hd1 : DifferentiableAt ℝ (Function.uncurry H) (x, p) := hdiff (x, p)
    have hd2 : HasFDerivAt (fun q : Euc n ↦ (x, q))
        (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)) p :=
      (hasFDerivAt_const x p).prodMk (hasFDerivAt_id p)
    exact (hd1.hasFDerivAt.comp p hd2).fderiv
  rw [gradP, hf]

private def compInrL (n : ℕ) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ((Euc n × Euc n) →L[ℝ] G) →L[ℝ] (Euc n →L[ℝ] G) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ φ.comp (ContinuousLinearMap.inr ℝ (Euc n) (Euc n))
      map_add' := fun φ ψ ↦ by ext x; simp
      map_smul' := fun c φ ↦ by ext x; simp }
    1 fun φ ↦ by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hinr : ‖ContinuousLinearMap.inr ℝ (Euc n) (Euc n)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
      simpa using mul_le_mul_of_nonneg_left hinr (norm_nonneg φ)

@[simp]
private theorem compInrL_apply (n : ℕ) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : (Euc n × Euc n) →L[ℝ] G) :
    compInrL n G φ = φ.comp (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)) := by
  rw [compInrL]
  rfl

theorem contDiff_gradP {n : ℕ} {H : Euc n → Euc n → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hH : ContDiff ℝ k (Function.uncurry H)) :
    ContDiff ℝ ((k - 1 : ℕ) : WithTop ℕ∞) (Function.uncurry (gradP H)) := by
  have hdiff : Differentiable ℝ (Function.uncurry H) := hH.differentiable (by positivity)
  have heq : Function.uncurry (gradP H) = fun z : Euc n × Euc n ↦
      covectorToEucL n ((fderiv ℝ (Function.uncurry H) z).comp
        (ContinuousLinearMap.inr ℝ (Euc n) (Euc n))) := by
    ext z i
    exact congrArg (fun v : Euc n ↦ v i) (gradP_eq_comp_fderiv hdiff z.1 z.2)
  rw [heq]
  let postL : ((Euc n × Euc n) →L[ℝ] ℝ) →L[ℝ] Euc n :=
    (covectorToEucL n).comp (compInrL n ℝ)
  have hfd : ContDiff ℝ ((k - 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ (Function.uncurry H)) := by
    refine hH.fderiv_right ?_
    exact_mod_cast (by omega : k - 1 + 1 ≤ k)
  exact postL.contDiff.comp hfd

theorem contDiff_hessPP {n : ℕ} {H : Euc n → Euc n → ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hH : ContDiff ℝ k (Function.uncurry H)) :
    ContDiff ℝ ((k - 2 : ℕ) : WithTop ℕ∞) (Function.uncurry (hessPP H)) := by
  have hdiff : Differentiable ℝ (Function.uncurry H) := hH.differentiable (by positivity)
  let inrL : ((Euc n × Euc n) →L[ℝ] ℝ) →L[ℝ] (Euc n →L[ℝ] ℝ) := compInrL n ℝ
  let hp : Euc n × Euc n → (Euc n →L[ℝ] ℝ) := fun z ↦ inrL (fderiv ℝ (Function.uncurry H) z)
  have hhp_eq : ∀ x q : Euc n, fderiv ℝ (H x) q = hp (x, q) := fun x q ↦ by
    have hslice : H x = (Function.uncurry H) ∘ fun r ↦ (x, r) := rfl
    rw [hslice]
    have hd1 : DifferentiableAt ℝ (Function.uncurry H) (x, q) := hdiff (x, q)
    have hd2 : HasFDerivAt (fun r : Euc n ↦ (x, r))
        (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)) q :=
      (hasFDerivAt_const x q).prodMk (hasFDerivAt_id q)
    exact (hd1.hasFDerivAt.comp q hd2).fderiv
  have hfd1 : ContDiff ℝ ((k - 1 : ℕ) : WithTop ℕ∞) hp := by
    have h1 : ContDiff ℝ ((k - 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ (Function.uncurry H)) := by
      refine hH.fderiv_right ?_
      exact_mod_cast (by omega : k - 1 + 1 ≤ k)
    exact inrL.contDiff.comp h1
  have hfd2 : ContDiff ℝ ((k - 2 : ℕ) : WithTop ℕ∞) (fderiv ℝ hp) := by
    refine hfd1.fderiv_right ?_
    exact_mod_cast (by omega : k - 2 + 1 ≤ k - 1)
  have hpdiff : Differentiable ℝ hp :=
    hfd1.differentiable (Nat.cast_ne_zero.mpr (by omega))
  let pre2 : ((Euc n × Euc n) →L[ℝ] (Euc n →L[ℝ] ℝ)) →L[ℝ]
      (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) :=
    compInrL n (Euc n →L[ℝ] ℝ)
  have heq : Function.uncurry (hessPP H) = fun z : Euc n × Euc n ↦ pre2 (fderiv ℝ hp z) := by
    ext z ξ η
    change hessPP H z.1 z.2 ξ η = pre2 (fderiv ℝ hp z) ξ η
    simp only [hessPP, pre2, compInrL_apply, ContinuousLinearMap.comp_apply]
    have hsub : (fun q ↦ fderiv ℝ (H z.1) q) = hp ∘ fun q ↦ (z.1, q) := by
      ext q v; simp [hhp_eq z.1 q]
    rw [hsub]
    have hd1 : DifferentiableAt ℝ hp (z.1, z.2) := hpdiff (z.1, z.2)
    have hd2 : HasFDerivAt (fun q : Euc n ↦ (z.1, q))
        (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)) z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    rw [(hd1.hasFDerivAt.comp z.2 hd2).fderiv]
    rfl
  rw [heq]
  exact pre2.contDiff.comp hfd2

/-! ### Assumptions A1, A2, and Modified Hamiltonians (Section 2.2) -/

/-- Assumption 1 (`\ref{A1}` in `GGKTZ_revised.tex:553-565`): `H` is `C²`, `H` and `D_p H` belong to
`BUC(ℝⁿ × B(0, R))` for every `R > 0`, and coercivity holds as `|p| → ∞`. -/
structure AssumpA1 {n : ℕ} (H : Euc n → Euc n → ℝ) : Prop where
  smooth : ContDiff ℝ 2 (Function.uncurry H)
  bounded_buc : ∀ R : ℝ, 0 < R →
    (∃ M ≥ 0, ∀ x p : Euc n, ‖p‖ < R → |H x p| ≤ M ∧ ‖gradP H x p‖ ≤ M) ∧
    UniformContinuousOn (Function.uncurry H) (univ ×ˢ ball (0 : Euc n) R) ∧
    UniformContinuousOn (Function.uncurry (gradP H)) (univ ×ˢ ball (0 : Euc n) R)
  coercive : 0 < n → ∀ M : ℝ, ∃ R > 0, ∀ x p : Euc n,
    R ≤ ‖p‖ → M ≤ (H x p) ^ 2 / (2 * (n : ℝ)) + ⟪gradX H x p, p⟫_ℝ

/-- Assumption 2 (`\ref{A2}` in `GGKTZ_revised.tex:581-593`): `H` is `C³`, and for every `R > 0`,
`H`, `D_p H`, and `D²_{pp} H` have finite `C¹` norms on `ℝⁿ × B(0, R)`. -/
structure AssumpA2 {n : ℕ} (H : Euc n → Euc n → ℝ) : Prop where
  smooth : ContDiff ℝ 3 (Function.uncurry H)
  local_C1_bound : ∀ R : ℝ, 0 < R → ∃ C ≥ 0, ∀ x p : Euc n, ‖p‖ < R →
    |H x p| ≤ C ∧
    ‖fderiv ℝ (Function.uncurry H) (x, p)‖ ≤ C ∧
    ‖gradP H x p‖ ≤ C ∧
    ‖fderiv ℝ (Function.uncurry (gradP H)) (x, p)‖ ≤ C ∧
    ‖hessPP H x p‖ ≤ C ∧
    ‖fderiv ℝ (Function.uncurry (hessPP H)) (x, p)‖ ≤ C

/-- Modified Hamiltonian satisfying `AssumpA2` and Eq. (2.4) (`GGKTZ_revised.tex:599-604`):
`‖D_p H‖_{C¹(ℝⁿ×ℝⁿ)} + ‖D²_{pp} H‖_{C¹(ℝⁿ×ℝⁿ)} < ∞`. -/
structure ModifiedHam {n : ℕ} (H : Euc n → Euc n → ℝ) : Prop where
  toAssumpA2 : AssumpA2 H
  gradP_C1_bound : ∃ M₁ ≥ 0, ∀ x p : Euc n,
    ‖gradP H x p‖ ≤ M₁ ∧ ‖fderiv ℝ (Function.uncurry (gradP H)) (x, p)‖ ≤ M₁
  hessPP_C1_bound : ∃ M₂ ≥ 0, ∀ x p : Euc n,
    ‖hessPP H x p‖ ≤ M₂ ∧ ‖fderiv ℝ (Function.uncurry (hessPP H)) (x, p)‖ ≤ M₂

/-! ### Smooth `p`-Cutoff Construction (Remark 2) -/

private def smulRightL (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (E →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] (E →L[ℝ] F) :=
  LinearMap.mkContinuous₂
    { toFun := fun φ ↦
        { toFun := fun v ↦ φ.smulRight v
          map_add' := fun v w ↦ by ext x; simp [smul_add]
          map_smul' := fun c v ↦ by ext x; simp [smul_smul, mul_comm] }
      map_add' := fun φ ψ ↦ by ext v x; simp [add_smul]
      map_smul' := fun c φ ↦ by ext v x; simp [smul_smul] }
    1 fun φ v ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        fun x ↦ by
          calc ‖φ.smulRight v x‖ = ‖φ x • v‖ := rfl
            _ = |φ x| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ (‖φ‖ * ‖x‖) * ‖v‖ := by
                gcongr; simpa [Real.norm_eq_abs] using φ.le_opNorm x
            _ = ‖φ‖ * ‖v‖ * ‖x‖ := by ring

@[simp]
private theorem smulRightL_apply (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E →L[ℝ] ℝ) (v : F) :
    smulRightL E F φ v = φ.smulRight v :=
  rfl

private theorem norm_fderiv_smul_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} {g : E → F} {z : E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    {A₀ A₁ B₀ B₁ : ℝ} (hA0 : |f z| ≤ A₀) (hA1 : ‖fderiv ℝ f z‖ ≤ A₁)
    (hB0 : ‖g z‖ ≤ B₀) (hB1 : ‖fderiv ℝ g z‖ ≤ B₁) (hA00 : 0 ≤ A₀) (_hB00 : 0 ≤ B₀) :
    ‖fderiv ℝ (fun y ↦ f y • g y) z‖ ≤ A₀ * B₁ + B₀ * A₁ := by
  rw [fderiv_fun_smul hf hg]
  calc ‖f z • fderiv ℝ g z + (fderiv ℝ f z).smulRight (g z)‖
      ≤ ‖f z • fderiv ℝ g z‖ + ‖(fderiv ℝ f z).smulRight (g z)‖ := norm_add_le _ _
    _ ≤ |f z| * ‖fderiv ℝ g z‖ + ‖fderiv ℝ f z‖ * ‖g z‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun h ↦ by
            calc ‖(fderiv ℝ f z).smulRight (g z) h‖ = |fderiv ℝ f z h| * ‖g z‖ := by
                  simp [norm_smul, Real.norm_eq_abs]
              _ ≤ (‖fderiv ℝ f z‖ * ‖h‖) * ‖g z‖ := by
                  gcongr; simpa [Real.norm_eq_abs] using (fderiv ℝ f z).le_opNorm h
              _ = ‖fderiv ℝ f z‖ * ‖g z‖ * ‖h‖ := by ring
    _ ≤ A₀ * B₁ + A₁ * B₀ :=
        add_le_add (mul_le_mul hA0 hB1 (norm_nonneg _) hA00)
          (mul_le_mul hA1 hB0 (norm_nonneg _) ((norm_nonneg _).trans hA1))
    _ = A₀ * B₁ + B₀ * A₁ := by ring

private theorem norm_fderiv_bilinear_le {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} {z : E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ‖fderiv ℝ (fun y ↦ B (f y) (g y)) z‖ ≤
      ‖B‖ * (‖f z‖ * ‖fderiv ℝ g z‖ + ‖g z‖ * ‖fderiv ℝ f z‖) := by
  have hfderiv : fderiv ℝ (fun y ↦ B (f y) (g y)) z =
      (B (f z)).comp (fderiv ℝ g z) + (B.flip (g z)).comp (fderiv ℝ f z) := by
    have hd0 := (B.isBoundedBilinearMap.hasFDerivAt (f z, g z)).comp z
      (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
    have hd2 : HasFDerivAt (fun y ↦ B (f y) (g y))
        ((B (f z)).comp (fderiv ℝ g z) + (B.flip (g z)).comp (fderiv ℝ f z)) z := by
      refine HasFDerivAt.congr_fderiv hd0 ?_
      ext h
      simp
    exact hd2.fderiv
  rw [hfderiv]
  calc ‖(B (f z)).comp (fderiv ℝ g z) + (B.flip (g z)).comp (fderiv ℝ f z)‖
      ≤ ‖(B (f z)).comp (fderiv ℝ g z)‖ + ‖(B.flip (g z)).comp (fderiv ℝ f z)‖ :=
        norm_add_le _ _
    _ ≤ ‖B (f z)‖ * ‖fderiv ℝ g z‖ + ‖B.flip (g z)‖ * ‖fderiv ℝ f z‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ (‖B‖ * ‖f z‖) * ‖fderiv ℝ g z‖ + (‖B.flip‖ * ‖g z‖) * ‖fderiv ℝ f z‖ := by
        gcongr
        · exact B.le_opNorm _
        · exact B.flip.le_opNorm _
    _ = ‖B‖ * (‖f z‖ * ‖fderiv ℝ g z‖ + ‖g z‖ * ‖fderiv ℝ f z‖) := by
        rw [ContinuousLinearMap.opNorm_flip]; ring

private theorem modifiedHam_vanish {n : ℕ} (H : Euc n → Euc n → ℝ) (ψ : ContDiffBump (0 : Euc n))
    (x p : Euc n) (hp : ψ.rOut < ‖p‖) :
    let H_mod : Euc n → Euc n → ℝ := fun y q ↦ ψ q * H y q
    |H_mod x p| = 0 ∧
    ‖fderiv ℝ (Function.uncurry H_mod) (x, p)‖ = 0 ∧
    ‖gradP H_mod x p‖ = 0 ∧
    ‖fderiv ℝ (Function.uncurry (gradP H_mod)) (x, p)‖ = 0 ∧
    ‖hessPP H_mod x p‖ = 0 ∧
    ‖fderiv ℝ (Function.uncurry (hessPP H_mod)) (x, p)‖ = 0 := by
  intro H_mod
  let r : ℝ := ‖p‖ - ψ.rOut
  have hr : 0 < r := sub_pos.mpr hp
  have hU_open : IsOpen ((univ : Set (Euc n)) ×ˢ ball p r) := isOpen_univ.prod isOpen_ball
  have hU_zero : ∀ z ∈ (univ : Set (Euc n)) ×ˢ ball p r, Function.uncurry H_mod z = 0 := by
    rintro ⟨y, q⟩ ⟨_, hq⟩
    have hq_norm : ψ.rOut < ‖q‖ := by
      dsimp only at hq
      rw [mem_ball_iff_norm] at hq
      have hq' : ‖p - q‖ < r := by simpa [norm_sub_rev] using hq
      linarith [norm_sub_norm_le p q]
    have hnsupp : q ∉ Function.support (ψ : Euc n → ℝ) := by
      rw [ψ.support_eq, mem_ball_iff_norm, sub_zero, not_lt]
      exact hq_norm.le
    simp [H_mod, Function.notMem_support.mp hnsupp]
  have hz_in : (x, p) ∈ (univ : Set (Euc n)) ×ˢ ball p r := ⟨trivial, mem_ball_self hr⟩
  have hev : Function.uncurry H_mod =ᶠ[𝓝 (x, p)] 0 :=
    Filter.eventually_of_mem (hU_open.mem_nhds hz_in) fun z hz ↦ hU_zero z hz
  have hev_gp : Function.uncurry (gradP H_mod) =ᶠ[𝓝 (x, p)] 0 := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hz_in) fun ⟨y, q⟩ ⟨_, hqb⟩ ↦ ?_
    have hq' : H_mod y =ᶠ[𝓝 q] 0 := by
      have hsub : ball q (r - ‖q - p‖) ⊆ ball p r := fun w hw ↦ by
        simp only [mem_ball, dist_eq_norm] at hw hqb ⊢
        calc ‖w - p‖ = ‖(w - q) + (q - p)‖ := by abel_nf
          _ ≤ ‖w - q‖ + ‖q - p‖ := norm_add_le _ _
          _ < r := by linarith
      refine Filter.eventually_of_mem
        (isOpen_ball.mem_nhds (mem_ball_self (sub_pos.mpr hqb))) fun w hw ↦ ?_
      exact hU_zero (y, w) ⟨trivial, hsub hw⟩
    simp [gradP, hq'.fderiv_eq]
  have hev_hp : Function.uncurry (hessPP H_mod) =ᶠ[𝓝 (x, p)] 0 := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hz_in) fun ⟨y, q⟩ ⟨_, hqb⟩ ↦ ?_
    have hq' : (fun w ↦ fderiv ℝ (H_mod y) w) =ᶠ[𝓝 q] 0 := by
      have hsub : ball q (r - ‖q - p‖) ⊆ ball p r := fun w hw ↦ by
        simp only [mem_ball, dist_eq_norm] at hw hqb ⊢
        calc ‖w - p‖ = ‖(w - q) + (q - p)‖ := by abel_nf
          _ ≤ ‖w - q‖ + ‖q - p‖ := norm_add_le _ _
          _ < r := by linarith
      refine Filter.eventually_of_mem
        (isOpen_ball.mem_nhds (mem_ball_self (sub_pos.mpr hqb))) fun w hw ↦ ?_
      have hw' : H_mod y =ᶠ[𝓝 w] 0 := by
        refine Filter.eventually_of_mem
          (isOpen_ball.mem_nhds (mem_ball_self (sub_pos.mpr hw))) fun u hu ↦ ?_
        exact hU_zero (y, u) ⟨trivial, hsub <| by
          simp only [mem_ball, dist_eq_norm] at hu hw ⊢
          calc ‖u - q‖ = ‖(u - w) + (w - q)‖ := by abel_nf
            _ ≤ ‖u - w‖ + ‖w - q‖ := norm_add_le _ _
            _ < r - ‖q - p‖ := by linarith⟩
      simp [hw'.fderiv_eq]
    simp [hessPP, hq'.fderiv_eq]
  refine ⟨by simpa using congrArg abs hev.eq_of_nhds,
    by simp [hev.fderiv_eq],
    by simpa using congrArg norm hev_gp.eq_of_nhds,
    by simp [hev_gp.fderiv_eq],
    by simpa using congrArg norm hev_hp.eq_of_nhds,
    by simp [hev_hp.fderiv_eq]⟩

private theorem norm_fderiv_comp_snd_le {n : ℕ} {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (g : Euc n → E') (z : Euc n × Euc n) (hg : DifferentiableAt ℝ g z.2) :
    ‖fderiv ℝ (fun w : Euc n × Euc n ↦ g w.2) z‖ ≤ ‖fderiv ℝ g z.2‖ := by
  have heq : fderiv ℝ (fun w : Euc n × Euc n ↦ g w.2) z =
      (fderiv ℝ g z.2).comp (ContinuousLinearMap.snd ℝ (Euc n) (Euc n)) :=
    (hg.hasFDerivAt.comp z (hasFDerivAt_snd)).fderiv
  rw [heq]
  have hsnd : ‖ContinuousLinearMap.snd ℝ (Euc n) (Euc n)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      simp [Prod.norm_def, one_mul]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hsnd)

private theorem modifiedHam_val_grad_bound_on_ball {n : ℕ} {H : Euc n → Euc n → ℝ}
    (hH : AssumpA2 H) (ψ : ContDiffBump (0 : Euc n)) {Bψ CH : ℝ}
    (hBψ0 : 0 ≤ Bψ) (hCH0 : 0 ≤ CH) (x p : Euc n)
    (hH0 : |H x p| ≤ CH) (hH1 : ‖fderiv ℝ (Function.uncurry H) (x, p)‖ ≤ CH)
    (hGp0 : ‖gradP H x p‖ ≤ CH) (hGp1 : ‖fderiv ℝ (Function.uncurry (gradP H)) (x, p)‖ ≤ CH)
    (hb0 : |ψ p| ≤ Bψ) (hb1 : ‖fderiv ℝ (ψ : Euc n → ℝ) p‖ ≤ Bψ)
    (hb2 : ‖fderiv ℝ (fun q ↦ fderiv ℝ (ψ : Euc n → ℝ) q) p‖ ≤ Bψ) :
    let H_mod : Euc n → Euc n → ℝ := fun y q ↦ ψ q * H y q
    |H_mod x p| ≤ 8 * (Bψ + 1) * (CH + 1) ∧
    ‖fderiv ℝ (Function.uncurry H_mod) (x, p)‖ ≤ 8 * (Bψ + 1) * (CH + 1) ∧
    ‖gradP H_mod x p‖ ≤ 8 * (Bψ + 1) * (CH + 1) ∧
    ‖fderiv ℝ (Function.uncurry (gradP H_mod)) (x, p)‖ ≤ 8 * (Bψ + 1) * (CH + 1) := by
  intro H_mod
  have hBCH : Bψ * CH ≤ (Bψ + 1) * (CH + 1) := by gcongr <;> linarith
  have hP0 : 0 ≤ (Bψ + 1) * (CH + 1) := by positivity
  have h0BCH : 0 ≤ Bψ * CH := mul_nonneg hBψ0 hCH0
  have hcm : CH * Bψ = Bψ * CH := mul_comm _ _
  have hψ_smooth3 : ContDiff ℝ 3 (ψ : Euc n → ℝ) := ψ.contDiff
  have hψ_diff1 : ContDiff ℝ 2 (fderiv ℝ (ψ : Euc n → ℝ)) :=
    hψ_smooth3.fderiv_right (by norm_num)
  have hH_diff : Differentiable ℝ (Function.uncurry H) := hH.smooth.differentiable (by positivity)
  have hgradP_diff : Differentiable ℝ (Function.uncurry (gradP H)) :=
    (contDiff_gradP (k := 3) (by norm_num) hH.smooth).differentiable (by positivity)
  let ψ₂ : Euc n × Euc n → ℝ := fun z ↦ ψ z.2
  let ψ'₂ : Euc n × Euc n → (Euc n →L[ℝ] ℝ) := fun z ↦ fderiv ℝ (ψ : Euc n → ℝ) z.2
  let gradψ₂ : Euc n × Euc n → Euc n := fun z ↦ covectorToEucL n (ψ'₂ z)
  have hψ₂_da : DifferentiableAt ℝ ψ₂ (x, p) :=
    (hψ_smooth3.comp contDiff_snd).differentiable (by positivity) (x, p)
  have hψ'₂_da : DifferentiableAt ℝ ψ'₂ (x, p) :=
    (hψ_diff1.comp contDiff_snd).differentiable (by positivity) (x, p)
  have hgradψ₂_da : DifferentiableAt ℝ gradψ₂ (x, p) :=
    (covectorToEucL n).differentiableAt.comp _ hψ'₂_da
  have hval : |H_mod x p| ≤ 8 * (Bψ + 1) * (CH + 1) := by
    calc |ψ p * H x p| = |ψ p| * |H x p| := abs_mul _ _
      _ ≤ Bψ * CH := by gcongr
      _ ≤ 8 * (Bψ + 1) * (CH + 1) := by linarith
  have hfd : ‖fderiv ℝ (Function.uncurry H_mod) (x, p)‖ ≤ 8 * (Bψ + 1) * (CH + 1) := by
    have hψ₂_d := norm_fderiv_comp_snd_le (ψ : Euc n → ℝ) (x, p)
      (hψ_smooth3.differentiable (by positivity) p)
    have h1 : ‖fderiv ℝ (fun z : Euc n × Euc n ↦ ψ₂ z • Function.uncurry H z) (x, p)‖ ≤
        Bψ * CH + CH * Bψ :=
      norm_fderiv_smul_le hψ₂_da (hH_diff (x, p)) hb0 (hψ₂_d.trans hb1)
        (by simpa [Real.norm_eq_abs] using hH0) hH1 hBψ0 hCH0
    have heq_f : Function.uncurry H_mod = fun z : Euc n × Euc n ↦ ψ₂ z • Function.uncurry H z :=
      rfl
    rw [heq_f]
    linarith
  have hgradP_eq : ∀ y q : Euc n,
      gradP H_mod y q = ψ₂ (y, q) • gradP H y q + Function.uncurry H (y, q) • gradψ₂ (y, q) :=
    fun y q ↦ by
      have h1 : H_mod y = fun r ↦ ψ r * H y r := rfl
      have hdψ : DifferentiableAt ℝ (ψ : Euc n → ℝ) q :=
        hψ_smooth3.differentiable (by positivity) q
      have hdH : DifferentiableAt ℝ (H y) q :=
        (hH_diff.comp (differentiable_const y |>.prodMk differentiable_id)) q
      have hf : fderiv ℝ (H_mod y) q =
          ψ q • fderiv ℝ (H y) q + H y q • fderiv ℝ (ψ : Euc n → ℝ) q := by
        rw [h1]
        simpa using fderiv_fun_mul' hdψ hdH
      simp only [gradP, hf, map_add, map_smul, ψ₂, gradψ₂, ψ'₂, Function.uncurry_apply_pair]
  have hgp0 : ‖gradP H_mod x p‖ ≤ 8 * (Bψ + 1) * (CH + 1) := by
    rw [hgradP_eq x p]
    calc ‖ψ p • gradP H x p + H x p • gradψ₂ (x, p)‖
        ≤ ‖ψ p • gradP H x p‖ + ‖H x p • gradψ₂ (x, p)‖ := norm_add_le _ _
      _ = |ψ p| * ‖gradP H x p‖ + |H x p| * ‖fderiv ℝ (ψ : Euc n → ℝ) p‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            show ‖gradψ₂ (x, p)‖ = ‖fderiv ℝ (ψ : Euc n → ℝ) p‖ from norm_covectorToEucL _]
      _ ≤ Bψ * CH + CH * Bψ := by gcongr
      _ ≤ 8 * (Bψ + 1) * (CH + 1) := by linarith
  have hgp1 : ‖fderiv ℝ (Function.uncurry (gradP H_mod)) (x, p)‖ ≤ 8 * (Bψ + 1) * (CH + 1) := by
    have heq_fn : Function.uncurry (gradP H_mod) =
        (fun z ↦ ψ₂ z • gradP H z.1 z.2) + (fun z ↦ Function.uncurry H z • gradψ₂ z) := by
      funext z
      exact hgradP_eq z.1 z.2
    have hda1 : DifferentiableAt ℝ (fun z : Euc n × Euc n ↦ ψ₂ z • gradP H z.1 z.2) (x, p) :=
      hψ₂_da.smul (hgradP_diff (x, p))
    have hda2 : DifferentiableAt ℝ (fun z : Euc n × Euc n ↦ Function.uncurry H z • gradψ₂ z)
        (x, p) := (hH_diff (x, p)).smul hgradψ₂_da
    rw [heq_fn, fderiv_add hda1 hda2]
    have hψ₂_d := norm_fderiv_comp_snd_le (ψ : Euc n → ℝ) (x, p)
      (hψ_smooth3.differentiable (by positivity) p)
    have hgradψ₂_d : ‖fderiv ℝ gradψ₂ (x, p)‖ ≤ Bψ := by
      have hcomp : gradψ₂ = (covectorToEucL n) ∘ ψ'₂ := rfl
      have hfd_c := ((covectorToEucL n).hasFDerivAt.comp (x, p) hψ'₂_da.hasFDerivAt).fderiv
      rw [hcomp, hfd_c]
      have hnorm_c : ‖covectorToEucL n‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ by
          rw [norm_covectorToEucL, one_mul]
      calc ‖(covectorToEucL n).comp (fderiv ℝ ψ'₂ (x, p))‖
          ≤ ‖covectorToEucL n‖ * ‖fderiv ℝ ψ'₂ (x, p)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖fderiv ℝ ψ'₂ (x, p)‖ := by gcongr
        _ = ‖fderiv ℝ ψ'₂ (x, p)‖ := one_mul _
        _ ≤ Bψ := (norm_fderiv_comp_snd_le (fderiv ℝ (ψ : Euc n → ℝ)) (x, p)
            (hψ_diff1.differentiable (by positivity) p)).trans hb2
    have hpart1 : ‖fderiv ℝ (fun z : Euc n × Euc n ↦ ψ₂ z • gradP H z.1 z.2) (x, p)‖ ≤
        Bψ * CH + CH * Bψ :=
      norm_fderiv_smul_le hψ₂_da (hgradP_diff (x, p)) hb0 (hψ₂_d.trans hb1)
        hGp0 hGp1 hBψ0 hCH0
    have hpart2 : ‖fderiv ℝ (fun z : Euc n × Euc n ↦ Function.uncurry H z • gradψ₂ z) (x, p)‖ ≤
        CH * Bψ + Bψ * CH :=
      norm_fderiv_smul_le (hH_diff (x, p)) hgradψ₂_da hH0 hH1
        (by
          rw [show ‖gradψ₂ (x, p)‖ = ‖fderiv ℝ (ψ : Euc n → ℝ) p‖ from norm_covectorToEucL _]
          exact hb1)
        hgradψ₂_d hCH0 hBψ0
    calc ‖fderiv ℝ (fun z : Euc n × Euc n ↦ ψ₂ z • gradP H z.1 z.2) (x, p) +
          fderiv ℝ (fun z : Euc n × Euc n ↦ Function.uncurry H z • gradψ₂ z) (x, p)‖
        ≤ _ + _ := norm_add_le _ _
      _ ≤ (Bψ * CH + CH * Bψ) + (CH * Bψ + Bψ * CH) := add_le_add hpart1 hpart2
      _ ≤ 8 * (Bψ + 1) * (CH + 1) := by linarith
  exact ⟨hval, hfd, hgp0, hgp1⟩

private theorem modifiedHam_hessPP_bound_on_ball {n : ℕ} {H : Euc n → Euc n → ℝ}
    (hH : AssumpA2 H) (ψ : ContDiffBump (0 : Euc n)) {Bψ CH : ℝ}
    (hBψ0 : 0 ≤ Bψ) (hCH0 : 0 ≤ CH) (x p : Euc n)
    (hH0 : |H x p| ≤ CH) (hH1 : ‖fderiv ℝ (Function.uncurry H) (x, p)‖ ≤ CH)
    (hGp0 : ‖gradP H x p‖ ≤ CH) (hGp1 : ‖fderiv ℝ (Function.uncurry (gradP H)) (x, p)‖ ≤ CH)
    (hHs0 : ‖hessPP H x p‖ ≤ CH) (hHs1 : ‖fderiv ℝ (Function.uncurry (hessPP H)) (x, p)‖ ≤ CH)
    (hb0 : |ψ p| ≤ Bψ) (hb1 : ‖fderiv ℝ (ψ : Euc n → ℝ) p‖ ≤ Bψ)
    (hb2 : ‖fderiv ℝ (fun q ↦ fderiv ℝ (ψ : Euc n → ℝ) q) p‖ ≤ Bψ)
    (hb3 : ‖fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ fderiv ℝ (ψ : Euc n → ℝ) r) q) p‖ ≤ Bψ) :
    let H_mod : Euc n → Euc n → ℝ := fun y q ↦ ψ q * H y q
    ‖hessPP H_mod x p‖ ≤ 8 * (Bψ + 1) * (CH + 1) ∧
    ‖fderiv ℝ (Function.uncurry (hessPP H_mod)) (x, p)‖ ≤ 8 * (Bψ + 1) * (CH + 1) := by
  intro H_mod
  have hBCH : Bψ * CH ≤ (Bψ + 1) * (CH + 1) := by gcongr <;> linarith
  have hP0 : 0 ≤ (Bψ + 1) * (CH + 1) := by positivity
  have h0BCH : 0 ≤ Bψ * CH := mul_nonneg hBψ0 hCH0
  have hcm : CH * Bψ = Bψ * CH := mul_comm _ _
  have hψ_smooth3 : ContDiff ℝ 3 (ψ : Euc n → ℝ) := ψ.contDiff
  have hψ_diff1 : ContDiff ℝ 2 (fderiv ℝ (ψ : Euc n → ℝ)) :=
    hψ_smooth3.fderiv_right (by norm_num)
  have hψ_diff2 : ContDiff ℝ 1 (fderiv ℝ (fun q ↦ fderiv ℝ (ψ : Euc n → ℝ) q)) :=
    hψ_diff1.fderiv_right (by norm_num)
  have hH_diff : Differentiable ℝ (Function.uncurry H) := hH.smooth.differentiable (by positivity)
  have hgradP_diff : Differentiable ℝ (Function.uncurry (gradP H)) :=
    (contDiff_gradP (k := 3) (by norm_num) hH.smooth).differentiable (by positivity)
  have hhessPP_diff : Differentiable ℝ (Function.uncurry (hessPP H)) :=
    (contDiff_hessPP (k := 3) (by norm_num) hH.smooth).differentiable (by positivity)
  let ψ₂ : Euc n × Euc n → ℝ := fun z ↦ ψ z.2
  let ψ'₂ : Euc n × Euc n → (Euc n →L[ℝ] ℝ) := fun z ↦ fderiv ℝ (ψ : Euc n → ℝ) z.2
  let ψ''₂ : Euc n × Euc n → (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) :=
    fun z ↦ fderiv ℝ (fun q ↦ fderiv ℝ (ψ : Euc n → ℝ) q) z.2
  let Hp : Euc n × Euc n → (Euc n →L[ℝ] ℝ) := fun z ↦ innerSL ℝ (gradP H z.1 z.2)
  have hHp_eq : ∀ y q : Euc n, fderiv ℝ (H y) q = Hp (y, q) := fun y q ↦ by
    ext ξ
    simp [Hp, inner_gradP]
  have hψ₂_da : DifferentiableAt ℝ ψ₂ (x, p) :=
    (hψ_smooth3.comp contDiff_snd).differentiable (by positivity) (x, p)
  have hψ'₂_da : DifferentiableAt ℝ ψ'₂ (x, p) :=
    (hψ_diff1.comp contDiff_snd).differentiable (by positivity) (x, p)
  have hψ''₂_da : DifferentiableAt ℝ ψ''₂ (x, p) :=
    (hψ_diff2.comp contDiff_snd).differentiable (by positivity) (x, p)
  have hHp_da : DifferentiableAt ℝ Hp (x, p) :=
    (innerSL ℝ (E := Euc n)).differentiableAt.comp _ (hgradP_diff (x, p))
  have hhessPP_eq : ∀ y q : Euc n, hessPP H_mod y q =
      ψ₂ (y, q) • hessPP H y q +
        smulRightL (Euc n) (Euc n →L[ℝ] ℝ) (ψ'₂ (y, q)) (Hp (y, q)) +
        smulRightL (Euc n) (Euc n →L[ℝ] ℝ) (Hp (y, q)) (ψ'₂ (y, q)) +
        Function.uncurry H (y, q) • ψ''₂ (y, q) := fun y q ↦ by
    let f_mod : Euc n → (Euc n →L[ℝ] ℝ) := fun r ↦
      ψ r • Hp (y, r) + H y r • fderiv ℝ (ψ : Euc n → ℝ) r
    have hf_eq : (fun r ↦ fderiv ℝ (H_mod y) r) = f_mod := by
      ext r ξ
      have h1 : H_mod y = fun s ↦ ψ s * H y s := rfl
      have hdψ : DifferentiableAt ℝ (ψ : Euc n → ℝ) r :=
        hψ_smooth3.differentiable (by positivity) r
      have hdH : DifferentiableAt ℝ (H y) r :=
        (hH_diff.comp (differentiable_const y |>.prodMk differentiable_id)) r
      have hf : fderiv ℝ (H_mod y) r =
          ψ r • fderiv ℝ (H y) r + H y r • fderiv ℝ (ψ : Euc n → ℝ) r := by
        rw [h1]
        simpa using fderiv_fun_mul' hdψ hdH
      simp [f_mod, hf, hHp_eq]
    have hd_ψ : DifferentiableAt ℝ (ψ : Euc n → ℝ) q :=
      hψ_smooth3.differentiable (by positivity) q
    have hd_H : DifferentiableAt ℝ (H y) q :=
      (hH_diff.comp (differentiable_const y |>.prodMk differentiable_id)) q
    have hd_ψ' : DifferentiableAt ℝ (fderiv ℝ (ψ : Euc n → ℝ)) q :=
      hψ_diff1.differentiable (by positivity) q
    have hd_Hp : DifferentiableAt ℝ (fun r ↦ Hp (y, r)) q :=
      ((innerSL ℝ (E := Euc n)).differentiableAt.comp (y, q) (hgradP_diff (y, q))).comp q
        ((differentiableAt_const y).prodMk differentiableAt_id)
    have hd1 : DifferentiableAt ℝ (fun r ↦ ψ r • Hp (y, r)) q := hd_ψ.smul hd_Hp
    have hd2 : DifferentiableAt ℝ (fun r ↦ H y r • fderiv ℝ (ψ : Euc n → ℝ) r) q :=
      hd_H.smul hd_ψ'
    have hhes1 : fderiv ℝ (fun r ↦ ψ r • Hp (y, r)) q =
        ψ q • hessPP H y q + (fderiv ℝ (ψ : Euc n → ℝ) q).smulRight (Hp (y, q)) := by
      rw [fderiv_fun_smul hd_ψ hd_Hp]
      congr 1
      have : (fun r ↦ Hp (y, r)) = fun r ↦ fderiv ℝ (H y) r := by
        ext r ξ; simp [hHp_eq]
      simp [hessPP, this]
    have hhes2 : fderiv ℝ (fun r ↦ H y r • fderiv ℝ (ψ : Euc n → ℝ) r) q =
        H y q • ψ''₂ (y, q) + (Hp (y, q)).smulRight (fderiv ℝ (ψ : Euc n → ℝ) q) := by
      rw [fderiv_fun_smul hd_H hd_ψ', hHp_eq y q]
    simp only [hessPP, hf_eq, f_mod]
    rw [fderiv_fun_add hd1 hd2, hhes1, hhes2]
    simp only [hessPP, ψ₂, ψ'₂, ψ''₂, smulRightL_apply, Function.uncurry_apply_pair]
    abel
  have hsr_norm : ‖smulRightL (Euc n) (Euc n →L[ℝ] ℝ)‖ ≤ 1 :=
    LinearMap.mkContinuous₂_norm_le _ zero_le_one _
  have hHp0 : ‖Hp (x, p)‖ ≤ CH := by
    rw [← hHp_eq x p, ← norm_gradP]; exact hGp0
  have hhs0 : ‖hessPP H_mod x p‖ ≤ 8 * (Bψ + 1) * (CH + 1) := by
    rw [hhessPP_eq x p]
    have hb0' : ‖ψ p‖ ≤ Bψ := by simpa [Real.norm_eq_abs] using hb0
    have hh0' : ‖H x p‖ ≤ CH := by simpa [Real.norm_eq_abs] using hH0
    have htri : ‖ψ₂ (x, p) • hessPP H x p +
          smulRightL (Euc n) (Euc n →L[ℝ] ℝ) (ψ'₂ (x, p)) (Hp (x, p)) +
          smulRightL (Euc n) (Euc n →L[ℝ] ℝ) (Hp (x, p)) (ψ'₂ (x, p)) +
          Function.uncurry H (x, p) • ψ''₂ (x, p)‖
        ≤ ‖ψ₂ (x, p) • hessPP H x p‖ +
            ‖smulRightL (Euc n) (Euc n →L[ℝ] ℝ) (ψ'₂ (x, p)) (Hp (x, p))‖ +
            ‖smulRightL (Euc n) (Euc n →L[ℝ] ℝ) (Hp (x, p)) (ψ'₂ (x, p))‖ +
            ‖Function.uncurry H (x, p) • ψ''₂ (x, p)‖ := by
      have h12 := norm_add_le (ψ₂ (x, p) • hessPP H x p)
        (smulRightL (Euc n) (Euc n →L[ℝ] ℝ) (ψ'₂ (x, p)) (Hp (x, p)))
      have h123 := norm_add_le (ψ₂ (x, p) • hessPP H x p +
        smulRightL (Euc n) (Euc n →L[ℝ] ℝ) (ψ'₂ (x, p)) (Hp (x, p)))
        (smulRightL (Euc n) (Euc n →L[ℝ] ℝ) (Hp (x, p)) (ψ'₂ (x, p)))
      have h1234 := norm_add_le (ψ₂ (x, p) • hessPP H x p +
        smulRightL (Euc n) (Euc n →L[ℝ] ℝ) (ψ'₂ (x, p)) (Hp (x, p)) +
        smulRightL (Euc n) (Euc n →L[ℝ] ℝ) (Hp (x, p)) (ψ'₂ (x, p)))
        (Function.uncurry H (x, p) • ψ''₂ (x, p))
      linarith
    have h1 : ‖ψ₂ (x, p) • hessPP H x p‖ ≤ Bψ * CH := by
      rw [norm_smul]; exact mul_le_mul hb0' hHs0 (norm_nonneg _) hBψ0
    have h2 : ‖smulRightL (Euc n) (Euc n →L[ℝ] ℝ) (ψ'₂ (x, p)) (Hp (x, p))‖ ≤ Bψ * CH := by
      refine (smulRightL (Euc n) (Euc n →L[ℝ] ℝ)).le_opNorm₂ _ _ |>.trans ?_
      calc ‖smulRightL (Euc n) (Euc n →L[ℝ] ℝ)‖ * ‖ψ'₂ (x, p)‖ * ‖Hp (x, p)‖
          ≤ 1 * Bψ * CH := by gcongr
        _ = Bψ * CH := by ring
    have h3 : ‖smulRightL (Euc n) (Euc n →L[ℝ] ℝ) (Hp (x, p)) (ψ'₂ (x, p))‖ ≤ CH * Bψ := by
      refine (smulRightL (Euc n) (Euc n →L[ℝ] ℝ)).le_opNorm₂ _ _ |>.trans ?_
      calc ‖smulRightL (Euc n) (Euc n →L[ℝ] ℝ)‖ * ‖Hp (x, p)‖ * ‖ψ'₂ (x, p)‖
          ≤ 1 * CH * Bψ := by gcongr
        _ = CH * Bψ := by ring
    have h4 : ‖Function.uncurry H (x, p) • ψ''₂ (x, p)‖ ≤ CH * Bψ := by
      rw [norm_smul]; exact mul_le_mul hh0' hb2 (norm_nonneg _) hCH0
    linarith
  have hhs1 : ‖fderiv ℝ (Function.uncurry (hessPP H_mod)) (x, p)‖ ≤ 8 * (Bψ + 1) * (CH + 1) := by
    let t1 : Euc n × Euc n → (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) := fun z ↦ ψ₂ z • hessPP H z.1 z.2
    let t2 : Euc n × Euc n → (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) :=
      fun z ↦ smulRightL (Euc n) (Euc n →L[ℝ] ℝ) (ψ'₂ z) (Hp z)
    let t3 : Euc n × Euc n → (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) :=
      fun z ↦ smulRightL (Euc n) (Euc n →L[ℝ] ℝ) (Hp z) (ψ'₂ z)
    let t4 : Euc n × Euc n → (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) :=
      fun z ↦ Function.uncurry H z • ψ''₂ z
    have heq_hs : Function.uncurry (hessPP H_mod) = t1 + t2 + t3 + t4 := by
      funext z
      exact hhessPP_eq z.1 z.2
    have hdt1 : DifferentiableAt ℝ t1 (x, p) := hψ₂_da.smul (hhessPP_diff (x, p))
    have hdt2 : DifferentiableAt ℝ t2 (x, p) :=
      ((smulRightL (Euc n) (Euc n →L[ℝ] ℝ)).hasFDerivAt_of_bilinear
        hψ'₂_da.hasFDerivAt hHp_da.hasFDerivAt).differentiableAt
    have hdt3 : DifferentiableAt ℝ t3 (x, p) :=
      ((smulRightL (Euc n) (Euc n →L[ℝ] ℝ)).hasFDerivAt_of_bilinear
        hHp_da.hasFDerivAt hψ'₂_da.hasFDerivAt).differentiableAt
    have hdt4 : DifferentiableAt ℝ t4 (x, p) := (hH_diff (x, p)).smul hψ''₂_da
    rw [heq_hs, fderiv_add ((hdt1.add hdt2).add hdt3) hdt4,
      fderiv_add (hdt1.add hdt2) hdt3, fderiv_add hdt1 hdt2]
    have hψ₂_d := norm_fderiv_comp_snd_le (ψ : Euc n → ℝ) (x, p)
      (hψ_smooth3.differentiable (by positivity) p)
    have hψ'₂_d : ‖fderiv ℝ ψ'₂ (x, p)‖ ≤ Bψ :=
      (norm_fderiv_comp_snd_le (fderiv ℝ (ψ : Euc n → ℝ)) (x, p)
        (hψ_diff1.differentiable (by positivity) p)).trans hb2
    have hψ''₂_d : ‖fderiv ℝ ψ''₂ (x, p)‖ ≤ Bψ :=
      (norm_fderiv_comp_snd_le (fderiv ℝ (fun q ↦ fderiv ℝ (ψ : Euc n → ℝ) q)) (x, p)
        (hψ_diff2.differentiable (by positivity) p)).trans hb3
    have hHp_d : ‖fderiv ℝ Hp (x, p)‖ ≤ CH := by
      have hcomp : Hp = (innerSL ℝ (E := Euc n)) ∘ Function.uncurry (gradP H) := rfl
      have hfd_hp := ((innerSL ℝ (E := Euc n)).hasFDerivAt.comp (x, p)
        (hgradP_diff (x, p)).hasFDerivAt).fderiv
      rw [hcomp, hfd_hp]
      have hin : ‖(innerSL ℝ (E := Euc n))‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
          simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v w
      calc ‖(innerSL ℝ (E := Euc n)).comp (fderiv ℝ (Function.uncurry (gradP H)) (x, p))‖
          ≤ ‖innerSL ℝ (E := Euc n)‖ * ‖fderiv ℝ (Function.uncurry (gradP H)) (x, p)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * CH := by gcongr
        _ = CH := one_mul _
    have ht1_bd : ‖fderiv ℝ t1 (x, p)‖ ≤ Bψ * CH + CH * Bψ :=
      norm_fderiv_smul_le hψ₂_da (hhessPP_diff (x, p)) hb0 (hψ₂_d.trans hb1)
        hHs0 hHs1 hBψ0 hCH0
    have ht2_bd : ‖fderiv ℝ t2 (x, p)‖ ≤ Bψ * CH + CH * Bψ := by
      refine (norm_fderiv_bilinear_le (smulRightL (Euc n) (Euc n →L[ℝ] ℝ))
        hψ'₂_da hHp_da).trans ?_
      calc ‖smulRightL (Euc n) (Euc n →L[ℝ] ℝ)‖ * (‖ψ'₂ (x, p)‖ * ‖fderiv ℝ Hp (x, p)‖ +
            ‖Hp (x, p)‖ * ‖fderiv ℝ ψ'₂ (x, p)‖)
          ≤ 1 * (Bψ * CH + CH * Bψ) := by gcongr
        _ = Bψ * CH + CH * Bψ := one_mul _
    have ht3_bd : ‖fderiv ℝ t3 (x, p)‖ ≤ CH * Bψ + Bψ * CH := by
      refine (norm_fderiv_bilinear_le (smulRightL (Euc n) (Euc n →L[ℝ] ℝ))
        hHp_da hψ'₂_da).trans ?_
      calc ‖smulRightL (Euc n) (Euc n →L[ℝ] ℝ)‖ * (‖Hp (x, p)‖ * ‖fderiv ℝ ψ'₂ (x, p)‖ +
            ‖ψ'₂ (x, p)‖ * ‖fderiv ℝ Hp (x, p)‖)
          ≤ 1 * (CH * Bψ + Bψ * CH) := by gcongr
        _ = CH * Bψ + Bψ * CH := one_mul _
    have ht4_bd : ‖fderiv ℝ t4 (x, p)‖ ≤ CH * Bψ + Bψ * CH :=
      norm_fderiv_smul_le (hH_diff (x, p)) hψ''₂_da hH0 hH1 hb2 hψ''₂_d hCH0 hBψ0
    have htri' := norm_add_le (fderiv ℝ t1 (x, p) + fderiv ℝ t2 (x, p) + fderiv ℝ t3 (x, p))
      (fderiv ℝ t4 (x, p))
    have htri'' := norm_add_le (fderiv ℝ t1 (x, p) + fderiv ℝ t2 (x, p)) (fderiv ℝ t3 (x, p))
    have htri''' := norm_add_le (fderiv ℝ t1 (x, p)) (fderiv ℝ t2 (x, p))
    linarith
  exact ⟨hhs0, hhs1⟩

private theorem modifiedHam_bound_on_ball {n : ℕ} {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H)
    (ψ : ContDiffBump (0 : Euc n)) :
    let H_mod : Euc n → Euc n → ℝ := fun y q ↦ ψ q * H y q
    ∃ M_glob ≥ 0, ∀ x p : Euc n, p ∈ closedBall (0 : Euc n) ψ.rOut →
      |H_mod x p| ≤ M_glob ∧
      ‖fderiv ℝ (Function.uncurry H_mod) (x, p)‖ ≤ M_glob ∧
      ‖gradP H_mod x p‖ ≤ M_glob ∧
      ‖fderiv ℝ (Function.uncurry (gradP H_mod)) (x, p)‖ ≤ M_glob ∧
      ‖hessPP H_mod x p‖ ≤ M_glob ∧
      ‖fderiv ℝ (Function.uncurry (hessPP H_mod)) (x, p)‖ ≤ M_glob := by
  intro H_mod
  have hψ_smooth3 : ContDiff ℝ 3 (ψ : Euc n → ℝ) := ψ.contDiff
  have hψ_diff1 : ContDiff ℝ 2 (fderiv ℝ (ψ : Euc n → ℝ)) :=
    hψ_smooth3.fderiv_right (by norm_num)
  have hψ_diff2 : ContDiff ℝ 1 (fderiv ℝ (fun q ↦ fderiv ℝ (ψ : Euc n → ℝ) q)) :=
    hψ_diff1.fderiv_right (by norm_num)
  have hψ_diff3 :
      Continuous (fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ fderiv ℝ (ψ : Euc n → ℝ) r) q)) :=
    (hψ_diff2.fderiv_right (m := 0) (by norm_num)).continuous
  let K : Set (Euc n) := closedBall 0 ψ.rOut
  have hKc : IsCompact K := isCompact_closedBall 0 ψ.rOut
  obtain ⟨B₀, hB₀⟩ := (hKc.bddAbove_image hψ_smooth3.continuous.norm.continuousOn).exists_ge 0
  obtain ⟨B₁, hB₁⟩ := (hKc.bddAbove_image hψ_diff1.continuous.norm.continuousOn).exists_ge 0
  obtain ⟨B₂, hB₂⟩ := (hKc.bddAbove_image hψ_diff2.continuous.norm.continuousOn).exists_ge 0
  obtain ⟨B₃, hB₃⟩ := (hKc.bddAbove_image hψ_diff3.norm.continuousOn).exists_ge 0
  let Bψ : ℝ := max (max B₀ B₁) (max B₂ B₃)
  have hBψ0 : 0 ≤ Bψ := le_trans hB₀.1 ((le_max_left _ _).trans (le_max_left _ _))
  have hψ0 : ∀ p ∈ K, |ψ p| ≤ Bψ := fun p hp ↦
    (by simpa [Real.norm_eq_abs] using hB₀.2 _ ⟨p, hp, rfl⟩ : |ψ p| ≤ B₀).trans
      ((le_max_left B₀ B₁).trans (le_max_left _ _))
  have hψ1 : ∀ p ∈ K, ‖fderiv ℝ (ψ : Euc n → ℝ) p‖ ≤ Bψ := fun p hp ↦
    (hB₁.2 _ ⟨p, hp, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hψ2 : ∀ p ∈ K, ‖fderiv ℝ (fun q ↦ fderiv ℝ (ψ : Euc n → ℝ) q) p‖ ≤ Bψ := fun p hp ↦
    (hB₂.2 _ ⟨p, hp, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hψ3 : ∀ p ∈ K,
      ‖fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ fderiv ℝ (ψ : Euc n → ℝ) r) q) p‖ ≤ Bψ :=
    fun p hp ↦ (hB₃.2 _ ⟨p, hp, rfl⟩).trans ((le_max_right B₂ B₃).trans (le_max_right _ _))
  obtain ⟨CH, hCH0, hCH⟩ :=
    hH.local_C1_bound (ψ.rOut + 1) (by linarith [ψ.rIn_pos, ψ.rIn_lt_rOut])
  refine ⟨8 * (Bψ + 1) * (CH + 1), by positivity, fun x p hpK ↦ ?_⟩
  have hp_ball : ‖p‖ < ψ.rOut + 1 := (mem_closedBall_zero_iff.mp hpK).trans_lt (by linarith)
  rcases hCH x p hp_ball with ⟨hH0, hH1, hGp0, hGp1, hHs0, hHs1⟩
  rcases modifiedHam_val_grad_bound_on_ball hH ψ hBψ0 hCH0 x p hH0 hH1 hGp0 hGp1
    (hψ0 p hpK) (hψ1 p hpK) (hψ2 p hpK) with ⟨hv, hf, hg0, hg1⟩
  rcases modifiedHam_hessPP_bound_on_ball hH ψ hBψ0 hCH0 x p hH0 hH1 hGp0 hGp1 hHs0 hHs1
    (hψ0 p hpK) (hψ1 p hpK) (hψ2 p hpK) (hψ3 p hpK) with ⟨hs0, hs1⟩
  exact ⟨hv, hf, hg0, hg1, hs0, hs1⟩

/-- **Remark 2** (`\ref{truncatedham}`, `GGKTZ_revised.tex:594-608`): using a smooth cutoff
in `p`,
any Hamiltonian `H` satisfying `AssumpA2` can be modified outside `B(0, 2 C₀ + 1)` to a `C³`
Hamiltonian `H_mod` agreeing with `H` on `ℝⁿ × B̄(0, 2 C₀ + 1)` and satisfying `ModifiedHam`. -/
theorem exists_modifiedHam_of_assumpA2 {n : ℕ} {H : Euc n → Euc n → ℝ}
    (hH : AssumpA2 H) (C₀ : ℝ) :
    ∃ H_mod : Euc n → Euc n → ℝ,
      ModifiedHam H_mod ∧ ∀ x p : Euc n, ‖p‖ ≤ 2 * C₀ + 1 → H_mod x p = H x p := by
  let R₀ : ℝ := 2 * max C₀ 0 + 1
  have hR₀_pos : 0 < R₀ := by positivity
  let ψ : ContDiffBump (0 : Euc n) := ⟨R₀, R₀ + 1, hR₀_pos, by linarith⟩
  let H_mod : Euc n → Euc n → ℝ := fun x p ↦ ψ p * H x p
  refine ⟨H_mod, ?_, fun x p hp ↦ ?_⟩
  · have hmod_smooth : ContDiff ℝ 3 (Function.uncurry H_mod) := by
      change ContDiff ℝ 3 fun z : Euc n × Euc n ↦ ψ z.2 * Function.uncurry H z
      exact (ψ.contDiff.comp contDiff_snd).mul hH.smooth
    obtain ⟨M_glob, hM_glob0, hM_glob⟩ := modifiedHam_bound_on_ball hH ψ
    have h_all : ∀ x p : Euc n,
        |H_mod x p| ≤ M_glob ∧
        ‖fderiv ℝ (Function.uncurry H_mod) (x, p)‖ ≤ M_glob ∧
        ‖gradP H_mod x p‖ ≤ M_glob ∧
        ‖fderiv ℝ (Function.uncurry (gradP H_mod)) (x, p)‖ ≤ M_glob ∧
        ‖hessPP H_mod x p‖ ≤ M_glob ∧
        ‖fderiv ℝ (Function.uncurry (hessPP H_mod)) (x, p)‖ ≤ M_glob := fun x p ↦ by
      by_cases hp : ‖p‖ ≤ ψ.rOut
      · exact hM_glob x p (mem_closedBall_zero_iff.mpr hp)
      · rcases modifiedHam_vanish H ψ x p (not_le.mp hp) with ⟨h0, h1, h2, h3, h4, h5⟩
        exact ⟨h0.trans_le hM_glob0, h1.trans_le hM_glob0, h2.trans_le hM_glob0,
          h3.trans_le hM_glob0, h4.trans_le hM_glob0, h5.trans_le hM_glob0⟩
    refine ⟨⟨hmod_smooth, fun _ _ ↦ ⟨M_glob, hM_glob0, fun x p _ ↦ h_all x p⟩⟩,
      ⟨M_glob, hM_glob0, fun x p ↦ ⟨(h_all x p).2.2.1, (h_all x p).2.2.2.1⟩⟩,
      ⟨M_glob, hM_glob0, fun x p ↦ ⟨(h_all x p).2.2.2.2.1, (h_all x p).2.2.2.2.2⟩⟩⟩
  · have hp' : p ∈ closedBall (0 : Euc n) ψ.rIn := by
      rw [mem_closedBall_zero_iff]
      dsimp [ψ, R₀]
      linarith [le_max_left C₀ 0]
    simp [H_mod, ψ.one_of_mem_closedBall hp']

/-! ### Classical Viscous HJB Solutions and Newton Iteration (Section 2.3) -/

/-- A function `u ∈ X_T` is a classical solution of the viscous HJB equation
`u_t + H(x, Du) - Δu = 0` on `ℝⁿ × (0, T)` with initial datum `u(·, 0) = g`. -/
structure IsClassicalHJBSol {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (H : Euc n → Euc n → ℝ) (g : InitSpace n α) (u : XT n hT α) : Prop where
  init : u.spatialTrace (initTime hT) = g
  pde : ∀ p : Slab n T, timeDerivL u p + H (slabSpace p) (gradVec u p) - laplVal u p = 0

/-- An initial guess `u⁰ ∈ X_T` is admissible if `u⁰(·, 0) = g`. -/
def IsAdmissibleInit {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    (g : InitSpace n α) (u₀ : XT n hT α) : Prop :=
  u₀.spatialTrace (initTime hT) = g

theorem isAdmissibleInit_iff {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    {g : InitSpace n α} {u₀ : XT n hT α} :
    IsAdmissibleInit g u₀ ↔ u₀.spatialTrace (initTime hT) = g := by
  rw [IsAdmissibleInit]

theorem IsAdmissibleInit.eq {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    {g : InitSpace n α} {u₀ : XT n hT α} (h : IsAdmissibleInit g u₀) :
    u₀.spatialTrace (initTime hT) = g :=
  isAdmissibleInit_iff.mp h

/-- Local Lipschitz bound on `ℝⁿ × B̄(0, R)` from `AssumpA2`. -/
theorem lipschitz_of_C1_bound {n : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Φ : Euc n → Euc n → G) (R C : ℝ)
    (hdiff : Differentiable ℝ (Function.uncurry Φ))
    (hderiv : ∀ x p : Euc n, ‖p‖ ≤ R → ‖fderiv ℝ (Function.uncurry Φ) (x, p)‖ ≤ C) :
    ∀ x y p q : Euc n, ‖p‖ ≤ R → ‖q‖ ≤ R →
      ‖Φ x p - Φ y q‖ ≤ max C 0 * (‖x - y‖ + ‖p - q‖) := by
  intro x y p q hp hq
  let S : Set (Euc n × Euc n) := univ ×ˢ closedBall (0 : Euc n) R
  have hS : Convex ℝ S := convex_univ.prod (convex_closedBall 0 R)
  have hxS : (x, p) ∈ S := ⟨trivial, mem_closedBall_zero_iff.mpr hp⟩
  have hyS : (y, q) ∈ S := ⟨trivial, mem_closedBall_zero_iff.mpr hq⟩
  have hbd : ∀ z ∈ S, ‖fderiv ℝ (Function.uncurry Φ) z‖ ≤ max C 0 := by
    rintro ⟨u, w⟩ ⟨_, hw⟩
    exact (hderiv u w (mem_closedBall_zero_iff.mp hw)).trans (le_max_left C 0)
  have hmv := hS.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z) hbd hxS hyS
  rw [norm_sub_rev, norm_sub_rev (y, q) (x, p)] at hmv
  calc ‖Φ x p - Φ y q‖
      = ‖Function.uncurry Φ (x, p) - Function.uncurry Φ (y, q)‖ := rfl
    _ ≤ max C 0 * ‖(x, p) - (y, q)‖ := hmv
    _ ≤ max C 0 * (‖x - y‖ + ‖p - q‖) := by
        gcongr
        exact max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _))

private def coordProjL (n : ℕ) (i : Fin n) : Euc n →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun v ↦ by
      change ‖v i‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact PiLp.norm_apply_le v i

/-- The momentum gradient field `p ↦ D_p H(x, Du(x, t))` in `HolderSpace α (Slab n T) (Euc n)`. -/
def newtonGradPHolder {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H) (u : XT n hT α) :
    HolderSpace α (Slab n T) (Euc n) :=
  let v := gradVecHolderL hα1 u
  let R : ℝ := ‖v‖
  let C_v : ℝ := ‖v‖
  let L : ℝ := Classical.choose (hH.local_C1_bound (R + 1) (by
    have := norm_nonneg v; linarith))
  have hspec := Classical.choose_spec (hH.local_C1_bound (R + 1) (by
    have := norm_nonneg v; linarith))
  have hdiff : Differentiable ℝ (Function.uncurry (gradP H)) :=
    (contDiff_gradP (k := 3) (by norm_num) hH.smooth).differentiable
      (Nat.cast_ne_zero.mpr (by decide))
  have hv_hol_le : (nnHolderNorm α (v : Slab n T → Euc n) : ℝ) ≤ ‖v‖ := by
    rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
    exact le_add_of_nonneg_left (norm_nonneg _)
  holderSpaceOfSlabLip hα1 (fun p ↦ v p) (gradP H) R L (max L 0) C_v
    hspec.1 (le_max_right _ _) (norm_nonneg v)
    v.continuous
    (fun p ↦ v.norm_apply_le p)
    (fun p q ↦ by
      have hd := v.holderWith.dist_le p q
      rw [dist_eq_norm] at hd
      exact hd.trans (mul_le_mul_of_nonneg_right hv_hol_le (Real.rpow_nonneg dist_nonneg _)))
    (fun x z hz ↦ (hspec.2 x z (by linarith)).2.2.1)
    (lipschitz_of_C1_bound (gradP H) R L hdiff fun x z hz ↦ (hspec.2 x z (by linarith)).2.2.2.1)

@[simp]
theorem newtonGradPHolder_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H) (u : XT n hT α) (p : Slab n T) :
    newtonGradPHolder hα1 hH u p = gradP H (slabSpace p) (gradVec u p) := by
  rw [newtonGradPHolder, holderSpaceOfSlabLip_apply, gradVecHolderL_apply]

/-- The drift vector `b^k(x, t) = D_p H(x, Du^k(x, t))` coordinatewise in `HolderSpace`. -/
def newtonDrift {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H) (u : XT n hT α) :
    Fin n → HolderSpace α (Slab n T) ℝ :=
  fun i ↦ HolderSpace.compLeftL (coordProjL n i) (newtonGradPHolder hα1 hH u)

@[simp]
theorem newtonDrift_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H) (u : XT n hT α) (i : Fin n) (p : Slab n T) :
    newtonDrift hα1 hH u i p = gradP H (slabSpace p) (gradVec u p) i := by
  rw [newtonDrift, HolderSpace.compLeftL_apply, newtonGradPHolder_apply]
  rfl

/-- The zeroth-order source `c^k(x, t) = H(x, Du^k) - D_p H(x, Du^k) · Du^k` in `HolderSpace`. -/
def newtonZeroCoeff {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H) (u : XT n hT α) :
    HolderSpace α (Slab n T) ℝ :=
  let v := gradVecHolderL hα1 u
  let R : ℝ := ‖v‖
  let L : ℝ := Classical.choose (hH.local_C1_bound (R + 1) (by
    have := norm_nonneg v; linarith))
  have hspec := Classical.choose_spec (hH.local_C1_bound (R + 1) (by
    have := norm_nonneg v; linarith))
  have hdiff : Differentiable ℝ (Function.uncurry H) := hH.smooth.differentiable (by positivity)
  have hv_hol_le : (nnHolderNorm α (v : Slab n T → Euc n) : ℝ) ≤ ‖v‖ := by
    rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
    exact le_add_of_nonneg_left (norm_nonneg _)
  let hHol : HolderSpace α (Slab n T) ℝ :=
    holderSpaceOfSlabLip hα1 (fun p ↦ v p) H R L (max L 0) ‖v‖
      hspec.1 (le_max_right _ _) (norm_nonneg v)
      v.continuous
      (fun p ↦ v.norm_apply_le p)
      (fun p q ↦ by
        have hd := v.holderWith.dist_le p q
        rw [dist_eq_norm] at hd
        exact hd.trans (mul_le_mul_of_nonneg_right hv_hol_le (Real.rpow_nonneg dist_nonneg _)))
      (fun x z hz ↦ (hspec.2 x z (by linarith)).1)
      (lipschitz_of_C1_bound H R L hdiff fun x z hz ↦ (hspec.2 x z (by linarith)).2.1)
  hHol - (innerSL ℝ (E := Euc n)).compHolder₂ (newtonGradPHolder hα1 hH u) v

@[simp]
theorem newtonZeroCoeff_apply {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα1 : α ≤ 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H) (u : XT n hT α) (p : Slab n T) :
    newtonZeroCoeff hα1 hH u p =
      H (slabSpace p) (gradVec u p) - ⟪gradP H (slabSpace p) (gradVec u p), gradVec u p⟫_ℝ := by
  rw [newtonZeroCoeff]
  simp only [HolderSpace.sub_apply, holderSpaceOfSlabLip_apply,
    ContinuousLinearMap.compHolder₂_apply,
    newtonGradPHolder_apply, gradVecHolderL_apply]
  rfl

/-- One step `u ↦ T(u)` of Newton's method (Definition 1, Eq. (2.5), `GGKTZ_revised.tex:639-650`),
constructed as the unique `C_b^{2+α, 1+α/2}` solution of the linearized Cauchy problem
`v_t + b · Dv - Δv = -c`, `v(·, 0) = g`. -/
def newtonStep {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H) (g : InitSpace n α) (u : XT n hT α) :
    XT n hT α :=
  (euclideanCauchyDataCLE hT hα₀ hα₁ (idCoeff n α)
    (fun i ↦ -(newtonDrift hα₁.le hH u i)) 0 zero_lt_one idCoeff_lower).symm
    (-(newtonZeroCoeff hα₁.le hH u), g)

/-- The Newton iteration sequence `{u^k}_{k ≥ 0}` of Definition 1 (`GGKTZ_revised.tex:625-650`). -/
def newtonSeq {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H) (g : InitSpace n α) (u₀ : XT n hT α) :
    ℕ → XT n hT α
  | 0 => u₀
  | k + 1 => newtonStep hα₀ hα₁ hH g (newtonSeq hα₀ hα₁ hH g u₀ k)

@[simp]
theorem newtonSeq_zero {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H) (g : InitSpace n α) (u₀ : XT n hT α) :
    newtonSeq hα₀ hα₁ hH g u₀ 0 = u₀ := by
  rw [newtonSeq]

@[simp]
theorem newtonSeq_succ {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H) (g : InitSpace n α) (u₀ : XT n hT α) (k : ℕ) :
    newtonSeq hα₀ hα₁ hH g u₀ (k + 1) =
      newtonStep hα₀ hα₁ hH g (newtonSeq hα₀ hα₁ hH g u₀ k) := by
  rw [newtonSeq]

/-- Eq. (2.5) PDE identity for `newtonStep`. -/
theorem newtonStep_linOp {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H) (g : InitSpace n α) (u : XT n hT α) :
    linOp hα₁.le (newtonDrift hα₁.le hH u) (newtonStep hα₀ hα₁ hH g u) =
      -(newtonZeroCoeff hα₁.le hH u) := by
  rw [newtonStep, linOp_eq]
  exact ((euclideanCauchyDataCLE_symm_eq_iff hT hα₀ hα₁ (idCoeff n α)
    (fun i ↦ -(newtonDrift hα₁.le hH u i)) 0 zero_lt_one idCoeff_lower
    (-(newtonZeroCoeff hα₁.le hH u)) g (newtonStep hα₀ hα₁ hH g u)).mp rfl).1

/-- Pointwise Eq. (2.5) (`GGKTZ_revised.tex:640-650`). -/
theorem newtonStep_pde {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H) (g : InitSpace n α) (u : XT n hT α)
    (p : Slab n T) :
    timeDerivL (newtonStep hα₀ hα₁ hH g u) p +
        ⟪gradP H (slabSpace p) (gradVec u p), gradVec (newtonStep hα₀ hα₁ hH g u) p⟫_ℝ +
        (H (slabSpace p) (gradVec u p) -
          ⟪gradP H (slabSpace p) (gradVec u p), gradVec u p⟫_ℝ) -
        laplVal (newtonStep hα₀ hα₁ hH g u) p = 0 := by
  have h := congrArg (fun f : HolderSpace α (Slab n T) ℝ ↦ f p) (newtonStep_linOp hα₀ hα₁ hH g u)
  rw [linOp_apply, HolderSpace.neg_apply, newtonZeroCoeff_apply] at h
  have hsum :
      ∑ i : Fin n, newtonDrift hα₁.le hH u i p * gradVec (newtonStep hα₀ hα₁ hH g u) p i =
      ⟪gradP H (slabSpace p) (gradVec u p), gradVec (newtonStep hα₀ hα₁ hH g u) p⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hsum] at h
  linarith

/-- Initial datum `u^{k+1}(·, 0) = g` for `newtonStep`. -/
@[simp]
theorem newtonStep_init {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H) (g : InitSpace n α) (u : XT n hT α) :
    (newtonStep hα₀ hα₁ hH g u).spatialTrace (initTime hT) = g := by
  rw [newtonStep, initTime_eq]
  exact ((euclideanCauchyDataCLE_symm_eq_iff hT hα₀ hα₁ (idCoeff n α)
    (fun i ↦ -(newtonDrift hα₁.le hH u i)) 0 zero_lt_one idCoeff_lower
    (-(newtonZeroCoeff hα₁.le hH u)) g (newtonStep hα₀ hα₁ hH g u)).mp rfl).2

/-- Remark 3 well-posedness (`GGKTZ_revised.tex:680-719`): `newtonStep` is the unique `X_T`
solution of
Eq. (2.5) with initial trace `g`. -/
theorem newtonStep_unique {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H) (g : InitSpace n α) (u v : XT n hT α)
    (hpde : linOp hα₁.le (newtonDrift hα₁.le hH u) v = -(newtonZeroCoeff hα₁.le hH u))
    (hinit : v.spatialTrace (initTime hT) = g) :
    v = newtonStep hα₀ hα₁ hH g u := by
  rw [linOp_eq] at hpde
  rw [initTime_eq] at hinit
  exact ((euclideanCauchyDataCLE_symm_eq_iff hT hα₀ hα₁ (idCoeff n α)
    (fun i ↦ -(newtonDrift hα₁.le hH u i)) 0 zero_lt_one idCoeff_lower
    (-(newtonZeroCoeff hα₁.le hH u)) g v).mpr ⟨hpde, hinit⟩).symm

/-- Eq. (2.7) Newton correction identity (`GGKTZ_revised.tex:666-678`): `h = newtonStep g u - u`
satisfies
`ℒ_u h = -(u_t + H(·, Du) - Δu)` pointwise, and when `u` is admissible, `h(·, 0) = 0`. -/
theorem newtonCorrection_eq {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H) (g : InitSpace n α) (u : XT n hT α) :
    (∀ p : Slab n T,
      linOp hα₁.le (newtonDrift hα₁.le hH u) (newtonStep hα₀ hα₁ hH g u - u) p =
        -(timeDerivL u p + H (slabSpace p) (gradVec u p) - laplVal u p)) ∧
    (IsAdmissibleInit g u →
      (newtonStep hα₀ hα₁ hH g u - u).spatialTrace (initTime hT) = 0) := by
  refine ⟨fun p ↦ ?_, fun hu ↦ ?_⟩
  · have hlin :
        linOp hα₁.le (newtonDrift hα₁.le hH u) (newtonStep hα₀ hα₁ hH g u - u) p =
          linOp hα₁.le (newtonDrift hα₁.le hH u) (newtonStep hα₀ hα₁ hH g u) p -
            linOp hα₁.le (newtonDrift hα₁.le hH u) u p := by
      simp [map_sub]
    rw [hlin, newtonStep_linOp, HolderSpace.neg_apply, newtonZeroCoeff_apply, linOp_apply]
    have hsum :
        ∑ i : Fin n, newtonDrift hα₁.le hH u i p * gradVec u p i =
        ⟪gradP H (slabSpace p) (gradVec u p), gradVec u p⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hsum]
    ring
  · rw [spatialTrace_sub, newtonStep_init, hu, sub_self]

end Papers.arxiv_2611_15678
