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

public import Papers.arxiv_2611_15678.GlobalConvergence
public import Papers.arxiv_2611_15678.LocalQuadratic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Relation to Classical Policy Iteration and Non-Degenerate Witnesses (Section 4)

This file formalizes Section 4 (`GGKTZ_revised.tex:1006-1130`): the control representation
`H(x, p) = inf_{a ∈ A} [c(x, a) + p · b(x, a)]`, classical policy iteration (Definition 2,
Eq. (4.2)), Lemma 4.1 (coincidence of policy-iteration and Newton iterates), Corollary 4.2
(`cor:policy-convergence`, global exponential and local quadratic convergence of policy
iteration), and an unconditional non-degenerate joint-hypothesis witness covering Theorems 3.1,
3.2, and Corollary 4.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_15678

open Set Metric Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal BoundedContinuousFunction InnerProductSpace

/-! ### Control Representation and Policy Iteration Definitions -/

/-- Control representation Eq. (4.1) (`\ref{Hcontrol}` in `GGKTZ_revised.tex:1019-1024`):
`H(x, p) = inf_{a ∈ A} [c(x, a) + p · b(x, a)]` over a nonempty compact metric space `A`, with
`c` and `b` continuous and bounded. -/
structure ControlRep {n : ℕ} (A : Type*) [MetricSpace A] [CompactSpace A] [Nonempty A]
    (H : Euc n → Euc n → ℝ) (c : Euc n → A → ℝ) (b : Euc n → A → Euc n) : Prop where
  c_cont : Continuous (Function.uncurry c)
  b_cont : Continuous (Function.uncurry b)
  c_bdd : ∃ M_c ≥ 0, ∀ x a, |c x a| ≤ M_c
  b_bdd : ∃ M_b ≥ 0, ∀ x a, ‖b x a‖ ≤ M_b
  inf_eq : ∀ x p : Euc n,
    (∀ a : A, H x p ≤ c x a + ⟪p, b x a⟫_ℝ) ∧
    (∃ a_min : A, H x p = c x a_min + ⟪p, b x a_min⟫_ℝ)

/-- Eq. (4.1) written directly with `sInf`. -/
theorem ControlRep.H_eq_sInf {n : ℕ} {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    {H : Euc n → Euc n → ℝ} {c : Euc n → A → ℝ} {b : Euc n → A → Euc n}
    (hrep : ControlRep A H c b) (x p : Euc n) :
    H x p = sInf (Set.range fun a : A ↦ c x a + ⟪p, b x a⟫_ℝ) := by
  obtain ⟨hle, a_min, heq⟩ := hrep.inf_eq x p
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨a, rfl⟩
    exact hle a
  · exact csInf_le ⟨H x p, by rintro _ ⟨a, rfl⟩; exact hle a⟩ ⟨a_min, heq.symm⟩

/-- Every Hamiltonian admitting a `ControlRep` satisfies a global gradient bound
`‖D_p H(x, p)‖ ≤ M_b` at all points of differentiability (`GGKTZ_revised.tex:1027-1028`). -/
theorem ControlRep.norm_gradP_le {n : ℕ} {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    {H : Euc n → Euc n → ℝ} {c : Euc n → A → ℝ} {b : Euc n → A → Euc n}
    (hrep : ControlRep A H c b) {M_b : ℝ} (hb : ∀ x a, ‖b x a‖ ≤ M_b)
    (hdiff : ∀ x, Differentiable ℝ (H x)) (x p : Euc n) :
    ‖gradP H x p‖ ≤ M_b := by
  obtain ⟨hle, a_min, heq⟩ := hrep.inf_eq x p
  let ψ : Euc n → ℝ := fun q ↦ (c x a_min + ⟪q, b x a_min⟫_ℝ) - H x q
  have hmin : IsMinOn ψ univ p := fun q _ ↦ by
    change ψ p ≤ ψ q
    dsimp [ψ]
    have h1 := hle a_min
    have h2 : H x q ≤ c x a_min + ⟪q, b x a_min⟫_ℝ := (hrep.inf_eq x q).1 a_min
    linarith
  have hloc : IsLocalMin ψ p := hmin.isLocalMin Filter.univ_mem
  have hfd0 : fderiv ℝ ψ p = 0 := hloc.fderiv_eq_zero
  have hd_aff : HasFDerivAt (fun q ↦ c x a_min + ⟪q, b x a_min⟫_ℝ) (innerSL ℝ (b x a_min)) p := by
    have hlin : HasFDerivAt (fun q ↦ ⟪q, b x a_min⟫_ℝ) (innerSL ℝ (b x a_min)) p := by
      have heq_fn : (fun q : Euc n ↦ ⟪q, b x a_min⟫_ℝ) = fun q ↦ ⟪b x a_min, q⟫_ℝ := by
        ext q; exact real_inner_comm (b x a_min) q
      rw [heq_fn]
      exact (innerSL ℝ (b x a_min)).hasFDerivAt
    exact ((hasFDerivAt_const (c x a_min) p).fun_add hlin).congr_fderiv (zero_add _)
  have hd_H : HasFDerivAt (H x) (fderiv ℝ (H x) p) p := (hdiff x p).hasFDerivAt
  have hψ_fd : HasFDerivAt ψ (innerSL ℝ (b x a_min) - fderiv ℝ (H x) p) p := hd_aff.sub hd_H
  have hfd_sub : innerSL ℝ (b x a_min) - fderiv ℝ (H x) p = 0 := by
    rw [← hψ_fd.fderiv, hfd0]
  have hgrad_eq : gradP H x p = b x a_min := by
    have hcov : fderiv ℝ (H x) p = innerSL ℝ (b x a_min) :=
      (sub_eq_zero.mp hfd_sub).symm
    ext i
    rw [gradP_def, covectorToEucL_apply, hcov, innerSL_apply_apply, PiLp.inner_apply]
    simp [RCLike.inner_apply, PiLp.single_apply]
  rw [hgrad_eq]
  exact hb x a_min

/-- Minimizing selector condition Eq. (4.2) (`GGKTZ_revised.tex:1049-1051`):
`a(x, t) ∈ argmin_{a' ∈ A} [c(x, a') + Du(x, t) · b(x, a')]`. -/
def IsMinimizingSelector {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    {A : Type*} (c : Euc n → A → ℝ) (b : Euc n → A → Euc n)
    (u : XT n hT α) (a : Slab n T → A) : Prop :=
  ∀ (p : Slab n T) (a' : A),
    c (slabSpace p) (a p) + ⟪gradVec u p, b (slabSpace p) (a p)⟫_ℝ ≤
      c (slabSpace p) a' + ⟪gradVec u p, b (slabSpace p) a'⟫_ℝ

/-- Policy evaluation PDE step (`GGKTZ_revised.tex:1041-1046`): `v` is a classical `X_T` solution of
`v_t + c(x, a) + Dv · b(x, a) - Δv = 0` with initial datum `v(·, 0) = g`. -/
def IsPolicyEvalSol {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    {A : Type*} (c : Euc n → A → ℝ) (b : Euc n → A → Euc n)
    (g : InitSpace n α) (a : Slab n T → A) (v : XT n hT α) : Prop :=
  v.spatialTrace (initTime hT) = g ∧
    ∀ p : Slab n T,
      timeDerivL v p + c (slabSpace p) (a p) +
        ⟪gradVec v p, b (slabSpace p) (a p)⟫_ℝ - laplVal v p = 0

/-- Classical Policy Iteration sequence (Definition 2, `GGKTZ_revised.tex:1038-1052`). -/
def IsPolicyIterationSeq {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    {A : Type*} (c : Euc n → A → ℝ) (b : Euc n → A → Euc n)
    (g : InitSpace n α) (a : ℕ → Slab n T → A) (u : ℕ → XT n hT α) : Prop :=
  (∀ k : ℕ, IsPolicyEvalSol c b g (a k) (u k)) ∧
  (∀ k : ℕ, IsMinimizingSelector c b (u k) (a (k + 1)))

/-! ### Lemma 4.1 & Corollary 4.2 -/

/-- Envelope identity (`GGKTZ_revised.tex:1080-1105`): at a point `(x, p)` where `H(x, ·)` is
differentiable and `a*` minimizes `a' ↦ c(x, a') + p · b(x, a')`, we have
`D_p H(x, p) = b(x, a*)` and `H(x, p) - D_p H(x, p) · p = c(x, a*)`. -/
theorem control_envelope_identity {n : ℕ} {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    {H : Euc n → Euc n → ℝ} {c : Euc n → A → ℝ} {b : Euc n → A → Euc n}
    (hrep : ControlRep A H c b) {x p : Euc n} (hdiff : DifferentiableAt ℝ (H x) p)
    {a_star : A} (hmin_a : ∀ a' : A, c x a_star + ⟪p, b x a_star⟫_ℝ ≤ c x a' + ⟪p, b x a'⟫_ℝ) :
    gradP H x p = b x a_star ∧ H x p - ⟪gradP H x p, p⟫_ℝ = c x a_star := by
  obtain ⟨hle, a_att, heq⟩ := hrep.inf_eq x p
  have hH_eq : H x p = c x a_star + ⟪p, b x a_star⟫_ℝ :=
    le_antisymm (hle a_star) (heq.symm ▸ hmin_a a_att)
  let ψ : Euc n → ℝ := fun q ↦ (c x a_star + ⟪q, b x a_star⟫_ℝ) - H x q
  have hmin : IsMinOn ψ univ p := fun q _ ↦ by
    change ψ p ≤ ψ q
    dsimp [ψ]
    have hq := (hrep.inf_eq x q).1 a_star
    linarith
  have hfd0 : fderiv ℝ ψ p = 0 := (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
  have hd_aff :
      HasFDerivAt (fun q ↦ c x a_star + ⟪q, b x a_star⟫_ℝ) (innerSL ℝ (b x a_star)) p := by
    have heq_fn : (fun q : Euc n ↦ ⟪q, b x a_star⟫_ℝ) = fun q ↦ ⟪b x a_star, q⟫_ℝ := by
      ext q; exact real_inner_comm (b x a_star) q
    have hlin : HasFDerivAt (fun q ↦ ⟪q, b x a_star⟫_ℝ) (innerSL ℝ (b x a_star)) p := by
      rw [heq_fn]
      exact (innerSL ℝ (b x a_star)).hasFDerivAt
    exact ((hasFDerivAt_const (c x a_star) p).fun_add hlin).congr_fderiv (zero_add _)
  have hψ_fd : HasFDerivAt ψ (innerSL ℝ (b x a_star) - fderiv ℝ (H x) p) p :=
    hd_aff.sub hdiff.hasFDerivAt
  have hfd_eq : fderiv ℝ (H x) p = innerSL ℝ (b x a_star) :=
    (sub_eq_zero.mp (hψ_fd.fderiv.symm.trans hfd0)).symm
  have hgrad : gradP H x p = b x a_star := by
    ext i
    rw [gradP_def, covectorToEucL_apply, hfd_eq, innerSL_apply_apply, PiLp.inner_apply]
    simp [RCLike.inner_apply, PiLp.single_apply]
  refine ⟨hgrad, ?_⟩
  rw [hgrad, hH_eq, real_inner_comm p (b x a_star)]
  ring

/-- **Per-step coefficient identity of Lemma 4.1** (`GGKTZ_revised.tex:1063-1109`): assuming only
pointwise differentiability of `H(x, ·)` at `Du^k(x, t)` for every `(x, t) ∈ \overline Q_T`
(without global `AssumpA2 H`), every minimizing selector `a_next` satisfies
`c^k(x, t) + b^k(x, t) · q = c(x, a_next(x, t)) + b(x, a_next(x, t)) · q` for all `q ∈ ℝⁿ`. -/
theorem lemma_4_1_step_coeff_eq
    {n : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ≥0}
    {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    {H : Euc n → Euc n → ℝ} {c : Euc n → A → ℝ} {b : Euc n → A → Euc n}
    (hrep : ControlRep A H c b) {u_k : XT n hT α} {a_next : Slab n T → A}
    (hdiff : ∀ p : Slab n T, DifferentiableAt ℝ (H (slabSpace p)) (gradVec u_k p))
    (hmin : IsMinimizingSelector c b u_k a_next) (p : Slab n T) (q : Euc n) :
    (H (slabSpace p) (gradVec u_k p) -
        ⟪gradP H (slabSpace p) (gradVec u_k p), gradVec u_k p⟫_ℝ) +
      ⟪gradP H (slabSpace p) (gradVec u_k p), q⟫_ℝ =
    c (slabSpace p) (a_next p) + ⟪b (slabSpace p) (a_next p), q⟫_ℝ := by
  obtain ⟨hb, hc⟩ := control_envelope_identity hrep (hdiff p) (hmin p)
  rw [hc, hb, real_inner_comm q (b (slabSpace p) (a_next p))]

/-- **Lemma 4.1** (`GGKTZ_revised.tex:1063-1109`): under the control representation
`ControlRep A H c b`
with `H ∈ C³` satisfying `AssumpA2 H`, any policy-iteration sequence coincides with the Newton
sequence started from `u^0`:
1. Coefficient identity `c^k + b^k · q = c(x, a^{k+1}) + b(x, a^{k+1}) · q` for all `q`;
2. Value coincidence `u_pol k = newtonSeq ... (u_pol 0) k` for all `k`. -/
theorem lemma_4_1_policy_eq_newton
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H)
    {c : Euc n → A → ℝ} {b : Euc n → A → Euc n} (hrep : ControlRep A H c b)
    {g : InitSpace n α} {a : ℕ → Slab n T → A} {u : ℕ → XT n hT α}
    (hpol : IsPolicyIterationSeq c b g a u) :
    (∀ (k : ℕ) (p : Slab n T) (q : Euc n),
      (H (slabSpace p) (gradVec (u k) p) -
          ⟪gradP H (slabSpace p) (gradVec (u k) p), gradVec (u k) p⟫_ℝ) +
        ⟪gradP H (slabSpace p) (gradVec (u k) p), q⟫_ℝ =
      c (slabSpace p) (a (k + 1) p) + ⟪b (slabSpace p) (a (k + 1) p), q⟫_ℝ) ∧
    (∀ k : ℕ, u k = newtonSeq hα₀ hα₁ hH g (u 0) k) := by
  have hdiff : ∀ x p : Euc n, DifferentiableAt ℝ (H x) p := fun x p ↦
    ((hH.smooth.differentiable (by simp)).comp
      ((differentiable_const x).prodMk differentiable_id)) p
  have hcoef : ∀ (k : ℕ) (p : Slab n T),
      gradP H (slabSpace p) (gradVec (u k) p) = b (slabSpace p) (a (k + 1) p) ∧
      (H (slabSpace p) (gradVec (u k) p) -
          ⟪gradP H (slabSpace p) (gradVec (u k) p), gradVec (u k) p⟫_ℝ) =
        c (slabSpace p) (a (k + 1) p) := fun k p ↦
    control_envelope_identity hrep (hdiff (slabSpace p) (gradVec (u k) p)) (hpol.2 k p)
  refine ⟨fun k p q ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨hb, hc⟩ := hcoef k p
    rw [hc, hb, real_inner_comm q (b (slabSpace p) (a (k + 1) p))]
  · induction k with
    | zero => exact (newtonSeq_zero hα₀ hα₁ hH g (u 0)).symm
    | succ k ih =>
      rw [newtonSeq_succ, ← ih]
      refine newtonStep_unique hα₀ hα₁ hH g (u k) (u (k + 1)) ?_ (hpol.1 (k + 1)).1
      ext p
      rw [linOp_apply, HolderSpace.neg_apply, newtonZeroCoeff_apply]
      obtain ⟨hb, hc⟩ := hcoef k p
      have hsum :
          ∑ i : Fin n, newtonDrift hα₁.le hH (u k) i p * gradVec (u (k + 1)) p i =
            ⟪gradP H (slabSpace p) (gradVec (u k) p), gradVec (u (k + 1)) p⟫_ℝ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hsum, hc, hb]
      have hpde := (hpol.1 (k + 1)).2 p
      rw [real_inner_comm] at hpde
      linarith

/-- **Corollary 4.2 (Convergence of classical policy iteration)** (`\ref{cor:policy-convergence}`
in `GGKTZ_revised.tex:1111-1130`): under `AssumpA2 H` and `ControlRep A H c b`
(so `‖D_p H‖_{L^∞} ≤ M_b`
globally with no cutoff needed), policy iteration coincides with Newton's method, satisfies the
global `L^∞` exponential convergence rate of Theorem 3.1, and satisfies the local quadratic `X_T`
convergence rate of Theorem 3.2. -/
theorem corollary_4_2_policy_convergence
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    {H : Euc n → Euc n → ℝ} (hH : AssumpA2 H)
    {c : Euc n → A → ℝ} {b : Euc n → A → Euc n} (hrep : ControlRep A H c b)
    {g : InitSpace n α} {u_sol : XT n hT α} (hu_sol : IsClassicalHJBSol H g u_sol) :
    (∃ C_T : ℝ, 0 < C_T ∧ ∀ {a : ℕ → Slab n T → A} {u : ℕ → XT n hT α},
      IsPolicyIterationSeq c b g a u →
      (∀ k : ℕ, u k = newtonSeq hα₀ hα₁ hH g (u 0) k) ∧
      (∀ k : ℕ, 1 ≤ k →
        spatialSupNorm (u k - u_sol) ≤ C_T * gradSupNorm (u 0 - u_sol) * (2 : ℝ) ^ (-(k : ℤ)))) ∧
    (∃ δ₀ C_star : ℝ, 0 < δ₀ ∧ 0 < C_star ∧ δ₀ ≤ 1 ∧ C_star * δ₀ ≤ 1 / 2 ∧
      ∀ {a : ℕ → Slab n T → A} {u : ℕ → XT n hT α},
        IsPolicyIterationSeq c b g a u →
        ‖u 0 - u_sol‖ ≤ δ₀ →
        (∀ k : ℕ, ‖u (k + 1) - u_sol‖ ≤ C_star * ‖u k - u_sol‖ ^ 2) ∧
        (∀ k : ℕ, ‖u k - u_sol‖ ≤ C_star⁻¹ * (C_star * ‖u 0 - u_sol‖) ^ (2 ^ k))) := by
  obtain ⟨M_b, hMb0, hMb⟩ := hrep.b_bdd
  have hdiff : ∀ x : Euc n, Differentiable ℝ (H x) := fun x ↦
    (hH.smooth.differentiable (by simp)).comp
      ((differentiable_const x).prodMk differentiable_id)
  have hDp : ∀ x p : Euc n, ‖gradP H x p‖ ≤ M_b := hrep.norm_gradP_le hMb hdiff
  obtain ⟨C_T, hCT, hglob⟩ := theorem_3_1_global_Linfty_convergence hT hMb0
  obtain ⟨δ₀, C_star, hδ₀, hCstar, hδ₀1, hCstarδ, hloc⟩ :=
    theorem_3_2_local_quadratic_convergence hT hα₀ hα₁ hH hu_sol
  refine ⟨⟨C_T, hCT, fun {a u} hpol ↦ ?_⟩,
    ⟨δ₀, C_star, hδ₀, hCstar, hδ₀1, hCstarδ, fun {a u} hpol h0 ↦ ?_⟩⟩
  · have hcoinc := (lemma_4_1_policy_eq_newton hT hα₀ hα₁ hH hrep hpol).2
    refine ⟨hcoinc, fun k hk ↦ ?_⟩
    rw [hcoinc k]
    have hu0 : IsAdmissibleInit g (u 0) := isAdmissibleInit_iff.mpr (hpol.1 0).1
    exact hglob hα₀ hα₁ hH hDp hu_sol hu0 k hk
  · have hcoinc := (lemma_4_1_policy_eq_newton hT hα₀ hα₁ hH hrep hpol).2
    have hu0 : IsAdmissibleInit g (u 0) := isAdmissibleInit_iff.mpr (hpol.1 0).1
    have hloc' := hloc hu0 h0
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [hcoinc (k + 1), hcoinc k]; exact hloc'.1 k
    · rw [hcoinc k]; exact hloc'.2 k

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness (Sections 2–4) -/

/-- Witness Hamiltonian `H(x, p) = 1 - √(1 + ‖p‖²)` on `ℝ¹ × ℝ¹`. -/
def witnessH : Euc 1 → Euc 1 → ℝ :=
  fun _ p ↦ 1 - Real.sqrt (1 + ‖p‖ ^ 2)

/-- Compact control set `A = B̄(0, 1) ⊂ ℝ¹`. -/
abbrev WitnessA : Type := closedBall (0 : Euc 1) 1

private theorem witnessH_smooth : ContDiff ℝ 3 (Function.uncurry witnessH) := by
  have h1 : ContDiff ℝ 3 fun z : Euc 1 × Euc 1 ↦ (1 : ℝ) + ‖z.2‖ ^ 2 :=
    contDiff_const.add ((contDiff_snd (𝕜 := ℝ) (E := Euc 1) (F := Euc 1)).norm_sq ℝ)
  have hne : ∀ z : Euc 1 × Euc 1, (1 : ℝ) + ‖z.2‖ ^ 2 ≠ 0 := fun z ↦ by positivity
  exact contDiff_const.sub (h1.sqrt hne)

private theorem witnessH_fderiv_p (x p : Euc 1) :
    fderiv ℝ (witnessH x) p =
      (-(1 / Real.sqrt (1 + ‖p‖ ^ 2))) • innerSL ℝ p := by
  have hnsq : ∀ q : Euc 1,
      HasFDerivAt (fun r : Euc 1 ↦ ‖r‖ ^ 2) ((2 : ℝ) • innerSL ℝ q) q := fun q ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : Euc 1) hc] with h hh
    rw [mem_ball_zero_iff] at hh
    have hdiff_id : ‖q + h‖ ^ 2 - ‖q‖ ^ 2 - ((2 : ℝ) • innerSL ℝ q) h = ‖h‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      simp only [_root_.smul_apply, smul_eq_mul, innerSL_apply_apply]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm h q]
      ring
    rw [hdiff_id, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  let f : Euc 1 → ℝ := fun q ↦ 1 + ‖q‖ ^ 2
  have hf_deriv : ∀ q : Euc 1, HasFDerivAt f ((2 : ℝ) • innerSL ℝ q) q := fun q ↦
    ((hasFDerivAt_const (1 : ℝ) q).fun_add (hnsq q)).congr_fderiv (zero_add _)
  have hpos : f p ≠ 0 := by dsimp [f]; positivity
  have hsq : HasFDerivAt (fun q ↦ Real.sqrt (f q))
      ((1 / (2 * Real.sqrt (f p))) • ((2 : ℝ) • innerSL ℝ p)) p :=
    (Real.hasDerivAt_sqrt hpos).comp_hasFDerivAt p (hf_deriv p)
  have hmain : HasFDerivAt (witnessH x)
      ((-(1 / Real.sqrt (1 + ‖p‖ ^ 2))) • innerSL ℝ p) p := by
    have hs := (hasFDerivAt_const (1 : ℝ) p).fun_sub hsq
    refine hs.congr_fderiv ?_
    ext ξ
    have hspos : Real.sqrt (1 + ‖p‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    simp [f]
    field_simp
  exact hmain.fderiv

private theorem witnessH_gradP (x p : Euc 1) :
    gradP witnessH x p = (-(1 / Real.sqrt (1 + ‖p‖ ^ 2))) • p := by
  ext i
  have hi0 : i = 0 := Fin.eq_zero i
  subst hi0
  rw [gradP_def, covectorToEucL_apply, witnessH_fderiv_p]
  simp only [_root_.smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.smul_apply]
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply, PiLp.single_apply]

private theorem witnessH_norm_gradP_le_one (x p : Euc 1) : ‖gradP witnessH x p‖ ≤ 1 := by
  rw [witnessH_gradP, norm_smul, Real.norm_eq_abs, abs_neg, abs_one_div,
    abs_of_pos (Real.sqrt_pos.mpr (by positivity)), one_div_mul_eq_div]
  rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
  calc ‖p‖ = Real.sqrt (‖p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg p)).symm
    _ ≤ Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)

/-- `witnessH` satisfies `AssumpA1` and `AssumpA2`. -/
theorem witnessH_assumpA1_A2 : AssumpA1 witnessH ∧ AssumpA2 witnessH := by
  have hs3 : ContDiff ℝ 3 (Function.uncurry witnessH) := witnessH_smooth
  have hs2 : ContDiff ℝ 2 (Function.uncurry witnessH) := witnessH_smooth.of_le (by norm_num)
  have hindep : ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
      (φ : Euc 1 → G) (hcont : Continuous φ) (R : ℝ) (hR : 0 < R),
      ∃ C ≥ 0, ∀ x p : Euc 1, ‖p‖ < R → ‖φ p‖ ≤ C := by
    intro G _ _ φ hcont R hR
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc 1) R).bddAbove_image hcont.norm.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x p hp ↦
      (hM ⟨p, mem_closedBall_zero_iff.mpr hp.le, rfl⟩).trans (le_max_left _ _)⟩
  have hdiff_gp : ContDiff ℝ 2 (Function.uncurry (gradP witnessH)) :=
    contDiff_gradP (k := 3) (by norm_num) hs3
  have hdiff_hs : ContDiff ℝ 1 (Function.uncurry (hessPP witnessH)) :=
    contDiff_hessPP (k := 3) (by norm_num) hs3
  have hgradX0 : ∀ x p : Euc 1, gradX witnessH x p = 0 := fun x p ↦ by
    ext i
    rw [gradX_def, covectorToEucL_apply]
    have hconst : (fun y : Euc 1 ↦ witnessH y p) = fun _ ↦ 1 - Real.sqrt (1 + ‖p‖ ^ 2) := rfl
    rw [hconst, (hasFDerivAt_const (1 - Real.sqrt (1 + ‖p‖ ^ 2)) x).fderiv]
    simp
  have hw0_cont : Continuous (fun p : Euc 1 ↦ witnessH 0 p) :=
    continuous_const.sub ((continuous_const.add (continuous_norm.pow 2)).sqrt)
  have h0p : Continuous (fun p : Euc 1 ↦ ((0 : Euc 1), p)) :=
    continuous_const.prodMk continuous_id
  refine ⟨⟨hs2, fun R hR ↦ ?_, fun _ M ↦ ?_⟩, ⟨hs3, fun R hR ↦ ?_⟩⟩
  · -- AssumpA1.bounded_buc
    obtain ⟨C0, hC0, hbd0⟩ := hindep ℝ (fun p ↦ witnessH 0 p) hw0_cont R hR
    let M : ℝ := max C0 1
    refine ⟨⟨M, le_max_of_le_right zero_le_one, fun x p hp ↦ ⟨?_, ?_⟩⟩, ?_, ?_⟩
    · have h1 := (hbd0 x p hp).trans (le_max_left C0 1)
      rw [Real.norm_eq_abs] at h1
      exact h1
    · exact (witnessH_norm_gradP_le_one x p).trans (le_max_right _ _)
    · -- UniformContinuousOn on ℝ × B(0, R): depends only on `p`.
      have huc : UniformContinuousOn (witnessH 0) (closedBall (0 : Euc 1) R) :=
        (isCompact_closedBall 0 R).uniformContinuousOn_of_continuous hw0_cont.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc ⊢
      intro ε hε
      obtain ⟨δ, hδ, huc'⟩ := huc ε hε
      refine ⟨δ, hδ, fun ⟨x, p⟩ hp ⟨y, q⟩ hq hdist ↦ ?_⟩
      have hp' : p ∈ closedBall (0 : Euc 1) R :=
        mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hp.2).le
      have hq' : q ∈ closedBall (0 : Euc 1) R :=
        mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hq.2).le
      have hpq : dist p q < δ := (le_max_right (dist x y) (dist p q)).trans_lt hdist
      exact huc' p hp' q hq' hpq
    · have huc : UniformContinuousOn (fun p ↦ gradP witnessH 0 p) (closedBall (0 : Euc 1) R) :=
        (isCompact_closedBall 0 R).uniformContinuousOn_of_continuous
          ((hdiff_gp.continuous.comp h0p).continuousOn)
      rw [Metric.uniformContinuousOn_iff] at huc ⊢
      intro ε hε
      obtain ⟨δ, hδ, huc'⟩ := huc ε hε
      refine ⟨δ, hδ, fun ⟨x, p⟩ hp ⟨y, q⟩ hq hdist ↦ ?_⟩
      have hp' : p ∈ closedBall (0 : Euc 1) R :=
        mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hp.2).le
      have hq' : q ∈ closedBall (0 : Euc 1) R :=
        mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hq.2).le
      have hpq : dist p q < δ := (le_max_right (dist x y) (dist p q)).trans_lt hdist
      simpa [witnessH_gradP] using huc' p hp' q hq' hpq
  · -- AssumpA1.coercive
    let R : ℝ := 1 + Real.sqrt (2 * max M 0 + 1)
    refine ⟨R, by positivity, fun x p hp ↦ ?_⟩
    rw [hgradX0 x p, inner_zero_left, add_zero, Nat.cast_one, mul_one]
    have hp_le : ‖p‖ ≤ Real.sqrt (1 + ‖p‖ ^ 2) := by
      calc ‖p‖ = Real.sqrt (‖p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg p)).symm
        _ ≤ Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hdiff_ge : Real.sqrt (2 * max M 0 + 1) ≤ Real.sqrt (1 + ‖p‖ ^ 2) - 1 := by
      dsimp [R] at hp; linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff_ge 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have h1 : witnessH x p ^ 2 = (Real.sqrt (1 + ‖p‖ ^ 2) - 1) ^ 2 := by
      simp [witnessH, sub_sq]; ring
    rw [h1]
    have hMle : M ≤ max M 0 := le_max_left _ _
    linarith
  · -- AssumpA2.local_C1_bound: `Function.uncurry Φ (x, p)` is independent of `x`!
    let fH : Euc 1 → ℝ := fun p ↦ witnessH 0 p
    let fdH : Euc 1 → (Euc 1 × Euc 1 →L[ℝ] ℝ) := fun p ↦ fderiv ℝ (Function.uncurry witnessH) (0, p)
    let fGp : Euc 1 → Euc 1 := fun p ↦ gradP witnessH 0 p
    let fdGp : Euc 1 → (Euc 1 × Euc 1 →L[ℝ] Euc 1) :=
      fun p ↦ fderiv ℝ (Function.uncurry (gradP witnessH)) (0, p)
    let fHs : Euc 1 → (Euc 1 →L[ℝ] Euc 1 →L[ℝ] ℝ) := fun p ↦ hessPP witnessH 0 p
    let fdHs : Euc 1 → (Euc 1 × Euc 1 →L[ℝ] Euc 1 →L[ℝ] Euc 1 →L[ℝ] ℝ) :=
      fun p ↦ fderiv ℝ (Function.uncurry (hessPP witnessH)) (0, p)
    obtain ⟨C0, hC0, hb0⟩ := hindep _ fH hw0_cont R hR
    obtain ⟨C1, hC1, hb1⟩ := hindep _ fdH
      ((hs3.continuous_fderiv (by norm_num)).comp h0p) R hR
    obtain ⟨C2, hC2, hb2⟩ := hindep _ fGp (hdiff_gp.continuous.comp h0p) R hR
    obtain ⟨C3, hC3, hb3⟩ := hindep _ fdGp
      ((hdiff_gp.continuous_fderiv (by norm_num)).comp h0p) R hR
    obtain ⟨C4, hC4, hb4⟩ := hindep _ fHs (hdiff_hs.continuous.comp h0p) R hR
    obtain ⟨C5, hC5, hb5⟩ := hindep _ fdHs
      ((hdiff_hs.continuous_fderiv (by norm_num)).comp h0p) R hR
    let C : ℝ := max (max C0 C1) (max (max C2 C3) (max C4 C5))
    refine ⟨C, le_trans hC0 ((le_max_left _ _).trans (le_max_left _ _)), fun x p hp ↦ ?_⟩
    have hshift : ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
        (Φ : Euc 1 × Euc 1 → G) (hΦ_indep : ∀ y q : Euc 1, Φ (y, q) = Φ (0, q)),
        fderiv ℝ Φ (x, p) = fderiv ℝ Φ (0, p) := fun G _ _ Φ hΦ_indep ↦ by
      let T_shift : Euc 1 × Euc 1 → Euc 1 × Euc 1 := fun z ↦ (z.1 - x, z.2)
      have heq : Φ = Φ ∘ T_shift := by
        ext z; exact (hΦ_indep z.1 z.2).trans (hΦ_indep (z.1 - x) z.2).symm
      conv_lhs => rw [heq]
      have h0eq : T_shift (x, p) = (0, p) := Prod.ext (sub_self x) rfl
      by_cases hd : DifferentiableAt ℝ Φ (0, p)
      · rw [← h0eq] at hd
        have hT_fd : HasFDerivAt T_shift (ContinuousLinearMap.id ℝ (Euc 1 × Euc 1)) (x, p) := by
          have h1 : HasFDerivAt (fun z : Euc 1 × Euc 1 ↦ z.1 - x)
              (ContinuousLinearMap.fst ℝ (Euc 1) (Euc 1)) (x, p) :=
            ((hasFDerivAt_fst).fun_sub (hasFDerivAt_const x (x, p))).congr_fderiv (sub_zero _)
          exact (h1.prodMk hasFDerivAt_snd).congr_fderiv (by ext z <;> simp)
        have hcomp := (hd.hasFDerivAt.comp (x, p) hT_fd).fderiv
        rw [ContinuousLinearMap.comp_id, h0eq] at hcomp
        exact hcomp
      · have hnd : ¬DifferentiableAt ℝ (Φ ∘ T_shift) (x, p) := by
          intro hcd
          let S_inv : Euc 1 × Euc 1 → Euc 1 × Euc 1 := fun w ↦ (w.1 + x, w.2)
          have hs0 : S_inv (0, p) = (x, p) := Prod.ext (zero_add x) rfl
          have hΦ_eq : Φ = (Φ ∘ T_shift) ∘ S_inv := by
            ext w; simp [T_shift, S_inv]
          rw [hΦ_eq] at hd
          rw [← hs0] at hcd
          have hS_da : DifferentiableAt ℝ S_inv (0, p) :=
            (differentiableAt_fst.fun_add (differentiableAt_const _)).prodMk differentiableAt_snd
          exact hd (hcd.comp (0, p) hS_da)
        rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
    have hc0 : |witnessH x p| ≤ C := by
      have h1 : ‖fH p‖ ≤ C :=
        (hb0 x p hp).trans ((le_max_left _ _).trans (le_max_left _ _))
      dsimp only [fH] at h1
      rw [Real.norm_eq_abs] at h1
      exact h1
    have hc1 : ‖fderiv ℝ (Function.uncurry witnessH) (x, p)‖ ≤ C := by
      rw [hshift ℝ (Function.uncurry witnessH) (fun _ _ ↦ rfl)]
      exact (hb1 x p hp).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hc2 : ‖gradP witnessH x p‖ ≤ C := by
      have : gradP witnessH x p = fGp p := by simp [fGp, witnessH_gradP]
      rw [this]
      exact (hb2 x p hp).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    have hc3 : ‖fderiv ℝ (Function.uncurry (gradP witnessH)) (x, p)‖ ≤ C := by
      rw [hshift _ (Function.uncurry (gradP witnessH)) (fun y q ↦ by
        change gradP witnessH y q = gradP witnessH 0 q
        simp [witnessH_gradP])]
      exact (hb3 x p hp).trans
        ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    have hc4 : ‖hessPP witnessH x p‖ ≤ C := by
      have : hessPP witnessH x p = fHs p := by
        dsimp only [fHs]
        rw [hessPP_def, hessPP_def]
        have heq : (fun q ↦ fderiv ℝ (witnessH x) q) = fun q ↦ fderiv ℝ (witnessH 0) q := by
          ext q ξ; simp [witnessH_fderiv_p]
        rw [heq]
      rw [this]
      exact (hb4 x p hp).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hc5 : ‖fderiv ℝ (Function.uncurry (hessPP witnessH)) (x, p)‖ ≤ C := by
      rw [hshift _ (Function.uncurry (hessPP witnessH)) (fun y q ↦ by
        dsimp only [Function.uncurry]
        rw [hessPP_def, hessPP_def]
        have heq : (fun r ↦ fderiv ℝ (witnessH y) r) = fun r ↦ fderiv ℝ (witnessH 0) r := by
          ext r ξ; simp [witnessH_fderiv_p]
        rw [heq])]
      exact (hb5 x p hp).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩

/-- Witness control cost `c(x, a) = 1 - √(1 - ‖a‖²)` and drift `b(x, a) = -a`. -/
def witnessControlC (_ : Euc 1) (a : WitnessA) : ℝ :=
  1 - Real.sqrt (1 - ‖(a : Euc 1)‖ ^ 2)

/-- Witness control drift `b(x, a) = -a`. -/
def witnessControlB (_ : Euc 1) (a : WitnessA) : Euc 1 :=
  -(a : Euc 1)

theorem witness_controlRep : ControlRep WitnessA witnessH witnessControlC witnessControlB := by
  refine ⟨?_, ?_, ⟨1, zero_le_one, ?_⟩, ⟨1, zero_le_one, ?_⟩, fun x p ↦ ⟨?_, ?_⟩⟩
  · exact continuous_const.sub
      ((continuous_const.sub ((continuous_subtype_val.comp continuous_snd).norm.pow 2)).sqrt)
  · exact (continuous_subtype_val.comp continuous_snd).neg
  · intro x a
    have ha : ‖(a : Euc 1)‖ ≤ 1 := mem_closedBall_zero_iff.mp a.2
    have h0 : 0 ≤ 1 - ‖(a : Euc 1)‖ ^ 2 := by nlinarith [norm_nonneg (a : Euc 1)]
    have h1 : Real.sqrt (1 - ‖(a : Euc 1)‖ ^ 2) ≤ 1 :=
      calc Real.sqrt (1 - ‖(a : Euc 1)‖ ^ 2) ≤ Real.sqrt 1 :=
            Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (a : Euc 1)])
        _ = 1 := Real.sqrt_one
    rw [witnessControlC, abs_le]
    constructor <;> linarith [Real.sqrt_nonneg (1 - ‖(a : Euc 1)‖ ^ 2)]
  · intro x a
    simpa [witnessControlB] using mem_closedBall_zero_iff.mp a.2
  · intro a
    dsimp [witnessH, witnessControlC, witnessControlB]
    have ha : ‖(a : Euc 1)‖ ≤ 1 := mem_closedBall_zero_iff.mp a.2
    have hnonneg : 0 ≤ 1 - ‖(a : Euc 1)‖ ^ 2 := by nlinarith [norm_nonneg (a : Euc 1)]
    have hcs : Real.sqrt (1 - ‖(a : Euc 1)‖ ^ 2) + ‖p‖ * ‖(a : Euc 1)‖ ≤
        Real.sqrt (1 + ‖p‖ ^ 2) := by
      have hsq : (Real.sqrt (1 - ‖(a : Euc 1)‖ ^ 2) + ‖p‖ * ‖(a : Euc 1)‖) ^ 2 ≤
          1 + ‖p‖ ^ 2 := by
        have hrem : 0 ≤ (‖(a : Euc 1)‖ - ‖p‖ * Real.sqrt (1 - ‖(a : Euc 1)‖ ^ 2)) ^ 2 :=
          sq_nonneg _
        have hsqrt2 : Real.sqrt (1 - ‖(a : Euc 1)‖ ^ 2) ^ 2 = 1 - ‖(a : Euc 1)‖ ^ 2 :=
          Real.sq_sqrt hnonneg
        nlinarith
      have hnonneg2 : 0 ≤ Real.sqrt (1 - ‖(a : Euc 1)‖ ^ 2) + ‖p‖ * ‖(a : Euc 1)‖ := by
        positivity
      rw [← Real.sqrt_sq hnonneg2]
      exact Real.sqrt_le_sqrt hsq
    have hinn : -⟪p, -(a : Euc 1)⟫_ℝ ≤ ‖p‖ * ‖(a : Euc 1)‖ := by
      rw [inner_neg_right, neg_neg]
      exact real_inner_le_norm p (a : Euc 1)
    linarith
  · let den : ℝ := Real.sqrt (1 + ‖p‖ ^ 2)
    have hden_pos : 0 < den := Real.sqrt_pos.mpr (by positivity)
    let a_min : WitnessA := ⟨(1 / den) • p, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_one_div,
        abs_of_pos hden_pos, one_div_mul_eq_div, div_le_one hden_pos]
      calc ‖p‖ = Real.sqrt (‖p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg p)).symm
        _ ≤ Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)⟩
    refine ⟨a_min, ?_⟩
    dsimp [witnessH, witnessControlC, witnessControlB, a_min]
    have hsq_den : den ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hna : 1 - ‖(1 / den) • p‖ ^ 2 = (1 / den) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_one_div, abs_of_pos hden_pos, mul_pow,
        one_div_pow]
      field_simp [hden_pos.ne']
      linarith
    have hsqrt_a : Real.sqrt (1 - ‖(1 / den) • p‖ ^ 2) = 1 / den := by
      rw [hna, Real.sqrt_sq (by positivity)]
    have hinn_a : ⟪p, -((1 / den) • p)⟫_ℝ = -(‖p‖ ^ 2 / den) := by
      rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    rw [hsqrt_a, hinn_a]
    have hden_ne : den ≠ 0 := hden_pos.ne'
    field_simp
    linarith [hsq_den]

private theorem abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun _ _ ↦ Real.differentiableAt_sin)
    (fun z _ ↦ by simpa [Real.deriv_sin, Real.norm_eq_abs] using Real.abs_cos_le_one z)
    (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs, one_mul] using hmv

/-- Closed-slab nonzero perturbation `u⁰(x, t) = t * sin(x₀)` for `n = 1, T = 1`. -/
private def unitSinTimeParabolic (hT : (0 : ℝ) < 1) : XT 1 hT (1 / 2) :=
  let hα1 : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  let e0 : Euc 1 →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))
  have he0_apply : ∀ y : Euc 1, e0 y = y 0 := fun y ↦ by
    dsimp only [e0]
    rw [innerSL_apply_apply, PiLp.inner_apply]
    simp [RCLike.inner_apply, PiLp.single_apply]
  have he0_norm : ‖e0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    simpa [Real.norm_eq_abs, he0_apply y, one_mul] using PiLp.norm_apply_le y 0
  have hsp0_cont : Continuous (fun p : Slab 1 1 ↦ slabSpace p 0) := by
    rw [show (fun p : Slab 1 1 ↦ slabSpace p 0) = e0 ∘ slabSpace from
      funext fun p ↦ (he0_apply _).symm]
    exact e0.continuous.comp continuous_slabSpace
  let uBCF : Slab 1 1 →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p ↦ slabTimeVal p * Real.sin (slabSpace p 0))
      (continuous_slabTimeVal.mul (Real.continuous_sin.comp hsp0_cont))
      1 fun p ↦ by
        have ht1 : |slabTimeVal p| ≤ 1 :=
          abs_le.mpr ⟨by linarith [slabTimeVal_nonneg p], slabTimeVal_le p⟩
        calc ‖slabTimeVal p * Real.sin (slabSpace p 0)‖
            = |slabTimeVal p| * |Real.sin (slabSpace p 0)| := by rw [Real.norm_eq_abs, abs_mul]
          _ ≤ 1 * 1 := mul_le_mul ht1 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul _
  let uxBCF : Slab 1 1 →ᵇ (Euc 1 →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p ↦ (slabTimeVal p * Real.cos (slabSpace p 0)) • e0)
      ((continuous_slabTimeVal.mul (Real.continuous_cos.comp hsp0_cont)).smul continuous_const)
      1 fun p ↦ by
        have ht1 : |slabTimeVal p| ≤ 1 :=
          abs_le.mpr ⟨by linarith [slabTimeVal_nonneg p], slabTimeVal_le p⟩
        calc ‖(slabTimeVal p * Real.cos (slabSpace p 0)) • e0‖
            = |slabTimeVal p * Real.cos (slabSpace p 0)| * ‖e0‖ := by
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ (1 * 1) * 1 := mul_le_mul (by
              rw [abs_mul]; exact mul_le_mul ht1 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one)
              he0_norm (norm_nonneg _) (by norm_num)
          _ = 1 := by ring
  have hsr_e0 : ‖e0.smulRight e0‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, one_mul]
      have h1 : |e0 ξ| ≤ 1 * ‖ξ‖ :=
        calc |e0 ξ| = ‖e0 ξ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖e0‖ * ‖ξ‖ := e0.le_opNorm ξ
          _ ≤ 1 * ‖ξ‖ := by gcongr
      simpa [one_mul, mul_one] using mul_le_mul h1 he0_norm (norm_nonneg _) (by positivity)
  let uxxMap : Slab 1 1 → (Euc 1 →L[ℝ] Euc 1 →L[ℝ] ℝ) := fun p ↦
    (-(slabTimeVal p * Real.sin (slabSpace p 0))) • (e0.smulRight e0)
  have huxx_cont : Continuous uxxMap :=
    (continuous_slabTimeVal.mul (Real.continuous_sin.comp hsp0_cont)).neg.smul continuous_const
  have huxx_bd : ∀ p, ‖uxxMap p‖ ≤ 1 := fun p ↦ by
    have ht1 : |slabTimeVal p| ≤ 1 :=
      abs_le.mpr ⟨by linarith [slabTimeVal_nonneg p], slabTimeVal_le p⟩
    calc ‖uxxMap p‖ =
          |slabTimeVal p * Real.sin (slabSpace p 0)| * ‖e0.smulRight e0‖ := by
          simp [uxxMap, norm_smul, Real.norm_eq_abs]
      _ ≤ (1 * 1) * 1 := mul_le_mul (by
          rw [abs_mul]; exact mul_le_mul ht1 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one)
          hsr_e0 (norm_nonneg _) (by norm_num)
      _ = 1 := by ring
  let uxxBCF : Slab 1 1 →ᵇ (Euc 1 →L[ℝ] Euc 1 →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup uxxMap huxx_cont 1 huxx_bd
  have huxx_mem : MemHolder (1 / 2) (uxxBCF : Slab 1 1 → Euc 1 →L[ℝ] Euc 1 →L[ℝ] ℝ) := by
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    exact (holderWith_of_norm_le (C := 2) (r := 1 / 2) fun p q ↦ by
        by_cases hpq : dist p q ≤ 1
        · have htm : |slabTimeVal p - slabTimeVal q| ≤ dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := by
            have h1 := abs_slabTime_sub_le_of_dist_le_one p q hpq
            by_cases h0 : dist p q = 0
            · rw [show |slabTimeVal p - slabTimeVal q| = 0 from
                le_antisymm (h1.trans_eq h0) (abs_nonneg _)]
              exact Real.rpow_nonneg dist_nonneg _
            · have hpos : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
              calc |slabTimeVal p - slabTimeVal q| ≤ dist p q := h1
                _ = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hpos hpq (by norm_num)
          have hsp : |slabSpace p 0 - slabSpace q 0| ≤ dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := by
            have hdx : |slabSpace p 0 - slabSpace q 0| ≤ dist p q := by
              calc |slabSpace p 0 - slabSpace q 0| = ‖slabSpace p 0 - slabSpace q 0‖ :=
                    (Real.norm_eq_abs _).symm
                _ ≤ ‖slabSpace p - slabSpace q‖ := by
                    simpa using PiLp.norm_apply_le (slabSpace p - slabSpace q) 0
                _ ≤ dist p q := by simpa [dist_eq_norm] using dist_slabSpace_le p q
            by_cases h0 : dist p q = 0
            · rw [show |slabSpace p 0 - slabSpace q 0| = 0 from
                le_antisymm (hdx.trans_eq h0) (abs_nonneg _)]
              exact Real.rpow_nonneg dist_nonneg _
            · have hpos : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
              calc |slabSpace p 0 - slabSpace q 0| ≤ dist p q := hdx
                _ = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hpos hpq (by norm_num)
          have hsin : |Real.sin (slabSpace p 0) - Real.sin (slabSpace q 0)| ≤
              |slabSpace p 0 - slabSpace q 0| := abs_sin_sub_sin_le _ _
          have htp : |slabTimeVal p| ≤ 1 :=
            abs_le.mpr ⟨by linarith [slabTimeVal_nonneg p], slabTimeVal_le p⟩
          have hdif : |slabTimeVal p * Real.sin (slabSpace p 0) -
              slabTimeVal q * Real.sin (slabSpace q 0)| ≤
              2 * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := by
            have hsplit : slabTimeVal p * Real.sin (slabSpace p 0) -
                slabTimeVal q * Real.sin (slabSpace q 0) =
                (slabTimeVal p - slabTimeVal q) * Real.sin (slabSpace q 0) +
                  slabTimeVal p * (Real.sin (slabSpace p 0) - Real.sin (slabSpace q 0)) := by ring
            rw [hsplit]
            calc |((slabTimeVal p - slabTimeVal q) * Real.sin (slabSpace q 0)) +
                  (slabTimeVal p * (Real.sin (slabSpace p 0) - Real.sin (slabSpace q 0)))|
                ≤ |(slabTimeVal p - slabTimeVal q) * Real.sin (slabSpace q 0)| +
                    |slabTimeVal p * (Real.sin (slabSpace p 0) - Real.sin (slabSpace q 0))| :=
                  abs_add_le _ _
              _ = |slabTimeVal p - slabTimeVal q| * |Real.sin (slabSpace q 0)| +
                    |slabTimeVal p| * |Real.sin (slabSpace p 0) - Real.sin (slabSpace q 0)| := by
                  rw [abs_mul, abs_mul]
              _ ≤ dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) * 1 + 1 * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := by
                  gcongr
                  · exact Real.abs_sin_le_one _
                  · exact hsin.trans hsp
              _ = 2 * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := by ring
          calc ‖uxxMap p - uxxMap q‖
              = |slabTimeVal p * Real.sin (slabSpace p 0) -
                    slabTimeVal q * Real.sin (slabSpace q 0)| * ‖e0.smulRight e0‖ := by
                dsimp only [uxxMap]
                rw [← sub_smul,
                  show -(slabTimeVal p * Real.sin (slabSpace p 0)) -
                      -(slabTimeVal q * Real.sin (slabSpace q 0)) =
                    -(slabTimeVal p * Real.sin (slabSpace p 0) -
                      slabTimeVal q * Real.sin (slabSpace q 0)) by ring,
                  norm_smul, Real.norm_eq_abs, abs_neg]
            _ ≤ (2 * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ)) * 1 := by gcongr
            _ = ((2 : ℝ≥0) : ℝ) * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := by norm_num
        · have hgt : (1 : ℝ) ≤ dist p q := (not_le.mp hpq).le
          have hrpow : (1 : ℝ) ≤ dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) :=
            Real.one_le_rpow hgt (by norm_num)
          calc ‖uxxMap p - uxxMap q‖ ≤ ‖uxxMap p‖ + ‖uxxMap q‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (huxx_bd p) (huxx_bd q)
            _ = ((2 : ℝ≥0) : ℝ) * 1 := by norm_num
            _ ≤ ((2 : ℝ≥0) : ℝ) * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := by gcongr).memHolder
  let uxxHol : HolderSpace (1 / 2) (Slab 1 1) (Euc 1 →L[ℝ] Euc 1 →L[ℝ] ℝ) :=
    HolderSpace.ofBoundedContinuousFunction uxxBCF huxx_mem
  have hut_cont : Continuous (fun p : Slab 1 1 ↦ Real.sin (slabSpace p 0)) :=
    Real.continuous_sin.comp hsp0_cont
  let utBCF : Slab 1 1 →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p ↦ Real.sin (slabSpace p 0)) hut_cont
      1 fun p ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _
  have hut_mem : MemHolder (1 / 2) (utBCF : Slab 1 1 → ℝ) := by
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    exact (holderWith_of_norm_le (C := 2) (r := 1 / 2) fun p q ↦ by
        by_cases hpq : dist p q ≤ 1
        · have hdx : |slabSpace p 0 - slabSpace q 0| ≤ dist p q := by
            calc |slabSpace p 0 - slabSpace q 0| = ‖slabSpace p 0 - slabSpace q 0‖ :=
                  (Real.norm_eq_abs _).symm
              _ ≤ ‖slabSpace p - slabSpace q‖ := by
                  simpa using PiLp.norm_apply_le (slabSpace p - slabSpace q) 0
              _ ≤ dist p q := by simpa [dist_eq_norm] using dist_slabSpace_le p q
          have hsp : |slabSpace p 0 - slabSpace q 0| ≤ dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := by
            by_cases h0 : dist p q = 0
            · rw [show |slabSpace p 0 - slabSpace q 0| = 0 from
                le_antisymm (hdx.trans_eq h0) (abs_nonneg _)]
              exact Real.rpow_nonneg dist_nonneg _
            · have hpos : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
              calc |slabSpace p 0 - slabSpace q 0| ≤ dist p q := hdx
                _ = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hpos hpq (by norm_num)
          calc ‖Real.sin (slabSpace p 0) - Real.sin (slabSpace q 0)‖
              = |Real.sin (slabSpace p 0) - Real.sin (slabSpace q 0)| := Real.norm_eq_abs _
            _ ≤ |slabSpace p 0 - slabSpace q 0| := abs_sin_sub_sin_le _ _
            _ ≤ dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := hsp
            _ ≤ ((2 : ℝ≥0) : ℝ) * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := by
                norm_num; exact le_mul_of_one_le_left (Real.rpow_nonneg dist_nonneg _) (by norm_num)
        · have hgt : (1 : ℝ) ≤ dist p q := (not_le.mp hpq).le
          have hrpow : (1 : ℝ) ≤ dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) :=
            Real.one_le_rpow hgt (by norm_num)
          calc ‖Real.sin (slabSpace p 0) - Real.sin (slabSpace q 0)‖
              ≤ ‖Real.sin (slabSpace p 0)‖ + ‖Real.sin (slabSpace q 0)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by
                simpa [Real.norm_eq_abs] using
                  add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
            _ = ((2 : ℝ≥0) : ℝ) * 1 := by norm_num
            _ ≤ ((2 : ℝ≥0) : ℝ) * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := by gcongr).memHolder
  let utHol : HolderSpace (1 / 2) (Slab 1 1) ℝ :=
    HolderSpace.ofBoundedContinuousFunction utBCF hut_mem
  ParabolicC2HolderSpace.mk uBCF uxBCF uxxHol utHol
    (fun t x ↦ by
      have he0d : HasFDerivAt (fun y : Euc 1 ↦ y 0) e0 x := by
        rw [show (fun y : Euc 1 ↦ y 0) = e0 from funext fun y ↦ (he0_apply y).symm]
        exact e0.hasFDerivAt
      have hsin := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x he0d
      have hsc := (hasFDerivAt_const (t : ℝ) x).mul hsin
      have hu_eq : (fun y : Euc 1 ↦ uBCF (slabMk y t)) =
          fun y : Euc 1 ↦ (t : ℝ) * Real.sin (y 0) := by
        ext y
        dsimp only [uBCF]
        rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, slabTimeVal_slabMk,
          slabSpace_slabMk]
      have hux_eq : uxBCF (slabMk x t) = ((t : ℝ) * Real.cos (x 0)) • e0 := by
        dsimp only [uxBCF]
        rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, slabTimeVal_slabMk,
          slabSpace_slabMk]
      rw [hu_eq, hux_eq]
      refine hsc.congr_fderiv ?_
      ext ξ
      simp; ring)
    (fun t x ↦ by
      have he0d : HasFDerivAt (fun y : Euc 1 ↦ y 0) e0 x := by
        rw [show (fun y : Euc 1 ↦ y 0) = e0 from funext fun y ↦ (he0_apply y).symm]
        exact e0.hasFDerivAt
      have hcos := (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x he0d
      have hsc := (hasFDerivAt_const (t : ℝ) x).mul hcos
      have hf : HasFDerivAt (fun y : Euc 1 ↦ ((t : ℝ) * Real.cos (y 0)) • e0)
          ((-(t : ℝ) * Real.sin (x 0)) • (e0.smulRight e0)) x := by
        have hsc' := hsc.smul_const e0
        refine hsc'.congr_fderiv ?_
        ext ξ h
        simp [ContinuousLinearMap.smulRight_apply]
        ring
      have hux_fn : (fun y : Euc 1 ↦ uxBCF (slabMk y t)) =
          fun y : Euc 1 ↦ ((t : ℝ) * Real.cos (y 0)) • e0 := by
        ext y
        dsimp only [uxBCF]
        rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, slabTimeVal_slabMk,
          slabSpace_slabMk]
      have huxx_eq : uxxHol (slabMk x t) =
          (-(t : ℝ) * Real.sin (x 0)) • (e0.smulRight e0) := by
        dsimp only [uxxHol]
        rw [HolderSpace.ofBoundedContinuousFunction_apply]
        dsimp only [uxxBCF]
        rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        dsimp only [uxxMap]
        rw [slabTimeVal_slabMk, slabSpace_slabMk, neg_mul]
      rw [hux_fn, huxx_eq]
      exact hf)
    (fun x t ↦ by
      have hev : timeExtension hT.le uBCF x =ᶠ[𝓝[Icc (0 : ℝ) 1] (t : ℝ)]
          fun s : ℝ ↦ s * Real.sin (x 0) := by
        refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
        rw [timeExtension_def]
        dsimp only
        rw [projIcc_of_mem hT.le hs]
        dsimp only [uBCF]
        rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, slabTimeVal_slabMk,
          slabSpace_slabMk]
      have hd : HasDerivAt (fun s : ℝ ↦ s * Real.sin (x 0)) (Real.sin (x 0)) t := by
        simpa using (hasDerivAt_id (t : ℝ)).mul_const (Real.sin (x 0))
      have hut_eq : utHol (slabMk x t) = Real.sin (x 0) := by
        dsimp only [utHol]
        rw [HolderSpace.ofBoundedContinuousFunction_apply]
        dsimp only [utBCF]
        rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, slabSpace_slabMk]
      have ht_val : timeExtension hT.le uBCF x (t : ℝ) = (t : ℝ) * Real.sin (x 0) := by
        rw [timeExtension_def]
        dsimp only
        rw [projIcc_of_mem hT.le t.2]
        dsimp only [uBCF]
        rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, slabTimeVal_slabMk,
          slabSpace_slabMk]
      rw [hut_eq]
      exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev ht_val)

/-- Unconditional non-degenerate joint-hypothesis witness simultaneously instantiating
Theorems 3.1, 3.2, and Corollary 4.2 with nonzero initial error `u⁰ ≠ u` (`Du⁰ ≠ Du`). -/
theorem witness_sections_2_to_4 :
    ∃ (u_sol u₀_newt : XT 1 zero_lt_one (1 / 2))
      (a_pol : ℕ → Slab 1 1 → WitnessA) (u_pol : ℕ → XT 1 zero_lt_one (1 / 2)),
      AssumpA1 witnessH ∧
      AssumpA2 witnessH ∧
      ControlRep WitnessA witnessH witnessControlC witnessControlB ∧
      IsClassicalHJBSol witnessH 0 u_sol ∧
      IsAdmissibleInit 0 u₀_newt ∧
      u₀_newt ≠ u_sol ∧
      gradSupNorm (u₀_newt - u_sol) ≠ 0 ∧
      IsPolicyIterationSeq witnessControlC witnessControlB 0 a_pol u_pol ∧
      u_pol 0 ≠ u_sol := by
  have hT : (0 : ℝ) < 1 := zero_lt_one
  have hα₀ : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hα₁ : (1 / 2 : ℝ≥0) < 1 := by norm_num
  obtain ⟨hA1, hA2⟩ := witnessH_assumpA1_A2
  have hrep := witness_controlRep
  have hsol : IsClassicalHJBSol witnessH 0 (0 : XT 1 hT (1 / 2)) := by
    refine ⟨by simp, fun p ↦ ?_⟩
    simp [witnessH]
  let u0_raw := unitSinTimeParabolic hT
  have hu0_nz : gradVec u0_raw (slabMk 0 ⟨1, right_mem_Icc.2 hT.le⟩) 0 = 1 := by
    dsimp only [u0_raw, unitSinTimeParabolic]
    rw [gradVec_apply, spatialFDerivL_mk, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      slabTimeVal_slabMk, slabSpace_slabMk, _root_.smul_apply, smul_eq_mul,
      innerSL_apply_apply]
    simp
  obtain ⟨δ₀, _, hδ₀, _, _, _, _⟩ :=
    theorem_3_2_local_quadratic_convergence hT hα₀ hα₁ hA2 hsol
  let ε : ℝ := δ₀ / (‖u0_raw‖ + 1)
  have hε_pos : 0 < ε := div_pos hδ₀ (by positivity)
  let u₀_newt : XT 1 hT (1 / 2) := ε • u0_raw
  have hu0_adm : IsAdmissibleInit 0 u₀_newt := by
    rw [isAdmissibleInit_iff]
    ext x
    dsimp only [u₀_newt, u0_raw, unitSinTimeParabolic]
    rw [spatialTrace_apply, ParabolicC2HolderSpace.smul_apply, smul_eq_mul, mk_apply,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup, slabTimeVal_slabMk, initTime_val]
    simp
  have hu0_ne : u₀_newt ≠ 0 := by
    intro h0
    have := congrArg (fun z : XT 1 hT (1 / 2) ↦
      gradVec z (slabMk 0 ⟨1, right_mem_Icc.2 hT.le⟩) 0) h0
    simp only [gradVec_zero, PiLp.zero_apply, u₀_newt, gradVec_smul, PiLp.smul_apply,
      smul_eq_mul, hu0_nz, mul_one] at this
    exact hε_pos.ne' this
  have hgrad_ne : gradSupNorm (u₀_newt - 0) ≠ 0 := by
    intro h0
    have hle := le_gradSupNorm (u₀_newt - 0) (slabMk 0 ⟨1, right_mem_Icc.2 hT.le⟩)
    rw [h0] at hle
    have hz : gradVec (u₀_newt - 0) (slabMk 0 ⟨1, right_mem_Icc.2 hT.le⟩) = 0 :=
      norm_le_zero_iff.mp hle
    have hz0 := congrArg (fun v : Euc 1 ↦ v 0) hz
    simp only [sub_zero, u₀_newt, gradVec_smul, PiLp.smul_apply, smul_eq_mul, hu0_nz, mul_one,
      PiLp.zero_apply] at hz0
    exact hε_pos.ne' hz0
  -- Construct non-degenerate exact policy-iteration sequence `(a_pol, u_pol)`:
  let a0_val : WitnessA := ⟨(1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ), by
    rw [mem_closedBall_zero_iff, norm_smul, PiLp.norm_single]
    norm_num⟩
  let c0 : ℝ := witnessControlC 0 a0_val
  have hc0_pos : 0 < c0 := by
    dsimp [witnessControlC, c0, a0_val]
    rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, sub_pos, Real.sqrt_lt' zero_lt_one]
    norm_num
  let linTime : XT 1 hT (1 / 2) :=
    let tBCF : Slab 1 1 →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        slabTimeVal continuous_slabTimeVal 1 fun p ↦ by
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [slabTimeVal_nonneg p], slabTimeVal_le p⟩
    ParabolicC2HolderSpace.mk tBCF 0 0 (HolderSpace.const 1)
      (fun t x ↦ by
        have ht_fn : (fun y : Euc 1 ↦ tBCF (slabMk y t)) = fun _ ↦ (t : ℝ) := by
          ext y; dsimp only [tBCF]
          rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, slabTimeVal_slabMk]
        rw [ht_fn]
        simpa using hasFDerivAt_const (t : ℝ) x)
      (fun _ x ↦ by simpa using hasFDerivAt_const (0 : Euc 1 →L[ℝ] ℝ) x)
      (fun x t ↦ by
        have hev : timeExtension hT.le tBCF x =ᶠ[𝓝[Icc (0 : ℝ) 1] (t : ℝ)] (id : ℝ → ℝ) := by
          refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
          rw [timeExtension_def]
          dsimp only
          rw [projIcc_of_mem hT.le hs]
          dsimp only [tBCF]
          rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, slabTimeVal_slabMk]
          rfl
        have ht_val : timeExtension hT.le tBCF x (t : ℝ) = (t : ℝ) := by
          rw [timeExtension_def]
          dsimp only
          rw [projIcc_of_mem hT.le t.2]
          dsimp only [tBCF]
          rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, slabTimeVal_slabMk]
        simpa using (hasDerivAt_id (t : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev ht_val)
  let u0_lin : XT 1 hT (1 / 2) := (-c0) • linTime
  let u_pol := newtonSeq hα₀ hα₁ hA2 0 u0_lin
  let a_sel : XT 1 hT (1 / 2) → Slab 1 1 → WitnessA := fun w p ↦
    let q := gradVec w p
    let den := Real.sqrt (1 + ‖q‖ ^ 2)
    ⟨(1 / den) • q, by
      have hden : 0 < den := Real.sqrt_pos.mpr (by positivity)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_one_div,
        abs_of_pos hden, one_div_mul_eq_div, div_le_one hden]
      calc ‖q‖ = Real.sqrt (‖q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg q)).symm
        _ ≤ Real.sqrt (1 + ‖q‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)⟩
  let a_pol : ℕ → Slab 1 1 → WitnessA
    | 0 => fun _ ↦ a0_val
    | k + 1 => a_sel (u_pol k)
  have hu_pol0_ne : u_pol 0 ≠ 0 := by
    intro h0
    have hp := congrArg (fun z : XT 1 hT (1 / 2) ↦
      valueL z (slabMk 0 ⟨1, right_mem_Icc.2 hT.le⟩)) h0
    dsimp only [u_pol, u0_lin, linTime] at hp
    rw [newtonSeq_zero, ParabolicC2HolderSpace.smul_apply, valueL_mk, smul_eq_mul,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup, slabTimeVal_slabMk,
      Subtype.coe_mk, mul_one, ParabolicC2HolderSpace.zero_apply, neg_eq_zero] at hp
    exact hc0_pos.ne' hp
  have ha_min : ∀ (w : XT 1 hT (1 / 2)) (p : Slab 1 1) (a' : WitnessA),
      witnessControlC (slabSpace p) (a_sel w p) +
          ⟪gradVec w p, witnessControlB (slabSpace p) (a_sel w p)⟫_ℝ ≤
        witnessControlC (slabSpace p) a' +
          ⟪gradVec w p, witnessControlB (slabSpace p) a'⟫_ℝ := by
    intro w p a'
    let q := gradVec w p
    let den := Real.sqrt (1 + ‖q‖ ^ 2)
    have hden : 0 < den := Real.sqrt_pos.mpr (by positivity)
    have hsq_den : den ^ 2 = 1 + ‖q‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hna : 1 - ‖(1 / den) • q‖ ^ 2 = (1 / den) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_one_div, abs_of_pos hden, mul_pow,
        one_div_pow]
      field_simp [hden.ne']
      linarith
    have heq_w : witnessControlC (slabSpace p) (a_sel w p) +
        ⟪q, witnessControlB (slabSpace p) (a_sel w p)⟫_ℝ = witnessH (slabSpace p) q := by
      dsimp only [witnessControlC, witnessControlB, a_sel, witnessH]
      change (1 - Real.sqrt (1 - ‖(1 / den) • q‖ ^ 2)) + ⟪q, -((1 / den) • q)⟫_ℝ = 1 - den
      rw [hna, Real.sqrt_sq (by positivity), inner_neg_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp [hden.ne']
      linarith [hsq_den]
    rw [heq_w]
    exact (hrep.inf_eq (slabSpace p) q).1 a'
  have hpol_seq : IsPolicyIterationSeq witnessControlC witnessControlB 0 a_pol u_pol := by
    refine ⟨fun k ↦ ?_, fun k p a' ↦ ha_min (u_pol k) p a'⟩
    cases k with
    | zero =>
      have hu0 : u_pol 0 = u0_lin := newtonSeq_zero hα₀ hα₁ hA2 0 u0_lin
      have ha0 : a_pol 0 = fun _ ↦ a0_val := rfl
      rw [hu0, ha0]
      refine ⟨?_, fun p ↦ ?_⟩
      · ext x
        dsimp only [u0_lin, linTime]
        rw [spatialTrace_apply, ParabolicC2HolderSpace.smul_apply, smul_eq_mul, mk_apply,
          BoundedContinuousFunction.coe_ofNormedAddCommGroup, slabTimeVal_slabMk, initTime_val]
        simp
      · have htd : timeDerivL u0_lin p = -c0 := by
          dsimp only [u0_lin, linTime]
          rw [map_smul, HolderSpace.smul_apply, smul_eq_mul, timeDerivL_mk,
            HolderSpace.const_apply, mul_one]
        have hgd : gradVec u0_lin p = 0 := by
          dsimp only [u0_lin, linTime]
          rw [gradVec_smul, gradVec_def, spatialFDerivL_mk]
          simp
        have hlp : laplVal u0_lin p = 0 := by
          dsimp only [u0_lin, linTime]
          rw [laplVal_smul, laplVal_def]
          simp
        change timeDerivL u0_lin p + witnessControlC (slabSpace p) a0_val +
          ⟪gradVec u0_lin p, witnessControlB (slabSpace p) a0_val⟫_ℝ - laplVal u0_lin p = 0
        rw [htd, hgd, hlp, inner_zero_left]
        dsimp [c0, witnessControlC]
        ring
    | succ k =>
      have hstep : u_pol (k + 1) = newtonStep hα₀ hα₁ hA2 0 (u_pol k) :=
        newtonSeq_succ hα₀ hα₁ hA2 0 u0_lin k
      have ha1 : a_pol (k + 1) = a_sel (u_pol k) := rfl
      rw [hstep, ha1]
      refine ⟨newtonStep_init hα₀ hα₁ hA2 0 (u_pol k), fun p ↦ ?_⟩
      have hpde := newtonStep_pde hα₀ hα₁ hA2 0 (u_pol k) p
      have hdiff : DifferentiableAt ℝ (witnessH (slabSpace p)) (gradVec (u_pol k) p) :=
        ((hA2.smooth.differentiable (by simp)).comp
          ((differentiable_const (slabSpace p)).prodMk differentiable_id)) (gradVec (u_pol k) p)
      obtain ⟨hb_eq, hc_eq⟩ := control_envelope_identity hrep hdiff (ha_min (u_pol k) p)
      change timeDerivL (newtonStep hα₀ hα₁ hA2 0 (u_pol k)) p +
          witnessControlC (slabSpace p) (a_sel (u_pol k) p) +
          ⟪gradVec (newtonStep hα₀ hα₁ hA2 0 (u_pol k)) p,
            witnessControlB (slabSpace p) (a_sel (u_pol k) p)⟫_ℝ -
          laplVal (newtonStep hα₀ hα₁ hA2 0 (u_pol k)) p = 0
      rw [← hb_eq, ← hc_eq,
        real_inner_comm (gradP witnessH (slabSpace p) (gradVec (u_pol k) p))]
      linarith
  exact ⟨0, u₀_newt, a_pol, u_pol, hA1, hA2, hrep, hsol, hu0_adm, hu0_ne, hgrad_ne,
    hpol_seq, hu_pol0_ne⟩

end Papers.arxiv_2611_15678
