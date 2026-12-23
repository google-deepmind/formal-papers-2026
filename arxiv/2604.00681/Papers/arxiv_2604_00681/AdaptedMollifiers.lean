/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rita Ferreira, Diogo A. Gomes, Bashayer H. Majrashi (source paper);
Formal Papers contributors (Lean 4 formalization)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rita Ferreira, Diogo A. Gomes, Bashayer H.
   Majrashi, "Weak-Strong Uniqueness for Second-Order Mean-Field Games", arXiv:2604.00681 (v2),
   https://arxiv.org/abs/2604.00681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00681.Mollifiers

/-!
# Derivative Commutation and Coefficient-Adapted Double Mollification (Lemma 2.6)

This module builds on `Mollifiers.lean` to establish:

1. Commutation of `periodicMollify` with weak gradients and weak Laplacians, plus equivalence
   between `C^∞_per`-tested and `C^1_per`-tested periodic weak gradients and weak Hessians.
2. **Coefficient-adapted double mollification** (`Lemma 2.6`, `\label{lem:adapted-mollification}`):
   `doublePeriodicMollify`, `adaptedEta`, and `adaptedV`, with sharp `L^r` / `W^{1,γ}` bounds,
   strong convergence as `δ → 0+`, and the exact cancellation identity `\eqref{eq:int=0}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ENNReal InnerProductSpace NNReal Gradient Laplacian

namespace Papers.arxiv_2604_00681

/-! ### 1. Weak Derivative Commutation and Smooth Test Equivalence -/

section WeakDerivativeCommutation

private lemma IsPeriodicContDiff.laplacian_of_two {d : ℕ} {f : Euc d → ℝ}
    (hf : IsPeriodicContDiff 2 f) : IsPeriodicContDiff 0 (Δ f) :=
  (show IsPeriodicContDiff ((0 : WithTop ℕ∞) + 2) f by simpa using hf).laplacian_periodic

/-- Gradient commutation: `∇ (periodicMollify δ u) = periodicMollify δ g` when
`HasPeriodicWeakGrad u g`. -/
theorem gradient_periodicMollify_eq {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {u : Euc d → ℝ}
    {g : Euc d → Euc d} (hg : HasPeriodicWeakGrad u g) :
    ∇ (periodicMollify δ hδ u) = periodicMollify δ hδ g := by
  have hu_sm := isPeriodicContDiff_periodicMollify hδ hg.integrable
  have hu_sm1 : IsPeriodicContDiff 1 (periodicMollify δ hδ u) :=
    hu_sm.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg_sm := isPeriodicContDiff_periodicMollify hδ hg.integrable_grad
  refine eq_of_isUnitPeriodic_of_continuous_of_ae_eq hu_sm1.gradient_of_one.1.continuous
    hg_sm.1.continuous hu_sm1.gradient_of_one.2 hg_sm.2 ?_
  have hcoord : ∀ i : Fin d,
      (fun x ↦ ∇ (periodicMollify δ hδ u) x i) =ᵐ[torusMeasure d]
        (fun x ↦ periodicMollify δ hδ g x i) := fun i ↦ by
    have hint_diff : Integrable
        (fun x ↦ ∇ (periodicMollify δ hδ u) x i - periodicMollify δ hδ g x i)
        (torusMeasure d) := by
      have h1 := ((hu_sm1.gradient_of_one.proj i).of_le bot_le).integrable
      have h2 := ((hg_sm.proj i).of_le bot_le).integrable
      exact h1.sub h2
    have hae := ae_eq_zero_of_integral_periodic_contDiff_mul_eq_zero hint_diff fun ψ hψ ↦ ?_
    · filter_upwards [hae] with x hx
      exact sub_eq_zero.mp hx
    have hψ1 : IsPeriodicContDiff 1 ψ := hψ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hψ0 : IsPeriodicContDiff 0 ψ := hψ.of_le bot_le
    have hpψ_sm := isPeriodicContDiff_periodicMollify hδ hψ0.integrable
    have hpψ1 : IsPeriodicContDiff 1 (periodicMollify δ hδ ψ) :=
      hpψ_sm.of_le (WithTop.coe_le_coe.mpr le_top)
    have hgi_int : Integrable (fun y ↦ g y i) (torusMeasure d) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).integrable_comp hg.integrable_grad
    have h_lhs : ∫ x in unitCube d, ψ x * (∇ (periodicMollify δ hδ u) x i) =
        - ∫ x in unitCube d, periodicMollify δ hδ u x * partialDeriv i ψ x := by
      simp_rw [gradient_apply_eq_partialDeriv]
      rw [integral_mul_partialDeriv_eq_neg hψ1 hu_sm1 i]
      congr 1
      exact setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ mul_comm _ _
    have h_mid : - ∫ x in unitCube d, periodicMollify δ hδ u x * partialDeriv i ψ x =
        ∫ x in unitCube d, periodicMollify δ hδ ψ x * g x i := by
      rw [← integral_mul_periodicMollify_eq hδ
        ((hψ1.partialDeriv_of_one i).of_le bot_le).integrable hg.integrable,
        ← partialDeriv_periodicMollify_of_contDiff hδ hψ1 i,
        hg.integral_mul_partialDeriv hpψ1 i, neg_neg]
    have h_rhs : ∫ x in unitCube d, periodicMollify δ hδ ψ x * g x i =
        ∫ x in unitCube d, ψ x * (periodicMollify δ hδ g x i) := by
      rw [← integral_mul_periodicMollify_eq hδ hgi_int hψ0.integrable]
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
      have hcl := continuousLinearMap_comp_periodicMollify
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i) hδ hg.integrable_grad x
      exact congrArg (ψ x * ·) hcl.symm
    have hint1 : Integrable (fun x ↦ ψ x * (∇ (periodicMollify δ hδ u) x i))
        (torusMeasure d) :=
      (hψ0.mul ((hu_sm1.gradient_of_one.proj i).of_le bot_le)).integrable
    have hint2 : Integrable (fun x ↦ ψ x * (periodicMollify δ hδ g x i)) (torusMeasure d) :=
      (hψ0.mul ((hg_sm.proj i).of_le bot_le)).integrable
    have hsplit : (fun x ↦ ψ x *
          (∇ (periodicMollify δ hδ u) x i - periodicMollify δ hδ g x i)) =
        fun x ↦ ψ x * (∇ (periodicMollify δ hδ u) x i) -
          ψ x * (periodicMollify δ hδ g x i) := by
      funext x; ring
    rw [← torusMeasure_eq, hsplit, integral_sub hint1 hint2, torusMeasure_eq,
      h_lhs.trans (h_mid.trans h_rhs), sub_self]
  exact (ae_all_iff.mpr hcoord).mono fun x hx ↦ PiLp.ext fun i ↦ hx i

/-- Weak Laplacian commutation: if `∫_Q u Δφ = ∫_Q f φ` for all `C^∞_per φ`, then
`Δ (periodicMollify δ u) = periodicMollify δ f`. -/
theorem laplacian_periodicMollify_eq {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {u f : Euc d → ℝ}
    (hu : Integrable u (torusMeasure d)) (hf : Integrable f (torusMeasure d))
    (hweak : ∀ φ : Euc d → ℝ, IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      ∫ x in unitCube d, u x * Δ φ x = ∫ x in unitCube d, f x * φ x) :
    Δ (periodicMollify δ hδ u) = periodicMollify δ hδ f := by
  have hu_sm := isPeriodicContDiff_periodicMollify hδ hu
  have hu2 : IsPeriodicContDiff 2 (periodicMollify δ hδ u) :=
    hu_sm.of_le (WithTop.coe_le_coe.mpr le_top)
  have hf_sm := isPeriodicContDiff_periodicMollify hδ hf
  refine eq_of_isUnitPeriodic_of_continuous_of_ae_eq
    hu2.laplacian_of_two.1.continuous hf_sm.1.continuous
    hu2.laplacian_of_two.2 hf_sm.2 ?_
  have hint_diff : Integrable (fun x ↦ Δ (periodicMollify δ hδ u) x - periodicMollify δ hδ f x)
      (torusMeasure d) :=
    hu2.laplacian_of_two.integrable.sub (hf_sm.of_le bot_le).integrable
  have hae := ae_eq_zero_of_integral_periodic_contDiff_mul_eq_zero hint_diff fun ψ hψ ↦ ?_
  · filter_upwards [hae] with x hx; exact sub_eq_zero.mp hx
  have hψ0 : IsPeriodicContDiff 0 ψ := hψ.of_le bot_le
  have hψ2 : IsPeriodicContDiff 2 ψ := hψ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hpψ_sm := isPeriodicContDiff_periodicMollify hδ hψ0.integrable
  have h1 : ∫ x in unitCube d, ψ x * Δ (periodicMollify δ hδ u) x =
      ∫ x in unitCube d, periodicMollify δ hδ u x * Δ ψ x := by
    rw [integral_mul_laplacian_comm hψ2 hu2]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ mul_comm _ _
  have h2 : ∫ x in unitCube d, periodicMollify δ hδ u x * Δ ψ x =
      ∫ x in unitCube d, periodicMollify δ hδ ψ x * f x := by
    rw [← integral_mul_periodicMollify_eq hδ hψ2.laplacian_of_two.integrable hu,
      ← laplacian_periodicMollify_of_contDiff hδ hψ2, hweak _ hpψ_sm]
    exact setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ mul_comm _ _
  have h3 : ∫ x in unitCube d, periodicMollify δ hδ ψ x * f x =
      ∫ x in unitCube d, ψ x * periodicMollify δ hδ f x :=
    (integral_mul_periodicMollify_eq hδ hf hψ0.integrable).symm
  have hint1 : Integrable (fun x ↦ ψ x * Δ (periodicMollify δ hδ u) x) (torusMeasure d) :=
    (hψ0.mul hu2.laplacian_of_two).integrable
  have hint2 : Integrable (fun x ↦ ψ x * periodicMollify δ hδ f x) (torusMeasure d) :=
    (hψ0.mul (hf_sm.of_le bot_le)).integrable
  have hsplit : (fun x ↦ ψ x * (Δ (periodicMollify δ hδ u) x - periodicMollify δ hδ f x)) =
      fun x ↦ ψ x * Δ (periodicMollify δ hδ u) x - ψ x * periodicMollify δ hδ f x := by
    funext x; ring
  rw [← torusMeasure_eq, hsplit, integral_sub hint1 hint2, torusMeasure_eq,
    h1.trans (h2.trans h3), sub_self]

/-- Shared uniform mollification limit helper for scalar test identities against `C^1_per`
functions given verification against `C^∞_per`. -/
private lemma integral_mul_partialDeriv_eq_neg_of_infty {d : ℕ} {u₀ g₀ : Euc d → ℝ}
    (hu₀ : Integrable u₀ (torusMeasure d)) (hg₀ : Integrable g₀ (torusMeasure d))
    {φ : Euc d → ℝ} (hφ : IsPeriodicContDiff 1 φ) (j : Fin d)
    (hL : ∀ δ : ℝ, ∀ hδ : 0 < δ,
      ∫ x in unitCube d, u₀ x * partialDeriv j (periodicMollify δ hδ φ) x =
        - ∫ x in unitCube d, periodicMollify δ hδ φ x * g₀ x) :
    ∫ x in unitCube d, u₀ x * partialDeriv j φ x = - ∫ x in unitCube d, φ x * g₀ x := by
  have hdiff_L : ∀ ε > 0, ‖(∫ x in unitCube d, u₀ x * partialDeriv j φ x) -
      (- ∫ x in unitCube d, φ x * g₀ x)‖ ≤ ε := by
    intro ε hε
    let Iu : ℝ := ∫ x in unitCube d, ‖u₀ x‖
    let Ig : ℝ := ∫ x in unitCube d, ‖g₀ x‖
    let C₀ : ℝ := max (Iu + Ig) 1
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨δ₁, hδ₁, huc1⟩ := tendsto_periodicMollify_uniform
      (hφ.of_le bot_le).1.continuous (hφ.of_le bot_le).2 (ε / (2 * C₀)) (by positivity)
    obtain ⟨δ₂, hδ₂, huc2⟩ := tendsto_periodicMollify_uniform
      (hφ.partialDeriv_of_one j).1.continuous (hφ.partialDeriv_of_one j).2
      (ε / (2 * C₀)) (by positivity)
    let δ := min (δ₁ / 2) (δ₂ / 2)
    have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₂)
    have h1 := huc1 δ hδ (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁))
    have h2 := huc2 δ hδ (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂))
    have hpi_per := (hφ.partialDeriv_of_one j).of_le bot_le
    have hsm_p := isPeriodicContDiff_periodicMollify hδ (hφ.of_le bot_le).integrable
    have hlhs_d : ‖(∫ x in unitCube d, u₀ x * partialDeriv j φ x) -
        (∫ x in unitCube d, u₀ x * partialDeriv j (periodicMollify δ hδ φ) x)‖ ≤
        Iu * (ε / (2 * C₀)) := by
      have hi1 : Integrable (fun x ↦ u₀ x * partialDeriv j φ x) (torusMeasure d) :=
        integrable_smul_periodicContDiff hu₀ hpi_per
      have hi2 : Integrable (fun x ↦ u₀ x * partialDeriv j (periodicMollify δ hδ φ) x)
          (torusMeasure d) :=
        integrable_smul_periodicContDiff hu₀
          ((hsm_p.of_le (WithTop.coe_le_coe.mpr le_top)).partialDeriv_of_one j)
      simp_rw [← torusMeasure_eq]
      rw [← integral_sub hi1 hi2]
      calc ‖∫ x, u₀ x * partialDeriv j φ x -
            u₀ x * partialDeriv j (periodicMollify δ hδ φ) x ∂torusMeasure d‖
          ≤ ∫ x, ‖u₀ x‖ * (ε / (2 * C₀)) ∂torusMeasure d := by
            refine norm_integral_le_of_norm_le (hu₀.norm.mul_const _) (ae_of_all _ fun x ↦ ?_)
            rw [← mul_sub, norm_mul, partialDeriv_periodicMollify_of_contDiff hδ hφ j, norm_sub_rev]
            exact mul_le_mul_of_nonneg_left (h2 x) (norm_nonneg _)
        _ = Iu * (ε / (2 * C₀)) := by rw [integral_mul_const, torusMeasure_eq]
    have hrhs_d : ‖(- ∫ x in unitCube d, periodicMollify δ hδ φ x * g₀ x) -
        (- ∫ x in unitCube d, φ x * g₀ x)‖ ≤ Ig * (ε / (2 * C₀)) := by
      have hi1 : Integrable (fun x ↦ periodicMollify δ hδ φ x * g₀ x) (torusMeasure d) :=
        integrable_periodicContDiff_smul (hsm_p.of_le bot_le) hg₀
      have hi2 : Integrable (fun x ↦ φ x * g₀ x) (torusMeasure d) :=
        integrable_periodicContDiff_smul (hφ.of_le bot_le) hg₀
      rw [sub_neg_eq_add, neg_add_eq_sub]
      simp_rw [← torusMeasure_eq]
      rw [← integral_sub hi2 hi1]
      calc ‖∫ x, φ x * g₀ x - periodicMollify δ hδ φ x * g₀ x ∂torusMeasure d‖
          ≤ ∫ x, ‖g₀ x‖ * (ε / (2 * C₀)) ∂torusMeasure d := by
            refine norm_integral_le_of_norm_le (hg₀.norm.mul_const _) (ae_of_all _ fun x ↦ ?_)
            rw [← sub_mul, norm_mul, mul_comm ‖φ x - periodicMollify δ hδ φ x‖,
              norm_sub_rev (φ x)]
            exact mul_le_mul_of_nonneg_left (h1 x) (norm_nonneg _)
        _ = Ig * (ε / (2 * C₀)) := by rw [integral_mul_const, torusMeasure_eq]
    calc ‖(∫ x in unitCube d, u₀ x * partialDeriv j φ x) -
          (- ∫ x in unitCube d, φ x * g₀ x)‖
        = ‖((∫ x in unitCube d, u₀ x * partialDeriv j φ x) -
            (∫ x in unitCube d, u₀ x * partialDeriv j (periodicMollify δ hδ φ) x)) +
          ((- ∫ x in unitCube d, periodicMollify δ hδ φ x * g₀ x) -
            (- ∫ x in unitCube d, φ x * g₀ x))‖ := by
            rw [hL δ hδ]; congr 1; ring
      _ ≤ (Iu + Ig) * (ε / (2 * C₀)) := (norm_add_le _ _).trans (by linarith [hlhs_d, hrhs_d])
      _ ≤ C₀ * (ε / (2 * C₀)) := by gcongr; exact le_max_left _ _
      _ = ε / 2 := by field_simp
      _ ≤ ε := half_le_self hε.le
  have h0 : (∫ x in unitCube d, u₀ x * partialDeriv j φ x) -
      (- ∫ x in unitCube d, φ x * g₀ x) = 0 := by
    refine norm_eq_zero.mp (le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
    simpa [zero_add] using hdiff_L ε hε
  linarith [h0]

/-- `C^∞_per` test functions suffice to establish `HasPeriodicWeakGrad`. -/
theorem hasPeriodicWeakGrad_of_contDiff_infty {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    (hu : Integrable u (torusMeasure d)) (hg : Integrable g (torusMeasure d))
    (h : ∀ φ : Euc d → ℝ, IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      ∫ x in unitCube d, u x • ∇ φ x = - ∫ x in unitCube d, φ x • g x) :
    HasPeriodicWeakGrad u g := by
  refine hasPeriodicWeakGrad_of_forall_partialDeriv hu hg fun φ hφ i ↦ ?_
  have hgi : Integrable (fun x ↦ g x i) (torusMeasure d) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).integrable_comp hg
  refine integral_mul_partialDeriv_eq_neg_of_infty hu hgi hφ i fun δ hδ ↦ ?_
  have hsm := isPeriodicContDiff_periodicMollify hδ (hφ.of_le bot_le).integrable
  let L : Euc d →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hc1 := L.integral_comp_comm
    (integrable_smul_periodicContDiff hu
      (hsm.of_le (WithTop.coe_le_coe.mpr le_top)).gradient_of_one)
  have hc2 := L.integral_comp_comm (integrable_periodicContDiff_smul (hsm.of_le bot_le) hg)
  have heq := congrArg L (h (periodicMollify δ hδ φ) hsm)
  rw [← torusMeasure_eq] at heq
  rw [map_neg, ← hc1, ← hc2] at heq
  have hL_apply : ∀ v : Euc d, L v = v i := fun v ↦ by
    simp [L, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hf1 : (fun x ↦ L (u x • ∇ (periodicMollify δ hδ φ) x)) =
      fun x ↦ u x * partialDeriv i (periodicMollify δ hδ φ) x := by
    funext x
    rw [map_smul, hL_apply, smul_eq_mul, gradient_apply_eq_partialDeriv]
  have hf2 : (fun x ↦ L (periodicMollify δ hδ φ x • g x)) =
      fun x ↦ periodicMollify δ hδ φ x * g x i := by
    funext x
    rw [map_smul, hL_apply, smul_eq_mul]
  simp_rw [hf1, hf2, torusMeasure_eq] at heq
  exact heq

/-- `C^∞_per` test functions suffice to establish `HasPeriodicWeakHessian`. -/
theorem hasPeriodicWeakHessian_of_contDiff_infty {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    {H : Euc d → Fin d → Fin d → ℝ} (hg : HasPeriodicWeakGrad u g)
    (hH_int : Integrable H (torusMeasure d))
    (hH : ∀ φ : Euc d → ℝ, IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) φ → ∀ i j : Fin d,
      ∫ x in unitCube d, g x i * partialDeriv j φ x = - ∫ x in unitCube d, φ x * H x i j) :
    HasPeriodicWeakHessian u g H := by
  refine hasPeriodicWeakHessian_mk hg hH_int fun φ hφ i j ↦ ?_
  have hgi : Integrable (fun x ↦ g x i) (torusMeasure d) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).integrable_comp hg.integrable_grad
  have hHij : Integrable (fun x ↦ H x i j) (torusMeasure d) := by
    have hnorm : ∀ x, ‖H x i j‖ ≤ ‖H x‖ := fun x ↦
      (norm_le_pi_norm (H x i) j).trans (norm_le_pi_norm (H x) i)
    have hp1 : Continuous (fun f : Fin d → (Fin d → ℝ) ↦ f i) := continuous_apply i
    have hp2 : Continuous (fun v : Fin d → ℝ ↦ v j) := continuous_apply j
    have hmeas : AEStronglyMeasurable (fun x ↦ H x i j) (torusMeasure d) :=
      (hp2.comp hp1).comp_aestronglyMeasurable hH_int.aestronglyMeasurable
    exact hH_int.norm.mono hmeas (ae_of_all _ fun x ↦ by simpa using hnorm x)
  refine integral_mul_partialDeriv_eq_neg_of_infty hgi hHij hφ j fun δ hδ ↦
    hH _ (isPeriodicContDiff_periodicMollify hδ (hφ.of_le bot_le).integrable) i j

end WeakDerivativeCommutation

/-! ### 2. Coefficient-Adapted Double Mollification (Lemma 2.6) -/

section AdaptedMollification

/-- Double periodic radial mollification `K_δ f = θ_δ * (θ_δ * f)`. -/
def doublePeriodicMollify {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (δ : ℝ) (hδ : 0 < δ) (f : Euc d → F) : Euc d → F :=
  periodicMollify δ hδ (periodicMollify δ hδ f)

/-- Adapted density perturbation `η_δ = a⁻¹ K_δ (a z)` from Lemma 2.6
(`\label{lem:adapted-mollification}`). -/
def adaptedEta {d : ℕ} (a : Euc d → ℝ) (δ : ℝ) (hδ : 0 < δ) (z : Euc d → ℝ) : Euc d → ℝ :=
  fun x ↦ (a x)⁻¹ * doublePeriodicMollify δ hδ (fun y ↦ a y * z y) x

/-- Double-mollified value perturbation `v_δ = K_δ w` from Lemma 2.6. -/
def adaptedV {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (w : Euc d → ℝ) : Euc d → ℝ :=
  doublePeriodicMollify δ hδ w

theorem doublePeriodicMollify_eq {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (δ : ℝ) (hδ : 0 < δ) (f : Euc d → F) :
    doublePeriodicMollify δ hδ f = periodicMollify δ hδ (periodicMollify δ hδ f) := by
  rfl

theorem adaptedEta_eq {d : ℕ} (a : Euc d → ℝ) (δ : ℝ) (hδ : 0 < δ) (z : Euc d → ℝ) :
    adaptedEta a δ hδ z =
      fun x ↦ (a x)⁻¹ * doublePeriodicMollify δ hδ (fun y ↦ a y * z y) x := by
  rfl

theorem adaptedV_eq {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (w : Euc d → ℝ) :
    adaptedV δ hδ w = doublePeriodicMollify δ hδ w := by
  rfl

theorem isPeriodicContDiff_doublePeriodicMollify {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {δ : ℝ} (hδ : 0 < δ) {f : Euc d → F}
    (hf : Integrable f (torusMeasure d)) :
    IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) (doublePeriodicMollify δ hδ f) :=
  isPeriodicContDiff_periodicMollify hδ
    ((isPeriodicContDiff_periodicMollify hδ hf).of_le bot_le).integrable

theorem isPeriodicContDiff_adaptedEta {d : ℕ} {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 2 a) (ha_pos : ∀ x, 0 < a x) {δ : ℝ} (hδ : 0 < δ) {z : Euc d → ℝ}
    (hz : Integrable z (torusMeasure d)) :
    IsPeriodicContDiff 2 (adaptedEta a δ hδ z) := by
  have ha_inv : IsPeriodicContDiff 2 (fun x ↦ (a x)⁻¹) :=
    ⟨ha.1.inv fun x ↦ (ha_pos x).ne', fun x k ↦ by dsimp only; rw [ha.2 x k]⟩
  have haz : Integrable (fun y ↦ a y * z y) (torusMeasure d) :=
    integrable_periodicContDiff_smul (ha.of_le bot_le) hz
  have hk_sm : IsPeriodicContDiff 2
      (doublePeriodicMollify δ hδ (fun y ↦ a y * z y)) :=
    (isPeriodicContDiff_doublePeriodicMollify hδ haz).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  exact ha_inv.mul hk_sm

theorem isPeriodicContDiff_adaptedV {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {w : Euc d → ℝ}
    (hw : Integrable w (torusMeasure d)) :
    IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) (adaptedV δ hδ w) :=
  isPeriodicContDiff_doublePeriodicMollify hδ hw

private lemma exists_pos_lower_bound_of_periodicContDiff {d : ℕ} {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 0 a) (ha_pos : ∀ x, 0 < a x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Euc d, c ≤ a x := by
  have hne : (closure (unitCube d)).Nonempty :=
    ⟨0, subset_closure fun i ↦ by norm_num⟩
  obtain ⟨x₀, _, hx₀⟩ :=
    (isCompact_closure_unitCube d).exists_isMinOn hne ha.1.continuous.continuousOn
  refine ⟨a x₀, ha_pos x₀, fun x ↦ ?_⟩
  have hwx : wrapUnit x ∈ closure (unitCube d) := by
    rw [closure_unitCube d]; intro i
    have hfl : (⌊x i + 1 / 2⌋ : ℝ) ≤ x i + 1 / 2 := Int.floor_le _
    have hlt : x i + 1 / 2 < (⌊x i + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [wrapUnit_apply, wrapCoord, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  have hmin : a x₀ ≤ a (wrapUnit x) := hx₀ hwx
  have haw : a (wrapUnit x) = a x := congrFun ha.2.comp_wrapUnit x
  rwa [haw] at hmin

/-- Sharp `L^r(𝕋^d)` bound of Lemma 2.6:
`‖η_δ‖_{L^r} ≤ ‖a⁻¹‖_{L^∞} ‖a‖_{L^∞} ‖z‖_{L^r}`. -/
theorem eLpNorm_adaptedEta_le {d : ℕ} {a : Euc d → ℝ} (ha : IsPeriodicContDiff 2 a)
    (ha_pos : ∀ x, 0 < a x) {r : ℝ≥0∞} (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) {z : Euc d → ℝ}
    (hz : MemLp z r (torusMeasure d)) :
    eLpNorm (adaptedEta a δ hδ z) r (torusMeasure d) ≤
      eLpNorm (fun x ↦ (a x)⁻¹) ∞ (torusMeasure d) *
        eLpNorm a ∞ (torusMeasure d) * eLpNorm z r (torusMeasure d) := by
  have ha0 := ha.of_le bot_le
  have ha_inv : IsPeriodicContDiff 0 (fun x ↦ (a x)⁻¹) :=
    ⟨ha0.1.inv fun x ↦ (ha_pos x).ne', fun x k ↦ by dsimp only; rw [ha0.2 x k]⟩
  have hmul_mem : ∀ {f g : Euc d → ℝ}, IsPeriodicContDiff 0 f → MemLp g r (torusMeasure d) →
      eLpNorm (fun x ↦ f x * g x) r (torusMeasure d) ≤
        eLpNorm f ∞ (torusMeasure d) * eLpNorm g r (torusMeasure d) := by
    intro f g hf hg
    have htop := hf.memLp ∞
    rw [eLpNorm_exponent_top htop.aestronglyMeasurable]
    have hae : ∀ᵐ x ∂torusMeasure d, ‖f x * g x‖ₑ ≤
        eLpNormEssSup f (torusMeasure d) * ‖g x‖ₑ :=
      ae_le_eLpNormEssSup.mono fun x hx ↦ by
        rw [← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
        exact mul_le_mul_of_nonneg_right hx bot_le
    by_cases he : eLpNormEssSup f (torusMeasure d) = ⊤
    · have h0 : eLpNorm g r (torusMeasure d) = 0 ∨ eLpNorm g r (torusMeasure d) ≠ 0 := eq_or_ne _ 0
      rcases h0 with hg0 | hgnz
      · have hg_ae0 : g =ᵐ[torusMeasure d] 0 := by
          by_cases hr0 : r = 0
          · rw [hr0] at hr; norm_num at hr
          · exact (eLpNorm_eq_zero_iff hr0).mp hg0
        have hfg0 : (fun x ↦ f x * g x) =ᵐ[torusMeasure d] 0 :=
          hg_ae0.mono fun x hx ↦ by simp [hx]
        rw [eLpNorm_congr_ae hfg0, eLpNorm_zero]; positivity
      · rw [he, ENNReal.top_mul hgnz]; exact le_top
    · rw [← ENNReal.ofReal_toReal he]
      have hae2 : ∀ᵐ x ∂torusMeasure d,
          ‖f x * g x‖ₑ ≤ ‖(eLpNormEssSup f (torusMeasure d)).toReal • g x‖ₑ :=
        hae.mono fun x hx ↦ by
          rw [← ofReal_norm ((eLpNormEssSup f (torusMeasure d)).toReal • g x), norm_smul,
            ENNReal.ofReal_mul (norm_nonneg _), Real.norm_of_nonneg ENNReal.toReal_nonneg,
            ofReal_norm, ENNReal.ofReal_toReal he]
          exact hx
      have hfg_m : AEStronglyMeasurable (fun x ↦ f x * g x) (torusMeasure d) :=
        hf.1.continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable
      exact (eLpNorm_mono_eNorm_ae hfg_m hae2).trans_eq (by
        change eLpNorm ((eLpNormEssSup f (torusMeasure d)).toReal • g) r (torusMeasure d) = _
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal he])
  have haz : MemLp (fun y ↦ a y * z y) r (torusMeasure d) :=
    memLp_iff.mpr ((hmul_mem ha0 hz).trans_lt
      (ENNReal.mul_lt_top (ha0.memLp ∞).eLpNorm_lt_top hz.eLpNorm_lt_top))
  have hk1 : MemLp (periodicMollify δ hδ (fun y ↦ a y * z y)) r (torusMeasure d) :=
    memLp_periodicMollify hr hδ haz
  have hk2 : MemLp (doublePeriodicMollify δ hδ (fun y ↦ a y * z y)) r (torusMeasure d) :=
    memLp_periodicMollify hr hδ hk1
  calc eLpNorm (adaptedEta a δ hδ z) r (torusMeasure d)
      ≤ eLpNorm (fun x ↦ (a x)⁻¹) ∞ (torusMeasure d) *
          eLpNorm (doublePeriodicMollify δ hδ (fun y ↦ a y * z y)) r (torusMeasure d) :=
        hmul_mem ha_inv hk2
    _ ≤ eLpNorm (fun x ↦ (a x)⁻¹) ∞ (torusMeasure d) *
          eLpNorm (periodicMollify δ hδ (fun y ↦ a y * z y)) r (torusMeasure d) := by
        gcongr; exact eLpNorm_periodicMollify_le hr hδ hk1
    _ ≤ eLpNorm (fun x ↦ (a x)⁻¹) ∞ (torusMeasure d) *
          eLpNorm (fun y ↦ a y * z y) r (torusMeasure d) := by
        gcongr; exact eLpNorm_periodicMollify_le hr hδ haz
    _ ≤ eLpNorm (fun x ↦ (a x)⁻¹) ∞ (torusMeasure d) *
          (eLpNorm a ∞ (torusMeasure d) * eLpNorm z r (torusMeasure d)) := by
        gcongr; exact hmul_mem ha0 hz
    _ = eLpNorm (fun x ↦ (a x)⁻¹) ∞ (torusMeasure d) *
          eLpNorm a ∞ (torusMeasure d) * eLpNorm z r (torusMeasure d) := by ring

private lemma periodicWeakGrad_adaptedV_ae_eq {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {w : Euc d → ℝ}
    (hw : HasPeriodicWeakGrad w (periodicWeakGrad w)) :
    periodicWeakGrad (adaptedV δ hδ w) =ᵐ[torusMeasure d]
      doublePeriodicMollify δ hδ (periodicWeakGrad w) := by
  have hsm1 := isPeriodicContDiff_periodicMollify hδ hw.integrable
  have hsm2 : IsPeriodicContDiff 1 (adaptedV δ hδ w) :=
    (isPeriodicContDiff_adaptedV hδ hw.integrable).of_le
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have hgrad1 := gradient_periodicMollify_eq hδ hw
  have hgrad2 := gradient_periodicMollify_eq hδ
    (hsm1.of_le (WithTop.coe_le_coe.mpr le_top)).hasPeriodicWeakGrad
  filter_upwards [hsm2.periodicWeakGrad_ae_eq] with x hx
  have heq : ∇ (adaptedV δ hδ w) x = doublePeriodicMollify δ hδ (periodicWeakGrad w) x := by
    dsimp only [adaptedV, doublePeriodicMollify]
    rw [congrFun hgrad2 x, hgrad1]
  exact hx.trans heq

/-- Sharp `W^{1,γ}(𝕋^d)` bound of Lemma 2.6: `‖v_δ‖_{W^{1,γ}} ≤ ‖w‖_{W^{1,γ}}`. -/
theorem periodicW1pNorm_adaptedV_le {d : ℕ} {γ : ℝ≥0∞} (hγ : 1 ≤ γ) (_hγ_top : γ ≠ ∞)
    {δ : ℝ} (hδ : 0 < δ) {w : Euc d → ℝ} (hw : MemPeriodicW1p γ w) :
    periodicW1pNorm d γ (adaptedV δ hδ w) ≤ periodicW1pNorm d γ w := by
  have hval : (eLpNorm (adaptedV δ hδ w) γ (torusMeasure d)).toReal ≤
      (eLpNorm w γ (torusMeasure d)).toReal := by
    refine ENNReal.toReal_mono hw.memLp.eLpNorm_ne_top ?_
    calc eLpNorm (doublePeriodicMollify δ hδ w) γ (torusMeasure d)
        ≤ eLpNorm (periodicMollify δ hδ w) γ (torusMeasure d) :=
          eLpNorm_periodicMollify_le hγ hδ (memLp_periodicMollify hγ hδ hw.memLp)
      _ ≤ eLpNorm w γ (torusMeasure d) := eLpNorm_periodicMollify_le hγ hδ hw.memLp
  have hgrad_ae := periodicWeakGrad_adaptedV_ae_eq hδ hw.hasPeriodicWeakGrad
  have hgrad : (eLpNorm (periodicWeakGrad (adaptedV δ hδ w)) γ (torusMeasure d)).toReal ≤
      (eLpNorm (periodicWeakGrad w) γ (torusMeasure d)).toReal := by
    refine ENNReal.toReal_mono hw.memLp_grad.eLpNorm_ne_top ?_
    rw [eLpNorm_congr_ae hgrad_ae]
    calc eLpNorm (doublePeriodicMollify δ hδ (periodicWeakGrad w)) γ (torusMeasure d)
        ≤ eLpNorm (periodicMollify δ hδ (periodicWeakGrad w)) γ (torusMeasure d) :=
          eLpNorm_periodicMollify_le hγ hδ (memLp_periodicMollify hγ hδ hw.memLp_grad)
      _ ≤ eLpNorm (periodicWeakGrad w) γ (torusMeasure d) :=
          eLpNorm_periodicMollify_le hγ hδ hw.memLp_grad
  rw [periodicW1pNorm_def, periodicW1pNorm_def]
  exact add_le_add hval hgrad

/-- Strong `L^p(𝕋^d)` convergence of double periodic mollification (`1 ≤ p < ∞`). -/
theorem tendsto_doublePeriodicMollify_eLpNorm {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : Euc d → F}
    (hf : MemLp f p (torusMeasure d)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ₀ > 0, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < δ₀ →
      eLpNorm (doublePeriodicMollify δ hδ f - f) p (torusMeasure d) ≤ ε := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hconv⟩ := tendsto_periodicMollify_eLpNorm hp hp_top hf (ε / 2)
    (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top)
  refine ⟨δ₀, hδ₀, fun δ hδ hδ_lt ↦ ?_⟩
  have hf_int : Integrable f (torusMeasure d) := memLp_one_iff_integrable.mp (hf.mono_exponent hp)
  have hsm1 := (isPeriodicContDiff_periodicMollify hδ hf_int).of_le bot_le
  have hsplit : doublePeriodicMollify δ hδ f - f =
      periodicMollify δ hδ (periodicMollify δ hδ f - f) + (periodicMollify δ hδ f - f) := by
    rw [doublePeriodicMollify, periodicMollify_sub hδ hsm1.integrable hf_int]
    funext x; simp [Pi.add_apply, Pi.sub_apply]
  have h1 := hconv δ hδ hδ_lt
  have h2 := eLpNorm_periodicMollify_le hp hδ ((memLp_periodicMollify hp hδ hf).sub hf)
  calc eLpNorm (doublePeriodicMollify δ hδ f - f) p (torusMeasure d)
      = eLpNorm (periodicMollify δ hδ (periodicMollify δ hδ f - f) +
          (periodicMollify δ hδ f - f)) p (torusMeasure d) := by rw [hsplit]
    _ ≤ eLpNorm (periodicMollify δ hδ (periodicMollify δ hδ f - f)) p (torusMeasure d) +
          eLpNorm (periodicMollify δ hδ f - f) p (torusMeasure d) := eLpNorm_add_le hp
    _ ≤ eLpNorm (periodicMollify δ hδ f - f) p (torusMeasure d) +
          eLpNorm (periodicMollify δ hδ f - f) p (torusMeasure d) := add_le_add h2 le_rfl
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h1
    _ = ε := ENNReal.add_halves ε

/-- Strong `L^r(𝕋^d)` convergence `adaptedEta a δ z → z` as `δ → 0+` (`1 ≤ r < ∞`). -/
theorem tendsto_adaptedEta_eLpNorm {d : ℕ} {a : Euc d → ℝ} (ha : IsPeriodicContDiff 2 a)
    (ha_pos : ∀ x, 0 < a x) {r : ℝ≥0∞} (hr : 1 ≤ r) (hr_top : r ≠ ∞) {z : Euc d → ℝ}
    (hz : MemLp z r (torusMeasure d)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ₀ > 0, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < δ₀ →
      eLpNorm (adaptedEta a δ hδ z - z) r (torusMeasure d) ≤ ε := by
  intro ε hε
  obtain ⟨c_a, hca_pos, hca⟩ := exists_pos_lower_bound_of_periodicContDiff (ha.of_le bot_le) ha_pos
  obtain ⟨M_a, hMa0, hMa⟩ := (ha.of_le bot_le).bounded
  have ha_inv_bnd : ∀ x : Euc d, ‖(a x)⁻¹‖ ≤ c_a⁻¹ := fun x ↦ by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (ha_pos x).le)]
    exact inv_anti₀ hca_pos (hca x)
  have haz : MemLp (fun y ↦ a y * z y) r (torusMeasure d) := by
    rw [memLp_iff]
    have hm_az : AEStronglyMeasurable (fun y ↦ a y * z y) (torusMeasure d) :=
      (ha.of_le bot_le).1.continuous.aestronglyMeasurable.mul hz.aestronglyMeasurable
    have hle : eLpNorm (fun y ↦ a y * z y) r (torusMeasure d) ≤
        eLpNorm (fun y ↦ M_a • z y) r (torusMeasure d) :=
      eLpNorm_mono_eNorm_ae hm_az (ae_of_all _ fun y ↦ by
        rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_smul, Real.norm_of_nonneg hMa0]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hMa y) (norm_nonneg _)))
    change eLpNorm (fun y ↦ a y * z y) r (torusMeasure d) ≤
      eLpNorm (M_a • z) r (torusMeasure d) at hle
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hMa0] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz.eLpNorm_lt_top)
  let Cin : ℝ≥0∞ := ENNReal.ofReal (c_a⁻¹)
  let δt : ℝ≥0∞ := if ε = ∞ then 1 else ε / max Cin 1
  have hδt_pos : 0 < δt := by
    by_cases htop : ε = ∞
    · simp [δt, htop]
    · simp only [δt, htop, ↓reduceIte]
      exact ENNReal.div_pos hε.ne' (max_lt ENNReal.ofReal_lt_top ENNReal.one_lt_top).ne
  obtain ⟨δ₀, hδ₀, hconv⟩ := tendsto_doublePeriodicMollify_eLpNorm hr hr_top haz δt hδt_pos
  refine ⟨δ₀, hδ₀, fun δ hδ hδ_lt ↦ ?_⟩
  have hae : ∀ x : Euc d, ‖(adaptedEta a δ hδ z - z) x‖ₑ ≤
      Cin * ‖(doublePeriodicMollify δ hδ (fun y ↦ a y * z y) - fun y ↦ a y * z y) x‖ₑ := fun x ↦ by
    have hpt : (adaptedEta a δ hδ z - z) x =
        (a x)⁻¹ * (doublePeriodicMollify δ hδ (fun y ↦ a y * z y) x - a x * z x) := by
      simp only [Pi.sub_apply, adaptedEta]
      field_simp [(ha_pos x).ne']
    rw [hpt, ← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
    refine mul_le_mul (ENNReal.ofReal_le_ofReal (ha_inv_bnd x)) ?_ bot_le bot_le
    rw [ofReal_norm]
    dsimp only [Pi.sub_apply]
    exact le_rfl
  have hle : eLpNorm (adaptedEta a δ hδ z - z) r (torusMeasure d) ≤
      Cin * eLpNorm (doublePeriodicMollify δ hδ (fun y ↦ a y * z y) - fun y ↦ a y * z y) r
        (torusMeasure d) := by
    have hz_int : Integrable z (torusMeasure d) := memLp_one_iff_integrable.mp (hz.mono_exponent hr)
    have hdiff_m : AEStronglyMeasurable (adaptedEta a δ hδ z - z) (torusMeasure d) :=
      ((isPeriodicContDiff_adaptedEta ha ha_pos hδ hz_int).of_le
        bot_le).1.continuous.aestronglyMeasurable.sub hz.aestronglyMeasurable
    have hae2 : ∀ᵐ x ∂torusMeasure d, ‖(adaptedEta a δ hδ z - z) x‖ₑ ≤
        ‖c_a⁻¹ • (doublePeriodicMollify δ hδ (fun y ↦ a y * z y) - fun y ↦ a y * z y) x‖ₑ :=
      ae_of_all _ fun x ↦ by
        refine (hae x).trans ?_
        rw [← ofReal_norm (c_a⁻¹ • _), norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hca_pos.le),
          ENNReal.ofReal_mul (inv_nonneg.mpr hca_pos.le), ofReal_norm]
    have hmn : eLpNorm (adaptedEta a δ hδ z - z) r (torusMeasure d) ≤
        eLpNorm (c_a⁻¹ • (doublePeriodicMollify δ hδ (fun y ↦ a y * z y) - fun y ↦ a y * z y)) r
          (torusMeasure d) :=
      eLpNorm_mono_eNorm_ae hdiff_m hae2
    refine hmn.trans_eq ?_
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr hca_pos.le)]
  have hc := hconv δ hδ hδ_lt
  by_cases htop : ε = ∞
  · rw [htop]; exact le_top
  · simp only [δt, htop, ↓reduceIte] at hc
    have hmax_ne : max Cin 1 ≠ ∞ := (max_lt ENNReal.ofReal_lt_top ENNReal.one_lt_top).ne
    calc eLpNorm (adaptedEta a δ hδ z - z) r (torusMeasure d)
        ≤ Cin * eLpNorm (doublePeriodicMollify δ hδ (fun y ↦ a y * z y) - fun y ↦ a y * z y) r
            (torusMeasure d) := hle
      _ ≤ max Cin 1 * (ε / max Cin 1) := mul_le_mul (le_max_left _ _) hc bot_le bot_le
      _ = ε := ENNReal.mul_div_cancel (by positivity) hmax_ne

/-- Strong `W^{1,γ}(𝕋^d)` convergence `adaptedV δ w → w` as `δ → 0+` (`1 ≤ γ < ∞`). -/
theorem tendsto_adaptedV_W1p {d : ℕ} {γ : ℝ≥0∞} (hγ : 1 ≤ γ) (hγ_top : γ ≠ ∞) {w : Euc d → ℝ}
    (hw : MemPeriodicW1p γ w) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < δ₀ →
      periodicW1pNorm d γ (adaptedV δ hδ w - w) ≤ ε := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hv1⟩ := tendsto_doublePeriodicMollify_eLpNorm hγ hγ_top hw.memLp
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  obtain ⟨δ₂, hδ₂, hv2⟩ := tendsto_doublePeriodicMollify_eLpNorm hγ hγ_top hw.memLp_grad
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ hδ_lt ↦ ?_⟩
  have h1 := hv1 δ hδ (hδ_lt.trans_le (min_le_left _ _))
  have h2 := hv2 δ hδ (hδ_lt.trans_le (min_le_right _ _))
  have hsm : IsPeriodicContDiff 1 (adaptedV δ hδ w) :=
    (isPeriodicContDiff_adaptedV hδ hw.hasPeriodicWeakGrad.integrable).of_le
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have hwg_sub : HasPeriodicWeakGrad (adaptedV δ hδ w - w)
      (periodicWeakGrad (adaptedV δ hδ w) - periodicWeakGrad w) :=
    (hsm.memPeriodicW1p γ).hasPeriodicWeakGrad.sub hw.hasPeriodicWeakGrad
  have hae_grad : periodicWeakGrad (adaptedV δ hδ w - w) =ᵐ[torusMeasure d]
      doublePeriodicMollify δ hδ (periodicWeakGrad w) - periodicWeakGrad w := by
    have hsub_ae := hwg_sub.periodicWeakGrad_ae_eq
    have had_ae := periodicWeakGrad_adaptedV_ae_eq hδ hw.hasPeriodicWeakGrad
    filter_upwards [hsub_ae, had_ae] with x hx1 hx2
    rw [hx1, Pi.sub_apply, Pi.sub_apply, hx2]
  have hval_r : (eLpNorm (adaptedV δ hδ w - w) γ (torusMeasure d)).toReal ≤ ε / 2 := by
    calc (eLpNorm (adaptedV δ hδ w - w) γ (torusMeasure d)).toReal
        ≤ (ENNReal.ofReal (ε / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      _ = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
  have hgrad_r : (eLpNorm (periodicWeakGrad (adaptedV δ hδ w - w)) γ (torusMeasure d)).toReal ≤
      ε / 2 := by
    rw [eLpNorm_congr_ae hae_grad]
    calc (eLpNorm (doublePeriodicMollify δ hδ (periodicWeakGrad w) - periodicWeakGrad w) γ
            (torusMeasure d)).toReal
        ≤ (ENNReal.ofReal (ε / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
      _ = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
  rw [periodicW1pNorm_def]
  linarith [hval_r, hgrad_r]

/-- **Lemma 2.6 exact variable-diffusion cancellation (`\eqref{eq:int=0}`)**:
`∫_Q (a z Δ v_δ + ⟪Dw, D(a η_δ)⟫) = 0`. -/
theorem lemma_2_6_adapted_mollification_cancel {d : ℕ} {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 2 a) (ha_pos : ∀ x, 0 < a x) {r γ : ℝ≥0∞}
    (hr : 1 ≤ r) (_hr_top : r ≠ ∞) (_hγ : 1 ≤ γ) (_hγ_top : γ ≠ ∞)
    {z w : Euc d → ℝ} (hz : MemLp z r (torusMeasure d)) (hw : MemPeriodicW1p γ w)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ x in unitCube d, (a x * z x * Δ (adaptedV δ hδ w) x +
      ⟪periodicWeakGrad w x, ∇ (fun y ↦ a y * adaptedEta a δ hδ z y) x⟫_ℝ) = 0 := by
  have hz_int : Integrable z (torusMeasure d) := memLp_one_iff_integrable.mp (hz.mono_exponent hr)
  have haz_int : Integrable (fun y ↦ a y * z y) (torusMeasure d) :=
    integrable_periodicContDiff_smul (ha.of_le bot_le) hz_int
  have hw_int : Integrable w (torusMeasure d) := hw.hasPeriodicWeakGrad.integrable
  have hwg_int : Integrable (periodicWeakGrad w) (torusMeasure d) :=
    hw.hasPeriodicWeakGrad.integrable_grad
  have hv1 := isPeriodicContDiff_periodicMollify hδ hw_int
  have haz1 := isPeriodicContDiff_periodicMollify hδ haz_int
  have haeta : (fun y ↦ a y * adaptedEta a δ hδ z y) =
      doublePeriodicMollify δ hδ (fun y ↦ a y * z y) := by
    funext y; simp [adaptedEta, (ha_pos y).ne']
  have hgrad_eta : ∇ (fun y ↦ a y * adaptedEta a δ hδ z y) =
      periodicMollify δ hδ (∇ (periodicMollify δ hδ (fun y ↦ a y * z y))) := by
    rw [haeta]
    exact gradient_periodicMollify_eq hδ
      ((haz1.of_le (WithTop.coe_le_coe.mpr le_top)).hasPeriodicWeakGrad)
  have hgrad_v : ∇ (periodicMollify δ hδ w) = periodicMollify δ hδ (periodicWeakGrad w) :=
    gradient_periodicMollify_eq hδ hw.hasPeriodicWeakGrad
  have hlap_v : Δ (adaptedV δ hδ w) = periodicMollify δ hδ (Δ (periodicMollify δ hδ w)) :=
    laplacian_periodicMollify_of_contDiff hδ (hv1.of_le (WithTop.coe_le_coe.mpr le_top))
  have hI1 : ∫ x in unitCube d, a x * z x * Δ (adaptedV δ hδ w) x =
      - ∫ x in unitCube d, ⟪∇ (periodicMollify δ hδ (fun y ↦ a y * z y)) x,
        ∇ (periodicMollify δ hδ w) x⟫_ℝ := by
    rw [hlap_v, integral_mul_periodicMollify_eq hδ
      (hv1.of_le (WithTop.coe_le_coe.mpr le_top)).laplacian_of_two.integrable haz_int]
    exact integral_mul_laplacian_eq_neg_inner_gradient
      (haz1.of_le (WithTop.coe_le_coe.mpr le_top))
      (hv1.of_le (WithTop.coe_le_coe.mpr le_top))
  have hI2 : ∫ x in unitCube d,
      ⟪periodicWeakGrad w x, ∇ (fun y ↦ a y * adaptedEta a δ hδ z y) x⟫_ℝ =
      ∫ x in unitCube d, ⟪∇ (periodicMollify δ hδ (fun y ↦ a y * z y)) x,
        ∇ (periodicMollify δ hδ w) x⟫_ℝ := by
    rw [hgrad_eta]
    let G := ∇ (periodicMollify δ hδ (fun y ↦ a y * z y))
    have hG_per : IsPeriodicContDiff 0 G :=
      (haz1.of_le (WithTop.coe_le_coe.mpr le_top)).gradient_of_one
    have hSG_per : IsPeriodicContDiff 0 (periodicMollify δ hδ G) :=
      (isPeriodicContDiff_periodicMollify hδ hG_per.integrable).of_le bot_le
    have hsum1 : ∀ x : Euc d, ⟪periodicWeakGrad w x, periodicMollify δ hδ G x⟫_ℝ =
        ∑ i : Fin d, (periodicMollify δ hδ G x i) * (periodicWeakGrad w x i) := fun x ↦ by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [mul_comm]
    have hsum2 : ∀ x : Euc d, ⟪G x, ∇ (periodicMollify δ hδ w) x⟫_ℝ =
        ∑ i : Fin d, (G x i) * (periodicMollify δ hδ (periodicWeakGrad w) x i) := fun x ↦ by
      rw [PiLp.inner_apply, hgrad_v]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [mul_comm]
    have hint1_i : ∀ i : Fin d, Integrable
        (fun x ↦ (periodicMollify δ hδ G x i) * (periodicWeakGrad w x i)) (torusMeasure d) :=
      fun i ↦ integrable_periodicContDiff_smul (hSG_per.proj i)
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).integrable_comp hwg_int)
    have hint2_i : ∀ i : Fin d, Integrable
        (fun x ↦ (G x i) * (periodicMollify δ hδ (periodicWeakGrad w) x i)) (torusMeasure d) :=
      fun i ↦ integrable_periodicContDiff_smul (hG_per.proj i)
        (((isPeriodicContDiff_periodicMollify hδ hwg_int).proj i).of_le bot_le).integrable
    change ∫ x in unitCube d, ⟪periodicWeakGrad w x, periodicMollify δ hδ G x⟫_ℝ =
      ∫ x in unitCube d, ⟪G x, ∇ (periodicMollify δ hδ w) x⟫_ℝ
    simp_rw [hsum1, hsum2]
    rw [← torusMeasure_eq, integral_finsetSum Finset.univ fun i _ ↦ hint1_i i,
      integral_finsetSum Finset.univ fun i _ ↦ hint2_i i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hGi : Integrable (fun x ↦ G x i) (torusMeasure d) := hG_per.proj i |>.integrable
    have hwi : Integrable (fun x ↦ periodicWeakGrad w x i) (torusMeasure d) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).integrable_comp hwg_int
    have hproj1 : ∀ x, periodicMollify δ hδ G x i =
        periodicMollify δ hδ (fun y ↦ G y i) x := fun x ↦
      continuousLinearMap_comp_periodicMollify
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i) hδ hG_per.integrable x
    have hproj2 : ∀ x, periodicMollify δ hδ (periodicWeakGrad w) x i =
        periodicMollify δ hδ (fun y ↦ periodicWeakGrad w y i) x := fun x ↦
      continuousLinearMap_comp_periodicMollify
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i) hδ hwg_int x
    simp_rw [hproj1, hproj2, torusMeasure_eq]
    exact (integral_mul_periodicMollify_eq hδ hwi hGi).symm
  have hint_A : Integrable (fun x ↦ a x * z x * Δ (adaptedV δ hδ w) x) (torusMeasure d) := by
    have h1 := integrable_periodicContDiff_smul (ha.of_le bot_le) hz_int
    have h2 := ((isPeriodicContDiff_adaptedV hδ hw_int).of_le
      (WithTop.coe_le_coe.mpr le_top)).laplacian_of_two
    change Integrable (fun x ↦ (a x * z x) * Δ (adaptedV δ hδ w) x) (torusMeasure d)
    simpa only [smul_eq_mul, mul_comm, mul_assoc] using integrable_periodicContDiff_smul h2 h1
  have hint_B : Integrable
      (fun x ↦ ⟪periodicWeakGrad w x, ∇ (fun y ↦ a y * adaptedEta a δ hδ z y) x⟫_ℝ)
      (torusMeasure d) := by
    have hgrad_sm : IsPeriodicContDiff 0 (∇ (fun y ↦ a y * adaptedEta a δ hδ z y)) := by
      rw [haeta]
      exact ((isPeriodicContDiff_doublePeriodicMollify hδ haz_int).of_le
        (WithTop.coe_le_coe.mpr le_top)).gradient_of_one
    obtain ⟨MG, _, hMG⟩ := hgrad_sm.bounded
    have hm : AEStronglyMeasurable
        (fun x ↦ ⟪periodicWeakGrad w x, ∇ (fun y ↦ a y * adaptedEta a δ hδ z y) x⟫_ℝ)
        (torusMeasure d) :=
      (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
        (hwg_int.aestronglyMeasurable.prodMk hgrad_sm.1.continuous.aestronglyMeasurable)
    refine Integrable.mono' (hwg_int.norm.mul_const MG) hm (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hMG x) (norm_nonneg _))
  rw [← torusMeasure_eq, integral_add hint_A hint_B, torusMeasure_eq, hI1, hI2, neg_add_cancel]

end AdaptedMollification

end Papers.arxiv_2604_00681
