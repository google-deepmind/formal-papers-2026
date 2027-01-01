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

public import Papers.arxiv_2604_00681.TorusFourier
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Compactness
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Embeddings

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Poincaré–Wirtinger, Rellich–Kondrachov, Regularized Elliptic Resolvent, and Smooth Embeddings

Completes the Fourier-analytic infrastructure built on `TorusFourier.lean`:

1. Poincaré–Wirtinger inequality (`torus_poincare_wirtinger`) and Rellich–Kondrachov compact
   extraction (`rellich_kondrachov_W12`) on `W^{1,2}(𝕋^d)`.
2. Invertibility (`regEllipticCLE`), compact resolvent (`invRegEllipticCLM`,
   `isCompactOperator_invRegEllipticCLM`), and `H^{2k}` energy coercivity for
   `σ (I + Δ^{2k})` (`k ≥ 1`).
3. Supercritical smooth Sobolev embedding `H^m_per(𝕋^d) ↪ C^r_per(𝕋^d)` for `d < 2 * (m - r)`
   and `C^∞_per` regularity from all-order `H^m_per` membership.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_00681

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open PaperLib.Analysis.PDE PaperLib.UnitAddTorus
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Real

/-! ### 1. Poincaré–Wirtinger Inequality & Rellich–Kondrachov Compactness -/

section PoincareAndRellich

theorem torus_poincare_wirtinger {d : ℕ} {u : Euc d → ℝ} (hu : MemPeriodicW1p 2 u) :
    (2 * Real.pi) ^ 2 *
        ‖hu.memLp.toLp u - Lp.const 2 (torusMeasure d) (∫ x in unitCube d, u x)‖ ^ 2 ≤
      ∫ x in unitCube d, ‖periodicWeakGrad u x‖ ^ 2 := by
  let w := toPeriodicSobolevOne hu
  let μ_u : ℝ := ∫ x in unitCube d, u x
  let pf := UnitAddTorus.periodicFluctProj d 1 1 w
  have hpoinc := UnitAddTorus.periodicPoincare_le
    (UnitAddTorus.isPeriodicZeroMean_periodicFluctProj w)
  have henergy : UnitAddTorus.periodicGradEnergy d 1 pf =
      UnitAddTorus.periodicGradEnergy d 1 w := by
    simp only [UnitAddTorus.periodicGradEnergy_def]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [pf, UnitAddTorus.torusCosCoeff_periodicFluctProj,
        UnitAddTorus.torusSinCoeff_periodicFluctProj, hk, ↓reduceIte]
  have hval_pf : pf.toL2 =
      torusL2Equiv d (hu.memLp.toLp u - Lp.const 2 (torusMeasure d) μ_u) := by
    rw [UnitAddTorus.PeriodicSobolev.toL2_apply, map_sub, torusL2Equiv_const]
    refine UnitAddTorus.eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [UnitAddTorus.torusCosCoeff_periodicFluctProj,
        UnitAddTorus.torusCosCoeff_sub_periodic zero_lt_one, toPeriodicSobolevOne_val]
      have hc : torusCosCoeff (Lp.const 2 (UnitAddTorus.periodicBoxMeasure d 1) μ_u) k =
          if k = 0 then μ_u else 0 := by
        rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff zero_lt_one).1
          (Lp.coeFn_const 2 (UnitAddTorus.periodicBoxMeasure d 1) μ_u)) k,
          show Function.const (UnitAddTorus (Fin d)) μ_u = fun _ ↦ μ_u from rfl,
          UnitAddTorus.torusCosCoeff_const]
      rw [hc]
      by_cases hk : k = 0
      · subst hk
        have hmean : torusCosCoeff (torusL2Equiv d (hu.memLp.toLp u)) 0 = μ_u := by
          rw [torusCosCoeff_def, neg_zero, UnitAddTorus.mFourier_zero]
          simp only [ContinuousMap.one_apply, Complex.one_re, one_smul,
            ← UnitAddTorus.periodicBoxMeasure_one d, integral_torusL2Equiv]
          exact integral_congr_ae hu.memLp.coeFn_toLp
        simp only [↓reduceIte, hmean, sub_self]
      · simp [hk]
    · rw [UnitAddTorus.torusSinCoeff_periodicFluctProj,
        UnitAddTorus.torusSinCoeff_sub_periodic zero_lt_one, toPeriodicSobolevOne_val]
      have hs : torusSinCoeff (Lp.const 2 (UnitAddTorus.periodicBoxMeasure d 1) μ_u) k = 0 := by
        rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff zero_lt_one).1
          (Lp.coeFn_const 2 (UnitAddTorus.periodicBoxMeasure d 1) μ_u)) k,
          show Function.const (UnitAddTorus (Fin d)) μ_u = fun _ ↦ μ_u from rfl,
          UnitAddTorus.torusSinCoeff_const]
      rw [hs, sub_zero]
      by_cases hk : k = 0
      · subst hk
        have hsin0 : ∀ x : Euc d, fourierSin (0 : Fin d → ℤ) x = 0 := fun x ↦ by
          have h := fourierSin_neg (0 : Fin d → ℤ) x
          rw [neg_zero] at h; linarith
        have hz : torusSinCoeff (torusL2Equiv d (hu.memLp.toLp u)) 0 = 0 := by
          rw [torusSinCoeff_torusL2Equiv_eq hu.memLp 0]
          simp [hsin0]
        rw [hz]; simp
      · simp [hk]
  rw [hval_pf, (torusL2Equiv d).norm_map, henergy,
    ← integral_norm_sq_grad_eq_periodicGradEnergy hu] at hpoinc
  simpa only [div_one] using hpoinc

theorem torus_poincare_wirtinger_norm_le {d : ℕ} {u : Euc d → ℝ} (hu : MemPeriodicW1p 2 u) :
    ‖hu.memLp.toLp u‖ ≤
      (2 * Real.pi)⁻¹ * Real.sqrt (∫ x in unitCube d, ‖periodicWeakGrad u x‖ ^ 2) +
      |∫ x in unitCube d, u x| := by
  let μ_u : ℝ := ∫ x in unitCube d, u x
  let cLp : Lp ℝ 2 (torusMeasure d) := Lp.const 2 (torusMeasure d) μ_u
  have hp := torus_poincare_wirtinger hu
  have hdiff : ‖hu.memLp.toLp u - cLp‖ ≤
      (2 * Real.pi)⁻¹ * Real.sqrt (∫ x in unitCube d, ‖periodicWeakGrad u x‖ ^ 2) := by
    have hsq : ((2 * Real.pi) * ‖hu.memLp.toLp u - cLp‖) ^ 2 ≤
        (Real.sqrt (∫ x in unitCube d, ‖periodicWeakGrad u x‖ ^ 2)) ^ 2 := by
      rw [mul_pow,
        Real.sq_sqrt (setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦ sq_nonneg _)]
      exact hp
    have hle : (2 * Real.pi) * ‖hu.memLp.toLp u - cLp‖ ≤
        Real.sqrt (∫ x in unitCube d, ‖periodicWeakGrad u x‖ ^ 2) := by
      nlinarith [Real.pi_pos, norm_nonneg (hu.memLp.toLp u - cLp),
        Real.sqrt_nonneg (∫ x in unitCube d, ‖periodicWeakGrad u x‖ ^ 2)]
    exact (le_inv_mul_iff₀ (by positivity : 0 < 2 * Real.pi)).2 hle
  have hmr : (torusMeasure d).real Set.univ = 1 := by
    simp [Measure.real, torusMeasure, volume_unitCube d]
  have hc : ‖cLp‖ = |μ_u| := by
    rw [Lp.norm_const (p := 2) (μ := torusMeasure d) (c := μ_u) (by norm_num), hmr]
    simp [Real.norm_eq_abs]
  calc ‖hu.memLp.toLp u‖
      = ‖(hu.memLp.toLp u - cLp) + cLp‖ := by congr 1; abel
    _ ≤ ‖hu.memLp.toLp u - cLp‖ + ‖cLp‖ := norm_add_le _ _
    _ ≤ (2 * Real.pi)⁻¹ * Real.sqrt (∫ x in unitCube d, ‖periodicWeakGrad u x‖ ^ 2) + |μ_u| :=
        add_le_add hdiff hc.le

theorem rellich_kondrachov_W12 {d : ℕ} {u : ℕ → Euc d → ℝ}
    (hu : ∀ n, MemPeriodicW1p 2 (u n)) {M : ℝ}
    (hM : ∀ n, ∫ x in unitCube d, (u n x) ^ 2 + ‖periodicWeakGrad (u n) x‖ ^ 2 ≤ M) :
    ∃ (uStar : Euc d → ℝ) (huStar : MemPeriodicW1p 2 uStar) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun j ↦ (hu (φ j)).memLp.toLp (u (φ j))) atTop
        (𝓝 (huStar.memLp.toLp uStar)) ∧
      (∀ v : Lp ℝ 2 (torusMeasure d), Tendsto (fun j ↦
          ⟪(hu (φ j)).memLp.toLp (u (φ j)), v⟫_ℝ) atTop
          (𝓝 ⟪huStar.memLp.toLp uStar, v⟫_ℝ)) ∧
      (∀ (i : Fin d) (v : Lp ℝ 2 (torusMeasure d)), Tendsto (fun j ↦
          ⟪(memLp_coord (hu (φ j)).memLp_grad i).toLp fun x ↦
              periodicWeakGrad (u (φ j)) x i, v⟫_ℝ) atTop
          (𝓝 ⟪(memLp_coord huStar.memLp_grad i).toLp fun x ↦
              periodicWeakGrad uStar x i, v⟫_ℝ)) := by
  have hM0 : 0 ≤ M := (setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦ by positivity).trans
    (hM 0)
  have hbd : ∀ n, ‖toPeriodicSobolevOne (hu n)‖ ≤ Real.sqrt M := fun n ↦ by
    have hsq : ‖toPeriodicSobolevOne (hu n)‖ ^ 2 ≤ (Real.sqrt M) ^ 2 := by
      rw [norm_sq_periodicSobolevOne_eq, Real.sq_sqrt hM0]
      exact hM n
    nlinarith [norm_nonneg (toPeriodicSobolevOne (hu n)), Real.sqrt_nonneg M]
  obtain ⟨wStar, φ, hφ, _, hweak, hstrong⟩ :=
    UnitAddTorus.PeriodicSobolev.exists_subseq_weak_and_strong_toLower (m₁ := 0) (m₂ := 1)
      zero_lt_one hbd
  let uStar : Euc d → ℝ := toEucFun wStar.val
  obtain ⟨huStar, hgradStar⟩ := memPeriodicW1p_of_periodicSobolev (le_refl 1) wStar
  have huStar_lp : huStar.memLp.toLp uStar = (torusL2Equiv d).symm wStar.val :=
    (toLp_congr_ae huStar.memLp (memLp_toEucFun wStar.val) (EventuallyEq.refl _ _)).trans
      (toLp_toEucFun wStar.val)
  refine ⟨uStar, huStar, φ, hφ, ?_, ?_, ?_⟩
  · have hstrong' :=
      UnitAddTorus.PeriodicSobolev.toL2.continuous.continuousAt.tendsto.comp hstrong
    have ht := (torusL2Equiv d).symm.continuous.continuousAt.tendsto.comp hstrong'
    simp_rw [Function.comp_def, UnitAddTorus.PeriodicSobolev.toL2_toLower,
      UnitAddTorus.PeriodicSobolev.toL2_apply, toPeriodicSobolevOne_val,
      LinearIsometryEquiv.symm_apply_apply, ← huStar_lp] at ht
    exact ht
  · intro v
    have hcont : ∀ j, ⟪(hu (φ j)).memLp.toLp (u (φ j)), v⟫_ℝ =
        ⟪toPeriodicSobolevOne (hu (φ j)), (InnerProductSpace.toDual ℝ _).symm
          ((innerSL ℝ (torusL2Equiv d v)).comp UnitAddTorus.PeriodicSobolev.toL2)⟫_ℝ := fun j ↦ by
      rw [← inner_torusL2Equiv]
      conv_rhs => rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      simp only [ContinuousLinearMap.comp_apply, UnitAddTorus.PeriodicSobolev.toL2_apply,
        toPeriodicSobolevOne_val, innerSL_apply_apply]
      exact real_inner_comm _ _
    have hlim : ⟪huStar.memLp.toLp uStar, v⟫_ℝ =
        ⟪wStar, (InnerProductSpace.toDual ℝ _).symm
          ((innerSL ℝ (torusL2Equiv d v)).comp UnitAddTorus.PeriodicSobolev.toL2)⟫_ℝ := by
      rw [← inner_torusL2Equiv, huStar_lp, (torusL2Equiv d).apply_symm_apply]
      conv_rhs => rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      simp only [ContinuousLinearMap.comp_apply, UnitAddTorus.PeriodicSobolev.toL2_apply,
        innerSL_apply_apply]
      exact real_inner_comm _ _
    simp_rw [hcont, hlim]
    exact hweak _
  · intro i v
    let F : UnitAddTorus.PeriodicSobolev d 1 1 →L[ℝ] ℝ :=
      (innerSL ℝ (torusL2Equiv d v)).comp
        (UnitAddTorus.PeriodicSobolev.toL2.comp
          (UnitAddTorus.periodicPartialL d 1 0 i))
    let r := (InnerProductSpace.toDual ℝ (UnitAddTorus.PeriodicSobolev d 1 1)).symm F
    have hcont : ∀ j,
        ⟪(memLp_coord (hu (φ j)).memLp_grad i).toLp fun x ↦ periodicWeakGrad (u (φ j)) x i,
            v⟫_ℝ =
        ⟪toPeriodicSobolevOne (hu (φ j)), r⟫_ℝ := fun j ↦ by
      rw [← inner_torusL2Equiv, torusL2Equiv_weakGrad_eq_periodicPartialL (hu (φ j)) i]
      conv_rhs => rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      simp only [F, ContinuousLinearMap.comp_apply, UnitAddTorus.PeriodicSobolev.toL2_apply,
        innerSL_apply_apply]
      exact real_inner_comm _ _
    have hlim :
        ⟪(memLp_coord huStar.memLp_grad i).toLp fun x ↦ periodicWeakGrad uStar x i, v⟫_ℝ =
        ⟪wStar, r⟫_ℝ := by
      have heq_lp : (memLp_coord huStar.memLp_grad i).toLp (fun x ↦ periodicWeakGrad uStar x i) =
          (torusL2Equiv d).symm
            (UnitAddTorus.periodicPartialL d 1 0 i (wStar.toLower le_rfl)).val :=
        (toLp_congr_ae (memLp_coord huStar.memLp_grad i) (memLp_toEucFun _)
          (hgradStar i)).trans (toLp_toEucFun _)
      rw [← inner_torusL2Equiv, heq_lp, (torusL2Equiv d).apply_symm_apply,
        UnitAddTorus.PeriodicSobolev.toLower_refl]
      conv_rhs => rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      simp only [F, ContinuousLinearMap.comp_apply, UnitAddTorus.PeriodicSobolev.toL2_apply,
        innerSL_apply_apply]
      exact real_inner_comm _ _
    simp_rw [hcont, hlim]
    exact hweak r

end PoincareAndRellich

/-! ### 2. Iterated Periodic Laplacian & Regularized Elliptic Operator `σ (I + Δ^{2k})` -/

section RegularizedEllipticOperator

/-- Spectral iterated periodic Laplacian `Δ^k : H^{m + 2k} →L[ℝ] H^m`. -/
def iterPeriodicLaplacianL (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    (k : ℕ) → UnitAddTorus.PeriodicSobolev d L (m + 2 * k) →L[ℝ] UnitAddTorus.PeriodicSobolev d L m
  | 0 => ContinuousLinearMap.id ℝ _
  | k + 1 =>
      (iterPeriodicLaplacianL d L m k).comp
        (UnitAddTorus.periodicLaplacianL d L (m + 2 * k))

@[simp]
theorem torusCosCoeff_iterPeriodicLaplacianL {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ} :
    ∀ (k : ℕ) (u : UnitAddTorus.PeriodicSobolev d L (m + 2 * k)) (ξ : Fin d → ℤ),
      torusCosCoeff (iterPeriodicLaplacianL d L m k u).val ξ =
        (-UnitAddTorus.periodicFreqSq L ξ) ^ k * torusCosCoeff u.val ξ
  | 0, u, _ => by simp [iterPeriodicLaplacianL]
  | k + 1, u, ξ => by
      change torusCosCoeff (iterPeriodicLaplacianL d L m k
        (UnitAddTorus.periodicLaplacianL d L (m + 2 * k) u)).val ξ = _
      rw [torusCosCoeff_iterPeriodicLaplacianL k,
        UnitAddTorus.torusCosCoeff_periodicLaplacianL]
      rw [pow_succ]; ring

@[simp]
theorem torusSinCoeff_iterPeriodicLaplacianL {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ} :
    ∀ (k : ℕ) (u : UnitAddTorus.PeriodicSobolev d L (m + 2 * k)) (ξ : Fin d → ℤ),
      torusSinCoeff (iterPeriodicLaplacianL d L m k u).val ξ =
        (-UnitAddTorus.periodicFreqSq L ξ) ^ k * torusSinCoeff u.val ξ
  | 0, u, _ => by simp [iterPeriodicLaplacianL]
  | k + 1, u, ξ => by
      change torusSinCoeff (iterPeriodicLaplacianL d L m k
        (UnitAddTorus.periodicLaplacianL d L (m + 2 * k) u)).val ξ = _
      rw [torusSinCoeff_iterPeriodicLaplacianL k,
        UnitAddTorus.torusSinCoeff_periodicLaplacianL]
      rw [pow_succ]; ring

private lemma one_add_pow_le_two_pow_mul {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (1 + x) ^ n ≤ 2 ^ n * (1 + x ^ n) := by
  by_cases h1 : x ≤ 1
  · calc (1 + x) ^ n ≤ (1 + 1 : ℝ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = 2 ^ n * 1 := by norm_num
      _ ≤ 2 ^ n * (1 + x ^ n) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hx n)) (by positivity)
  · have hx1 : 1 ≤ x := (not_le.1 h1).le
    calc (1 + x) ^ n ≤ (x + x) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = 2 ^ n * x ^ n := by rw [← two_mul, mul_pow]
      _ ≤ 2 ^ n * (1 + x ^ n) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

private lemma one_add_pow_ge_one_add {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    1 + x ^ n ≤ (1 + x) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hpow : 0 ≤ (1 + x) ^ m := pow_nonneg (by linarith) m
    have h1 : 1 ≤ (1 + x) ^ m := one_le_pow₀ (by linarith)
    calc 1 + x ^ (m + 1) = 1 + x ^ m * x := by rw [pow_succ]
      _ ≤ 1 + (1 + x ^ m) * x := by gcongr; exact le_add_of_nonneg_left zero_le_one
      _ ≤ 1 + (1 + x) ^ m * x := by gcongr
      _ ≤ (1 + x) ^ m + (1 + x) ^ m * x := add_le_add h1 le_rfl
      _ = (1 + x) ^ (m + 1) := by rw [pow_succ]; ring

/-- Fourier symbol of `σ (I + Δ^{2k})`. -/
def regSymbol {d : ℕ} (σ : ℝ) (k : ℕ) (ξ : Fin d → ℤ) : ℝ :=
  σ * (1 + (UnitAddTorus.periodicFreqSq 1 ξ) ^ (2 * k))

private def sobolevCast {d m₁ m₂ : ℕ} (h : m₁ = m₂) :
    UnitAddTorus.PeriodicSobolev d 1 m₁ ≃L[ℝ] UnitAddTorus.PeriodicSobolev d 1 m₂ where
  toLinearEquiv :=
    { toFun := UnitAddTorus.PeriodicSobolev.toLower h.symm.le
      invFun := UnitAddTorus.PeriodicSobolev.toLower h.le
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun _ ↦ UnitAddTorus.PeriodicSobolev.ext
        (by simp only [UnitAddTorus.PeriodicSobolev.val_toLower])
      right_inv := fun _ ↦ UnitAddTorus.PeriodicSobolev.ext
        (by simp only [UnitAddTorus.PeriodicSobolev.val_toLower]) }
  continuous_toFun := (UnitAddTorus.PeriodicSobolev.toLower h.symm.le).continuous
  continuous_invFun := (UnitAddTorus.PeriodicSobolev.toLower h.le).continuous

@[simp]
private lemma val_sobolevCast {d m₁ m₂ : ℕ} (h : m₁ = m₂)
    (u : UnitAddTorus.PeriodicSobolev d 1 m₁) : (sobolevCast h u).val = u.val := by
  dsimp only [sobolevCast]
  exact UnitAddTorus.PeriodicSobolev.val_toLower _ _

private theorem regSymbol_even {d : ℕ} (σ : ℝ) (k : ℕ) (ξ : Fin d → ℤ) :
    regSymbol σ k (-ξ) = regSymbol σ k ξ := by
  simp [regSymbol]

private theorem regSymbol_lower {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (k : ℕ) (ξ : Fin d → ℤ) :
    (σ / (2 : ℝ) ^ (2 * k)) * (1 + UnitAddTorus.periodicFreqSq 1 ξ) ^ (2 * k) ≤
      regSymbol σ k ξ := by
  have h := one_add_pow_le_two_pow_mul (UnitAddTorus.periodicFreqSq_nonneg 1 ξ) (2 * k)
  dsimp only [regSymbol]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * k))]
  calc σ * (1 + UnitAddTorus.periodicFreqSq 1 ξ) ^ (2 * k)
      ≤ σ * (2 ^ (2 * k) * (1 + UnitAddTorus.periodicFreqSq 1 ξ ^ (2 * k))) :=
        mul_le_mul_of_nonneg_left h hσ.le
    _ = σ * (1 + UnitAddTorus.periodicFreqSq 1 ξ ^ (2 * k)) * 2 ^ (2 * k) := by ring

private theorem regSymbol_upper {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (k : ℕ) (hk : 1 ≤ k)
    (ξ : Fin d → ℤ) :
    regSymbol σ k ξ ≤ σ * (1 + UnitAddTorus.periodicFreqSq 1 ξ) ^ (2 * k) :=
  mul_le_mul_of_nonneg_left
    (one_add_pow_ge_one_add (UnitAddTorus.periodicFreqSq_nonneg 1 ξ) (by omega)) hσ.le

/-- Regularized elliptic isomorphism `σ (I + Δ^{2k}) : H^{m+4k} ≃L[ℝ] H^m` (`k ≥ 1`, `σ > 0`). -/
def regEllipticCLE (d m k : ℕ) (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    UnitAddTorus.PeriodicSobolev d 1 (m + 4 * k) ≃L[ℝ] UnitAddTorus.PeriodicSobolev d 1 m :=
  let hc1 : 0 < σ / (2 : ℝ) ^ (2 * k) := div_pos hσ (by positivity)
  let e := UnitAddTorus.periodicMultiplierCLE (d := d) (L := 1) (m := m) (s := 2 * k)
    (regSymbol σ k) (regSymbol_even σ k) hc1 (regSymbol_lower hσ k) (regSymbol_upper hσ k hk)
  (sobolevCast (by ring : m + 4 * k = m + 2 * (2 * k))).trans e

@[simp]
theorem torusCosCoeff_regEllipticCLE {d m k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    (u : UnitAddTorus.PeriodicSobolev d 1 (m + 4 * k)) (ξ : Fin d → ℤ) :
    torusCosCoeff (regEllipticCLE d m k hk hσ u).val ξ =
      regSymbol σ k ξ * torusCosCoeff u.val ξ := by
  dsimp only [regEllipticCLE, ContinuousLinearEquiv.trans_apply]
  rw [UnitAddTorus.torusCosCoeff_periodicMultiplierCLE, val_sobolevCast]

@[simp]
theorem torusSinCoeff_regEllipticCLE {d m k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    (u : UnitAddTorus.PeriodicSobolev d 1 (m + 4 * k)) (ξ : Fin d → ℤ) :
    torusSinCoeff (regEllipticCLE d m k hk hσ u).val ξ =
      regSymbol σ k ξ * torusSinCoeff u.val ξ := by
  dsimp only [regEllipticCLE, ContinuousLinearEquiv.trans_apply]
  rw [UnitAddTorus.torusSinCoeff_periodicMultiplierCLE, val_sobolevCast]

/-- Compact inverse resolvent `[σ(I + Δ^{2k})]⁻¹ : L² →L[ℝ] H^{2k}` (`k ≥ 1`). -/
def invRegEllipticCLM (d k : ℕ) (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    UnitAddTorus.PeriodicSobolev d 1 0 →L[ℝ] UnitAddTorus.PeriodicSobolev d 1 (2 * k) :=
  (UnitAddTorus.PeriodicSobolev.toLower (by omega : 2 * k ≤ 0 + 4 * k)).comp
    (regEllipticCLE d 0 k hk hσ).symm.toContinuousLinearMap

theorem isCompactOperator_invRegEllipticCLM (d k : ℕ) (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    IsCompactOperator (invRegEllipticCLM d k hk hσ) := by
  obtain ⟨K, hK_comp, hK_nhds⟩ := UnitAddTorus.PeriodicSobolev.isCompactOperator_toLower
    (d := d) (L := 1) (by omega : 2 * k < 0 + 4 * k)
  refine ⟨K, hK_comp, ?_⟩
  let S := (regEllipticCLE d 0 k hk hσ).symm.toContinuousLinearMap
  have hpre : S ⁻¹' (UnitAddTorus.PeriodicSobolev.toLower (d := d) (L := 1)
      (by omega : 2 * k ≤ 0 + 4 * k) ⁻¹' K) ∈ 𝓝 (0 : UnitAddTorus.PeriodicSobolev d 1 0) :=
    S.continuous.continuousAt.preimage_mem_nhds (by simpa only [map_zero] using hK_nhds)
  exact hpre

theorem norm_sq_periodicSobolev_le_laplacian {d k : ℕ} (_hk : 1 ≤ k)
    (w : UnitAddTorus.PeriodicSobolev d 1 (2 * k)) :
    ‖w‖ ^ 2 ≤ (2 : ℝ) ^ (2 * k) *
      (‖w.toL2‖ ^ 2 +
        ‖(iterPeriodicLaplacianL d 1 0 k (w.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^
          2) := by
  let w' := w.toLower (by omega : 0 + 2 * k ≤ 2 * k)
  have h1 := UnitAddTorus.PeriodicSobolev.hasSum_norm_sq w
  have hL2 := UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure zero_lt_one w.toL2
  have hDk := UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure zero_lt_one
    (iterPeriodicLaplacianL d 1 0 k w').toL2
  have h2 := (hL2.add hDk).mul_left ((2 : ℝ) ^ (2 * k))
  refine hasSum_le (fun ξ ↦ ?_) h1 h2
  have hpow := one_add_pow_le_two_pow_mul (UnitAddTorus.periodicFreqSq_nonneg 1 ξ) (2 * k)
  simp only [UnitAddTorus.PeriodicSobolev.toL2_apply, torusCosCoeff_iterPeriodicLaplacianL,
    torusSinCoeff_iterPeriodicLaplacianL, w', UnitAddTorus.PeriodicSobolev.val_toLower,
    one_pow, one_mul]
  have hev : ((-UnitAddTorus.periodicFreqSq 1 ξ) ^ k) ^ 2 =
      (UnitAddTorus.periodicFreqSq 1 ξ) ^ (2 * k) := by
    rw [← pow_mul, mul_comm k 2, pow_mul, neg_sq, ← pow_mul]
  have hnonneg : 0 ≤ torusCosCoeff w.val ξ ^ 2 + torusSinCoeff w.val ξ ^ 2 := by positivity
  calc (1 + UnitAddTorus.periodicFreqSq 1 ξ) ^ (2 * k) *
        (torusCosCoeff w.val ξ ^ 2 + torusSinCoeff w.val ξ ^ 2)
      ≤ ((2 : ℝ) ^ (2 * k) * (1 + UnitAddTorus.periodicFreqSq 1 ξ ^ (2 * k))) *
        (torusCosCoeff w.val ξ ^ 2 + torusSinCoeff w.val ξ ^ 2) :=
        mul_le_mul_of_nonneg_right hpow hnonneg
    _ = (2 : ℝ) ^ (2 * k) *
        ((torusCosCoeff w.val ξ ^ 2 + torusSinCoeff w.val ξ ^ 2) +
          (((-UnitAddTorus.periodicFreqSq 1 ξ) ^ k * torusCosCoeff w.val ξ) ^ 2 +
            ((-UnitAddTorus.periodicFreqSq 1 ξ) ^ k * torusSinCoeff w.val ξ) ^ 2)) := by
        rw [mul_pow, mul_pow, hev]; ring

theorem inner_regEllipticCLE_eq {d k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    (u : UnitAddTorus.PeriodicSobolev d 1 (0 + 4 * k))
    (v : UnitAddTorus.PeriodicSobolev d 1 (2 * k)) :
    ⟪(regEllipticCLE d 0 k hk hσ u).toL2, v.toL2⟫_ℝ =
      σ * (⟪u.toL2, v.toL2⟫_ℝ +
        ⟪(iterPeriodicLaplacianL d 1 0 k
            (u.toLower (by omega : 0 + 2 * k ≤ 0 + 4 * k))).toL2,
          (iterPeriodicLaplacianL d 1 0 k
            (v.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2⟫_ℝ) := by
  have h1 := UnitAddTorus.hasSum_inner_periodicBoxMeasure zero_lt_one
    (regEllipticCLE d 0 k hk hσ u).toL2 v.toL2
  have huL := UnitAddTorus.hasSum_inner_periodicBoxMeasure zero_lt_one u.toL2 v.toL2
  have hDk := UnitAddTorus.hasSum_inner_periodicBoxMeasure zero_lt_one
    (iterPeriodicLaplacianL d 1 0 k (u.toLower (by omega : 0 + 2 * k ≤ 0 + 4 * k))).toL2
    (iterPeriodicLaplacianL d 1 0 k (v.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2
  have h2 := (huL.add hDk).mul_left σ
  refine h1.unique (h2.congr_fun fun ξ ↦ ?_)
  simp only [UnitAddTorus.PeriodicSobolev.toL2_apply, torusCosCoeff_regEllipticCLE,
    torusSinCoeff_regEllipticCLE, torusCosCoeff_iterPeriodicLaplacianL,
    torusSinCoeff_iterPeriodicLaplacianL, one_pow, one_mul, regSymbol]
  rw [UnitAddTorus.PeriodicSobolev.val_toLower, UnitAddTorus.PeriodicSobolev.val_toLower]
  have hev : ((-UnitAddTorus.periodicFreqSq 1 ξ) ^ k) ^ 2 =
      (UnitAddTorus.periodicFreqSq 1 ξ) ^ (2 * k) := by
    rw [← pow_mul, mul_comm k 2, pow_mul, neg_sq, ← pow_mul]
  rw [← hev]; ring

theorem torusL2Equiv_iterLaplacian {d m : ℕ} :
    ∀ (k : ℕ) {f : Euc d → ℝ} (hf : IsPeriodicContDiff ((m + 2 * k : ℕ) : WithTop ℕ∞) f),
      let fSob : UnitAddTorus.PeriodicSobolev d 1 (m + 2 * k) :=
        ⟨torusL2Equiv d (((hf.of_le bot_le).memLp 2).toLp f),
          memPeriodicSobolev_of_isPeriodicContDiff (m + 2 * k) hf⟩
      (iterPeriodicLaplacianL d 1 m k fSob).val =
        torusL2Equiv d ((((((hf.of_le
          (by exact_mod_cast (by omega : 0 + 2 * k ≤ m + 2 * k))).iterLaplacian_periodic k
            (n := 0)).of_le bot_le).memLp 2).toLp (iterLaplacian k f)))
  | 0, f, hf => by
      simp only [Nat.mul_zero, Nat.add_zero, iterPeriodicLaplacianL, ContinuousLinearMap.id_apply,
        iterLaplacian_zero]
  | k + 1, f, hf => by
      have hf2k : IsPeriodicContDiff (((m + 2 * k) + 2 : ℕ) : WithTop ℕ∞) f := by
        simpa only [Nat.mul_succ, Nat.add_assoc] using hf
      have hlap := IsPeriodicContDiff.laplacian_periodic (n := ((m + 2 * k : ℕ) : WithTop ℕ∞)) hf2k
      have hlap_eq :
          (UnitAddTorus.periodicLaplacianL d 1 (m + 2 * k)
            ⟨torusL2Equiv d (((hf.of_le bot_le).memLp 2).toLp f),
              memPeriodicSobolev_of_isPeriodicContDiff (m + 2 * (k + 1)) hf⟩) =
          ⟨torusL2Equiv d (((hlap.of_le bot_le).memLp 2).toLp (Δ f)),
            memPeriodicSobolev_of_isPeriodicContDiff (m + 2 * k) hlap⟩ := by
        apply UnitAddTorus.PeriodicSobolev.ext
        simpa only [Nat.mul_succ, Nat.add_assoc] using torusL2Equiv_laplacian hf2k
      change (iterPeriodicLaplacianL d 1 m k
        (UnitAddTorus.periodicLaplacianL d 1 (m + 2 * k)
          ⟨torusL2Equiv d (((hf.of_le bot_le).memLp 2).toLp f),
            memPeriodicSobolev_of_isPeriodicContDiff (m + 2 * (k + 1)) hf⟩)).val = _
      rw [hlap_eq]
      have ih := torusL2Equiv_iterLaplacian (d := d) (m := m) k hlap
      refine ih.trans ?_
      exact torusL2Equiv_congr_ae _ _ (ae_of_all _ fun x ↦ by
        rw [iterLaplacian_succ_left])

end RegularizedEllipticOperator

/-! ### 3. Supercritical Smooth Embedding `H^m_per ↪ C^r_per` (`d < 2 * (m - r)`) -/

section SupercriticalSmoothEmbedding

/-- Pointwise Fourier series synthesis `∑_k (c_k cos(2π k·x) - s_k sin(2π k·x))` on `Euc d`. -/
def fourierEval {d m : ℕ} (u : UnitAddTorus.PeriodicSobolev d 1 m) (x : Euc d) : ℝ :=
  ∑' k : Fin d → ℤ,
    (torusCosCoeff u.val k * fourierCos k x - torusSinCoeff u.val k * fourierSin k x)

private lemma norm_iteratedFDeriv_fourierMode {d : ℕ} (k : Fin d → ℤ) (a b : ℝ) (j : ℕ)
    (x : Euc d) :
    ‖iteratedFDeriv ℝ j (fun y ↦ a * fourierCos k y - b * fourierSin k y) x‖ ≤
      (|a| + |b|) * (Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k)) ^ j := by
  have hc : ContDiff ℝ ((j : ℕ∞) : WithTop ℕ∞) (fun y ↦ a * fourierCos k y) :=
    contDiff_const.mul ((isPeriodicContDiff_fourierCos k).1.of_le
      (WithTop.coe_le_coe.mpr le_top))
  have hs : ContDiff ℝ ((j : ℕ∞) : WithTop ℕ∞) (fun y ↦ b * fourierSin k y) :=
    contDiff_const.mul ((isPeriodicContDiff_fourierSin k).1.of_le
      (WithTop.coe_le_coe.mpr le_top))
  have hsub := iteratedFDeriv_sub_apply (hc.contDiffAt (x := x)) (hs.contDiffAt (x := x)) (i := j)
  rw [show (fun y ↦ a * fourierCos k y - b * fourierSin k y) =
      (fun y ↦ a * fourierCos k y) - (fun y ↦ b * fourierSin k y) from rfl, hsub]
  have hca : iteratedFDeriv ℝ j (fun y ↦ a * fourierCos k y) x =
      a • iteratedFDeriv ℝ j (fourierCos k) x := by
    change iteratedFDeriv ℝ j (a • fourierCos k) x = _
    exact iteratedFDeriv_const_smul_apply
      (((isPeriodicContDiff_fourierCos k).1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  have hsa : iteratedFDeriv ℝ j (fun y ↦ b * fourierSin k y) x =
      b • iteratedFDeriv ℝ j (fourierSin k) x := by
    change iteratedFDeriv ℝ j (b • fourierSin k) x = _
    exact iteratedFDeriv_const_smul_apply
      (((isPeriodicContDiff_fourierSin k).1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  rw [hca, hsa]
  have hc_bnd : ‖iteratedFDeriv ℝ j (fourierCos k) x‖ ≤
      (Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k)) ^ j := by
    have hcomp : fourierCos k = Real.cos ∘ freqCLM k := funext fun y ↦ by
      simp [fourierCos_apply, freqCLM_apply]
    rw [hcomp, (freqCLM k).iteratedFDeriv_comp_right (Real.contDiff_cos.of_le le_top) x
      (WithTop.coe_le_coe.mpr le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_fin, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      Real.norm_eq_abs]
    have h1 := Real.abs_iteratedDeriv_cos_le_one j (freqCLM k x)
    have hL : ‖freqCLM k‖ ≤ Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k) := by
      rw [norm_freqCLM]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
    calc |iteratedDeriv j Real.cos (freqCLM k x)| * ‖freqCLM k‖ ^ j
        ≤ 1 * (Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k)) ^ j :=
          mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hL j) (by positivity) zero_le_one
      _ = (Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k)) ^ j := one_mul _
  have hs_bnd : ‖iteratedFDeriv ℝ j (fourierSin k) x‖ ≤
      (Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k)) ^ j := by
    have hcomp : fourierSin k = Real.sin ∘ freqCLM k := funext fun y ↦ by
      simp [fourierSin_apply, freqCLM_apply]
    rw [hcomp, (freqCLM k).iteratedFDeriv_comp_right (Real.contDiff_sin.of_le le_top) x
      (WithTop.coe_le_coe.mpr le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_fin, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      Real.norm_eq_abs]
    have h1 := Real.abs_iteratedDeriv_sin_le_one j (freqCLM k x)
    have hL : ‖freqCLM k‖ ≤ Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k) := by
      rw [norm_freqCLM]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
    calc |iteratedDeriv j Real.sin (freqCLM k x)| * ‖freqCLM k‖ ^ j
        ≤ 1 * (Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k)) ^ j :=
          mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hL j) (by positivity) zero_le_one
      _ = (Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k)) ^ j := one_mul _
  calc ‖a • iteratedFDeriv ℝ j (fourierCos k) x - b • iteratedFDeriv ℝ j (fourierSin k) x‖
      ≤ ‖a • iteratedFDeriv ℝ j (fourierCos k) x‖ +
          ‖b • iteratedFDeriv ℝ j (fourierSin k) x‖ := norm_sub_le _ _
    _ = |a| * ‖iteratedFDeriv ℝ j (fourierCos k) x‖ +
          |b| * ‖iteratedFDeriv ℝ j (fourierSin k) x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |a| * (Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k)) ^ j +
          |b| * (Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k)) ^ j := by gcongr
    _ = (|a| + |b|) * (Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k)) ^ j := by ring

private lemma tsum_cauchy_schwarz_nonneg {ι : Type*} {a b : ι → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha2 : Summable (fun i ↦ a i ^ 2)) (hb2 : Summable (fun i ↦ b i ^ 2)) :
    Summable (fun i ↦ a i * b i) ∧
      ∑' i, a i * b i ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  have hsum : Summable (fun i ↦ a i * b i) := by
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (ha0 i) (hb0 i)) (fun i ↦ ?_)
      ((ha2.add hb2).div_const 2)
    nlinarith [sq_nonneg (a i - b i)]
  refine ⟨hsum, ?_⟩
  let A := ∑' i, a i ^ 2
  let B := ∑' i, b i ^ 2
  have hA0 : 0 ≤ A := tsum_nonneg fun i ↦ sq_nonneg (a i)
  have hB0 : 0 ≤ B := tsum_nonneg fun i ↦ sq_nonneg (b i)
  by_cases hA : A = 0
  · have hzero : ∀ i, a i = 0 := fun i ↦ by
      have hi : a i ^ 2 = 0 := le_antisymm
        ((ha2.le_tsum i fun j _ ↦ sq_nonneg (a j)).trans_eq hA) (sq_nonneg _)
      exact sq_eq_zero_iff.1 hi
    simp [hzero]
  by_cases hB : B = 0
  · have hzero : ∀ i, b i = 0 := fun i ↦ by
      have hi : b i ^ 2 = 0 := le_antisymm
        ((hb2.le_tsum i fun j _ ↦ sq_nonneg (b j)).trans_eq hB) (sq_nonneg _)
      exact sq_eq_zero_iff.1 hi
    simp [hzero]
  have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
  have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
  let t : ℝ := Real.sqrt (B / A)
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos hBpos hApos)
  have hle : ∀ i, a i * b i ≤ (t * a i ^ 2 + t⁻¹ * b i ^ 2) / 2 := fun i ↦ by
    have hsq : 0 ≤ (Real.sqrt t * a i - (Real.sqrt t)⁻¹ * b i) ^ 2 := sq_nonneg _
    have h1 : 2 * (Real.sqrt t * a i) * ((Real.sqrt t)⁻¹ * b i) = 2 * (a i * b i) := by
      have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
      calc 2 * (Real.sqrt t * a i) * ((Real.sqrt t)⁻¹ * b i)
          = 2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (a i * b i) := by ring
        _ = 2 * 1 * (a i * b i) := by rw [mul_inv_cancel₀ hne]
        _ = 2 * (a i * b i) := by ring
    rw [← mul_assoc] at h1
    have h2 : (Real.sqrt t * a i - (Real.sqrt t)⁻¹ * b i) ^ 2 =
        t * a i ^ 2 - 2 * (a i * b i) + t⁻¹ * b i ^ 2 := by
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ht.le, inv_pow, Real.sq_sqrt ht.le]
      linarith [h1]
    linarith
  have htsum : ∑' i, a i * b i ≤ (t * A + t⁻¹ * B) / 2 := by
    have hcomb := (ha2.mul_left t |>.add (hb2.mul_left t⁻¹)).div_const 2
    refine (hsum.tsum_le_tsum hle hcomb).trans_eq ?_
    rw [tsum_div_const, (ha2.mul_left t).tsum_add (hb2.mul_left t⁻¹),
      tsum_mul_left, tsum_mul_left]
  refine htsum.trans_eq ?_
  have htA : t * A = Real.sqrt A * Real.sqrt B := by
    dsimp only [t]
    have hAne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.2 hApos).ne'
    calc Real.sqrt (B / A) * A = Real.sqrt B / Real.sqrt A * (Real.sqrt A * Real.sqrt A) := by
          rw [Real.sqrt_div hB0, Real.mul_self_sqrt hA0]
      _ = Real.sqrt A * Real.sqrt B := by field_simp
  have htB : t⁻¹ * B = Real.sqrt A * Real.sqrt B := by
    dsimp only [t]
    have hBne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hBpos).ne'
    calc (Real.sqrt (B / A))⁻¹ * B =
          Real.sqrt A / Real.sqrt B * (Real.sqrt B * Real.sqrt B) := by
          rw [Real.sqrt_div hB0, inv_div, Real.mul_self_sqrt hB0]
      _ = Real.sqrt A * Real.sqrt B := by field_simp
  rw [htA, htB]; ring

private lemma summable_mode_weight_supercritical {d m r : ℕ} (hm : r ≤ m)
    (hr : d < 2 * (m - r)) (u : UnitAddTorus.PeriodicSobolev d 1 m) :
    let w : (Fin d → ℤ) → ℝ := fun k ↦
      (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) *
        (Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k)) ^ r
    Summable w ∧
    ∑' k, w k ≤
      Real.sqrt (2 * ∑' k : Fin d → ℤ,
        ((1 + UnitAddTorus.periodicFreqSq 1 k) ^ (m - r))⁻¹) * ‖u‖ := by
  intro w
  let a : (Fin d → ℤ) → ℝ := fun k ↦
    Real.sqrt ((1 + UnitAddTorus.periodicFreqSq 1 k) ^ m) *
      (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|)
  let b : (Fin d → ℤ) → ℝ := fun k ↦
    Real.sqrt (((1 + UnitAddTorus.periodicFreqSq 1 k) ^ (m - r))⁻¹)
  have ha0 : ∀ k, 0 ≤ a k := fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hb0 : ∀ k, 0 ≤ b k := fun _ ↦ Real.sqrt_nonneg _
  have ha2_eq : (fun k ↦ a k ^ 2) = fun k ↦
      (1 + UnitAddTorus.periodicFreqSq 1 k) ^ m *
        (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ^ 2 := funext fun k ↦ by
    rw [mul_pow, Real.sq_sqrt (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 m k).le]
  have ha2_le : ∀ k, a k ^ 2 ≤
      2 * (1 ^ d * (1 + UnitAddTorus.periodicFreqSq 1 k) ^ m *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := fun k ↦ by
    have ha2k := congrFun ha2_eq k
    rw [ha2k, one_pow, one_mul]
    have hcs : (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ^ 2 ≤
        2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
      nlinarith [sq_nonneg (|torusCosCoeff u.val k| - |torusSinCoeff u.val k|),
        sq_abs (torusCosCoeff u.val k), sq_abs (torusSinCoeff u.val k)]
    exact (mul_le_mul_of_nonneg_left hcs
      (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 m k).le).trans_eq (by ring)
  have hsum_u := (UnitAddTorus.PeriodicSobolev.hasSum_norm_sq u).mul_left 2
  have ha2 : Summable (fun k ↦ a k ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) ha2_le hsum_u.summable
  have hb2_eq : (fun k ↦ b k ^ 2) = fun k ↦ ((1 + UnitAddTorus.periodicFreqSq 1 k) ^ (m - r))⁻¹ :=
    funext fun k ↦ Real.sq_sqrt (inv_nonneg.2
      (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 (m - r) k).le)
  have hb2 : Summable (fun k ↦ b k ^ 2) := by
    rw [hb2_eq]
    exact PaperLib.UnitAddTorus.summable_inv_one_add_periodicFreqSq_pow hr zero_lt_one
  have hab_eq : (fun k ↦ a k * b k) = w := funext fun k ↦ by
    dsimp only [a, b, w]
    have hpos : 0 < 1 + UnitAddTorus.periodicFreqSq 1 k :=
      UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 1 k |> fun h ↦ by simpa using h
    have hsqrt_pow : ∀ (x : ℝ) (_hx : 0 ≤ x) (n : ℕ),
        Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := fun x hx n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih]
    have hsq : Real.sqrt ((1 + UnitAddTorus.periodicFreqSq 1 k) ^ m) *
        Real.sqrt (((1 + UnitAddTorus.periodicFreqSq 1 k) ^ (m - r))⁻¹) =
        (Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k)) ^ r := by
      have hdiv : (1 + UnitAddTorus.periodicFreqSq 1 k) ^ m /
          (1 + UnitAddTorus.periodicFreqSq 1 k) ^ (m - r) =
          (1 + UnitAddTorus.periodicFreqSq 1 k) ^ r := by
        have hm' : m = r + (m - r) := by omega
        calc (1 + UnitAddTorus.periodicFreqSq 1 k) ^ m /
              (1 + UnitAddTorus.periodicFreqSq 1 k) ^ (m - r)
            = (1 + UnitAddTorus.periodicFreqSq 1 k) ^ (r + (m - r)) /
              (1 + UnitAddTorus.periodicFreqSq 1 k) ^ (m - r) := by rw [← hm']
          _ = (1 + UnitAddTorus.periodicFreqSq 1 k) ^ r := by
              rw [pow_add, mul_div_cancel_right₀ _
                (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 (m - r) k).ne']
      rw [← Real.sqrt_mul (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 m k).le,
        ← div_eq_mul_inv, hdiv, hsqrt_pow _ hpos.le r]
    calc Real.sqrt ((1 + UnitAddTorus.periodicFreqSq 1 k) ^ m) *
          (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) *
          Real.sqrt (((1 + UnitAddTorus.periodicFreqSq 1 k) ^ (m - r))⁻¹)
        = (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) *
          (Real.sqrt ((1 + UnitAddTorus.periodicFreqSq 1 k) ^ m) *
            Real.sqrt (((1 + UnitAddTorus.periodicFreqSq 1 k) ^ (m - r))⁻¹)) := by ring
      _ = _ := by rw [hsq]
  obtain ⟨hsum, hcs⟩ := tsum_cauchy_schwarz_nonneg ha0 hb0 ha2 hb2
  rw [hab_eq] at hsum hcs
  simp_rw [congrFun hb2_eq] at hcs
  refine ⟨hsum, hcs.trans ?_⟩
  have hA_le : ∑' k, a k ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
    have ht := ha2.tsum_le_tsum ha2_le hsum_u.summable
    rwa [hsum_u.tsum_eq] at ht
  have hsqrtA : Real.sqrt (∑' k, a k ^ 2) ≤ Real.sqrt 2 * ‖u‖ := by
    calc Real.sqrt (∑' k, a k ^ 2) ≤ Real.sqrt (2 * ‖u‖ ^ 2) := Real.sqrt_le_sqrt hA_le
      _ = Real.sqrt 2 * Real.sqrt (‖u‖ ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * ‖u‖ := by rw [Real.sqrt_sq (norm_nonneg u)]
  calc Real.sqrt (∑' k, a k ^ 2) *
        Real.sqrt (∑' k, ((1 + UnitAddTorus.periodicFreqSq 1 k) ^ (m - r))⁻¹)
      ≤ (Real.sqrt 2 * ‖u‖) *
        Real.sqrt (∑' k, ((1 + UnitAddTorus.periodicFreqSq 1 k) ^ (m - r))⁻¹) := by gcongr
    _ = (Real.sqrt 2 *
          Real.sqrt (∑' k, ((1 + UnitAddTorus.periodicFreqSq 1 k) ^ (m - r))⁻¹)) * ‖u‖ := by
        ring
    _ = Real.sqrt (2 * ∑' k, ((1 + UnitAddTorus.periodicFreqSq 1 k) ^ (m - r))⁻¹) * ‖u‖ := by
        rw [← Real.sqrt_mul (by norm_num)]

theorem fourierEval_isPeriodicContDiff {d m r : ℕ} (hm : r ≤ m) (hr : d < 2 * (m - r))
    (u : UnitAddTorus.PeriodicSobolev d 1 m) :
    IsPeriodicContDiff (r : WithTop ℕ∞) (fourierEval u) := by
  let f : (Fin d → ℤ) → Euc d → ℝ := fun k x ↦
    torusCosCoeff u.val k * fourierCos k x - torusSinCoeff u.val k * fourierSin k x
  let v_w : (Fin d → ℤ) → ℝ := fun k ↦
    (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) *
      (Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k)) ^ r
  have hv_sum : Summable v_w := (summable_mode_weight_supercritical hm hr u).1
  have hf_cd : ∀ k : Fin d → ℤ, ContDiff ℝ (r : ℕ∞) (f k) := fun k ↦
    ((contDiff_const.mul ((isPeriodicContDiff_fourierCos k).1.of_le
        (WithTop.coe_le_coe.mpr le_top))).sub
      (contDiff_const.mul ((isPeriodicContDiff_fourierSin k).1.of_le
        (WithTop.coe_le_coe.mpr le_top))))
  have hbound : ∀ (j : ℕ) (k : Fin d → ℤ) (x : Euc d),
      (j : ℕ∞) ≤ (r : ℕ∞) → ‖iteratedFDeriv ℝ j (f k) x‖ ≤ v_w k := by
    intro j k x hj
    have hjr : j ≤ r := by exact_mod_cast hj
    have hsqrt1 : 1 ≤ Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k) := by
      rw (occs := .pos [1]) [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (UnitAddTorus.one_le_one_add_periodicFreqSq 1 k)
    refine (norm_iteratedFDeriv_fourierMode k _ _ j x).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hsqrt1 hjr) (by positivity)
  refine ⟨?_, fun x p ↦ ?_⟩
  · change ContDiff ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun x ↦ ∑' k, f k x)
    exact contDiff_tsum (N := (r : ℕ∞)) (v := fun _ ↦ v_w) hf_cd (fun _ _ ↦ hv_sum) hbound
  · dsimp only [fourierEval]
    exact tsum_congr fun k ↦ by
      rw [(isPeriodicContDiff_fourierCos k).2 x p, (isPeriodicContDiff_fourierSin k).2 x p]

theorem exists_norm_iteratedFDeriv_fourierEval_le {d m r : ℕ} (hm : r ≤ m) (hr : d < 2 * (m - r)) :
    ∃ C > 0, ∀ (u : UnitAddTorus.PeriodicSobolev d 1 m) (j : ℕ) (_ : j ≤ r) (x : Euc d),
      ‖iteratedFDeriv ℝ j (fourierEval u) x‖ ≤ C * ‖u‖ := by
  let S_bnd := ∑' k : Fin d → ℤ, ((1 + UnitAddTorus.periodicFreqSq 1 k) ^ (m - r))⁻¹
  let C0 := Real.sqrt (2 * S_bnd)
  have hS_pos : 0 < S_bnd := by
    have hsum := PaperLib.UnitAddTorus.summable_inv_one_add_periodicFreqSq_pow hr zero_lt_one
      (L := 1)
    have h0 := hsum.le_tsum (0 : Fin d → ℤ) fun _ _ ↦
      inv_nonneg.2 (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 (m - r) _).le
    have hp0 : (0 : ℝ) < ((1 + UnitAddTorus.periodicFreqSq (d := d) 1 0) ^ (m - r))⁻¹ := by
      simp
    exact lt_of_lt_of_le hp0 h0
  refine ⟨C0, Real.sqrt_pos.2 (mul_pos two_pos hS_pos), fun u j hj x ↦ ?_⟩
  let f : (Fin d → ℤ) → Euc d → ℝ := fun k y ↦
    torusCosCoeff u.val k * fourierCos k y - torusSinCoeff u.val k * fourierSin k y
  let v_w : (Fin d → ℤ) → ℝ := fun k ↦
    (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) *
      (Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k)) ^ r
  obtain ⟨hv_sum, hts_bnd⟩ := summable_mode_weight_supercritical hm hr u
  have hf_cd : ∀ k : Fin d → ℤ, ContDiff ℝ (r : ℕ∞) (f k) := fun k ↦
    ((contDiff_const.mul ((isPeriodicContDiff_fourierCos k).1.of_le
        (WithTop.coe_le_coe.mpr le_top))).sub
      (contDiff_const.mul ((isPeriodicContDiff_fourierSin k).1.of_le
        (WithTop.coe_le_coe.mpr le_top))))
  have hbound : ∀ (q : ℕ) (k : Fin d → ℤ) (y : Euc d),
      (q : ℕ∞) ≤ (r : ℕ∞) → ‖iteratedFDeriv ℝ q (f k) y‖ ≤ v_w k := by
    intro q k y hqr
    have hqr' : q ≤ r := by exact_mod_cast hqr
    have hsqrt1 : 1 ≤ Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k) := by
      rw (occs := .pos [1]) [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (UnitAddTorus.one_le_one_add_periodicFreqSq 1 k)
    exact (norm_iteratedFDeriv_fourierMode k _ _ q y).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hsqrt1 hqr') (by positivity))
  have htsum_d := iteratedFDeriv_tsum_apply (N := (r : ℕ∞)) (v := fun _ ↦ v_w)
    hf_cd (fun _ _ ↦ hv_sum) hbound (by exact_mod_cast hj) x
  have hnorm_sum : Summable (fun k ↦ ‖iteratedFDeriv ℝ j (f k) x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ hbound j k x (by exact_mod_cast hj)) hv_sum
  change ‖iteratedFDeriv ℝ j (fun y ↦ ∑' k, f k y) x‖ ≤ _
  rw [htsum_d]
  calc ‖∑' k, iteratedFDeriv ℝ j (f k) x‖
      ≤ ∑' k, ‖iteratedFDeriv ℝ j (f k) x‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k, v_w k := hnorm_sum.tsum_le_tsum (fun k ↦ hbound j k x (by exact_mod_cast hj)) hv_sum
    _ ≤ C0 * ‖u‖ := hts_bnd

private lemma tsum_ite_not_mem_eq {ι : Type*} [DecidableEq ι] (T : Finset ι)
    {g : ι → ℝ} (hg : Summable (fun k ↦ ‖g k‖)) :
    Summable (fun k ↦ ‖if k ∉ T then g k else 0‖) ∧
      ∑' k, (if k ∉ T then g k else 0) = (∑' k, g k) - ∑ k ∈ T, g k := by
  have ht2n : Summable fun k ↦ ‖if k ∉ T then g k else 0‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      by_cases hk : k ∈ T
      · simp [hk]
      · simp [hk]) hg
  have ht1 : Summable fun k ↦ if k ∈ T then g k else 0 :=
    summable_of_ne_finset_zero (s := T) fun k hk ↦ by simp [hk]
  have hadd := (ht1.hasSum.add ht2n.of_norm.hasSum).tsum_eq
  have heq : (fun k ↦ (if k ∈ T then g k else 0) + (if k ∉ T then g k else 0)) = g :=
    funext fun k ↦ by split_ifs <;> simp
  have hite : (∑' k, if k ∈ T then g k else 0) = ∑ k ∈ T, g k :=
    (tsum_eq_sum fun k hk ↦ by simp [hk]).trans (Finset.sum_congr rfl fun k hk ↦ by simp [hk])
  rw [heq, hite] at hadd
  exact ⟨ht2n, by linarith⟩

theorem fourierEval_ae_eq {d m : ℕ} (hm : 0 < m) (hr : d < 2 * m)
    (u : UnitAddTorus.PeriodicSobolev d 1 m) :
    fourierEval u =ᵐ[torusMeasure d] toEucFun u.val := by
  let _ := hm
  obtain ⟨hsum_w, _⟩ := summable_mode_weight_supercritical (r := 0) (Nat.zero_le m)
    (by simpa using hr) u
  have hsum_abs : Summable fun k : Fin d → ℤ ↦
      |torusCosCoeff u.val k| + |torusSinCoeff u.val k| := by
    simpa only [pow_zero, mul_one] using hsum_w
  let F_Euc : (Fin d → ℤ) → ℝ := fun k ↦
    |torusCosCoeff u.val k| + |torusSinCoeff u.val k|
  have hF_norm : Summable (fun k ↦ ‖F_Euc k‖) := by
    simpa only [Real.norm_eq_abs] using hsum_abs.norm
  have hfe_cd := fourierEval_isPeriodicContDiff (r := 0) (Nat.zero_le m) (by simpa using hr) u
  have hfe_mem : MemLp (fourierEval u) 2 (torusMeasure d) := (hfe_cd.of_le bot_le).memLp 2
  have hconv_unif : Tendsto (fun S : Finset (Fin d → ℤ) ↦
      eLpNorm (symmTrigSum S u - fourierEval u) 2 (torusMeasure d)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    by_cases hε_top : ε = (⊤ : ℝ≥0∞)
    · refine ⟨∅, fun S _ ↦ hε_top ▸ le_top⟩
    let δ : ℝ := ε.toReal / 2
    have hδ : 0 < δ := half_pos (ENNReal.toReal_pos hε.ne' hε_top)
    have hfin : ∃ S₀ : Finset (Fin d → ℤ), ∀ S ≥ S₀,
        ∑' k : Fin d → ℤ, (if k ∉ S ∪ S.image Neg.neg then F_Euc k else 0) ≤ δ := by
      have hhas := hsum_abs.hasSum
      rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhas
      obtain ⟨S₀, hS₀⟩ := hhas δ hδ
      refine ⟨S₀, fun S hS ↦ ?_⟩
      let T := S ∪ S.image Neg.neg
      have hST : S₀ ⊆ T := hS.trans Finset.subset_union_left
      have hsub := hS₀ T hST
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (by
        have := hsum_abs.sum_le_tsum T fun _ _ ↦ by positivity
        linarith)] at hsub
      rw [(tsum_ite_not_mem_eq T hF_norm).2]
      linarith
    obtain ⟨S₀, hS₀⟩ := hfin
    refine ⟨S₀, fun S hS ↦ ?_⟩
    have hpt : ∀ x : Euc d, ‖symmTrigSum S u x - fourierEval u x‖ ≤ δ := fun x ↦ by
      let T := S ∪ S.image Neg.neg
      let term : (Fin d → ℤ) → ℝ := fun k ↦
        torusCosCoeff u.val k * fourierCos k x - torusSinCoeff u.val k * fourierSin k x
      have hterm_le : ∀ k : Fin d → ℤ, ‖term k‖ ≤ F_Euc k := fun k ↦ by
        dsimp only [term, Real.norm_eq_abs, F_Euc]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        calc |torusCosCoeff u.val k| * |fourierCos k x| +
                |torusSinCoeff u.val k| * |fourierSin k x|
            ≤ |torusCosCoeff u.val k| * 1 + |torusSinCoeff u.val k| * 1 := by
              gcongr
              · exact abs_fourierCos_le_one k x
              · exact abs_fourierSin_le_one k x
          _ = _ := by ring
      have hterm_norm : Summable (fun k ↦ ‖term k‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_abs
      obtain ⟨ht2_norm, hterm_tail⟩ := tsum_ite_not_mem_eq T hterm_norm
      have hsum_part : symmTrigSum S u x - fourierEval u x =
          -∑' k, (if k ∉ T then term k else 0) := by
        rw [hterm_tail, symmTrigSum_apply]
        dsimp only [T, fourierEval, term]
        ring
      rw [hsum_part, norm_neg]
      have hF_tail : Summable fun k ↦ if k ∉ T then F_Euc k else 0 :=
        (tsum_ite_not_mem_eq T hF_norm).1.of_nonneg_of_le
          (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ le_abs_self _)
      calc ‖∑' k, (if k ∉ T then term k else 0)‖
          ≤ ∑' k, ‖if k ∉ T then term k else 0‖ := norm_tsum_le_tsum_norm ht2_norm
        _ ≤ ∑' k, (if k ∉ T then F_Euc k else 0) :=
            ht2_norm.tsum_le_tsum (fun k ↦ by
              by_cases hk : k ∈ T
              · simp [hk]
              · simpa [hk] using hterm_le k) hF_tail
        _ ≤ δ := hS₀ S hS
    have hm_sub : AEStronglyMeasurable (symmTrigSum S u - fourierEval u) (torusMeasure d) :=
      (((symmTrigSum_isPeriodicContDiff S u).of_le bot_le).memLp 2).aestronglyMeasurable.sub
        hfe_mem.aestronglyMeasurable
    have hle : eLpNorm (symmTrigSum S u - fourierEval u) 2 (torusMeasure d) ≤ ENNReal.ofReal δ := by
      refine (eLpNorm_le_of_ae_bound hm_sub (ae_of_all _ hpt)).trans ?_
      simp [measure_univ]
    refine hle.trans ?_
    rw [show ENNReal.ofReal δ = ENNReal.ofReal (ε.toReal / 2) from rfl]
    calc ENNReal.ofReal (ε.toReal / 2) ≤ ENNReal.ofReal ε.toReal :=
          ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
      _ = ε := ENNReal.ofReal_toReal hε_top
  have htend_trig : Tendsto (fun S : Finset (Fin d → ℤ) ↦
      (((symmTrigSum_isPeriodicContDiff S u).of_le bot_le).memLp 2).toLp (symmTrigSum S u))
      atTop (𝓝 (hfe_mem.toLp (fourierEval u))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨S₀, hS₀⟩ := (ENNReal.tendsto_atTop_zero.1 hconv_unif) (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.mpr (by positivity))
    refine ⟨S₀, fun S hS ↦ ?_⟩
    let a := (((symmTrigSum_isPeriodicContDiff S u).of_le bot_le).memLp 2).toLp (symmTrigSum S u)
    let b := hfe_mem.toLp (fourierEval u)
    rw [dist_eq_norm, Lp.norm_def]
    have hcongr : eLpNorm (a - b) 2 (torusMeasure d) =
        eLpNorm (symmTrigSum S u - fourierEval u) 2 (torusMeasure d) := by
      refine eLpNorm_congr_ae ?_
      have h1 := (((symmTrigSum_isPeriodicContDiff S u).of_le bot_le).memLp 2).coeFn_toLp
      have h2 := hfe_mem.coeFn_toLp
      filter_upwards [Lp.coeFn_sub a b, h1, h2] with x hx hx1 hx2
      rw [hx, Pi.sub_apply, hx1, hx2]; rfl
    rw [hcongr]
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (hS₀ S hS)
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1.trans_lt (half_lt_self hε)
  have htend_euc : Tendsto (fun S : Finset (Fin d → ℤ) ↦
      (torusL2Equiv d).symm (UnitAddTorus.PeriodicSobolev.freqTrunc S u).val)
      atTop (𝓝 ((torusL2Equiv d).symm u.val)) := by
    simp_rw [← UnitAddTorus.PeriodicSobolev.toL2_apply]
    exact (torusL2Equiv d).symm.continuous.continuousAt.tendsto.comp <|
      UnitAddTorus.PeriodicSobolev.toL2.continuous.continuousAt.tendsto.comp
        (UnitAddTorus.PeriodicSobolev.tendsto_freqTrunc u)
  have heq_seq : ∀ S : Finset (Fin d → ℤ),
      (((symmTrigSum_isPeriodicContDiff S u).of_le bot_le).memLp 2).toLp (symmTrigSum S u) =
      (torusL2Equiv d).symm (UnitAddTorus.PeriodicSobolev.freqTrunc S u).val := fun S ↦
    (toLp_congr_ae (((symmTrigSum_isPeriodicContDiff S u).of_le bot_le).memLp 2)
      (memLp_toEucFun _) (symmTrigSum_ae_eq_freqTrunc S u).symm).trans (toLp_toEucFun _)
  have heq_lim := tendsto_nhds_unique (htend_trig.congr heq_seq) htend_euc
  have hae1 := hfe_mem.coeFn_toLp
  have hae2 := (memLp_toEucFun u.val).coeFn_toLp
  rw [toLp_toEucFun, ← heq_lim] at hae2
  exact hae1.symm.trans hae2

theorem partialDeriv_fourierEval {d m r : ℕ} (hm : r + 1 ≤ m) (hr : d < 2 * (m - (r + 1)))
    (u : UnitAddTorus.PeriodicSobolev d 1 m) (i : Fin d) :
    partialDeriv i (fourierEval u) =
      fourierEval (UnitAddTorus.periodicPartialL d 1 (m - 1) i
        (u.toLower (by omega))) := by
  funext x
  let f : (Fin d → ℤ) → Euc d → ℝ := fun k y ↦
    torusCosCoeff u.val k * fourierCos k y - torusSinCoeff u.val k * fourierSin k y
  let v_w : (Fin d → ℤ) → ℝ := fun k ↦
    (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) *
      (Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k)) ^ (r + 1)
  have hv_sum : Summable v_w := (summable_mode_weight_supercritical hm hr u).1
  have hf_cd : ∀ k : Fin d → ℤ, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (f k) := fun k ↦
    ((contDiff_const.mul ((isPeriodicContDiff_fourierCos k).1.of_le
        (WithTop.coe_le_coe.mpr le_top))).sub
      (contDiff_const.mul ((isPeriodicContDiff_fourierSin k).1.of_le
        (WithTop.coe_le_coe.mpr le_top))))
  have hbound : ∀ (q : ℕ) (k : Fin d → ℤ) (y : Euc d),
      (q : ℕ∞) ≤ ((r + 1 : ℕ) : ℕ∞) → ‖iteratedFDeriv ℝ q (f k) y‖ ≤ v_w k := by
    intro q k y hqr
    have hqr' : q ≤ r + 1 := by exact_mod_cast hqr
    have hsqrt1 : 1 ≤ Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k) := by
      rw (occs := .pos [1]) [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (UnitAddTorus.one_le_one_add_periodicFreqSq 1 k)
    exact (norm_iteratedFDeriv_fourierMode k _ _ q y).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hsqrt1 hqr') (by positivity))
  have htsum1 := iteratedFDeriv_tsum_apply (N := ((r + 1 : ℕ) : ℕ∞)) (v := fun _ ↦ v_w)
    hf_cd (fun _ _ ↦ hv_sum) hbound (k := 1) (by exact_mod_cast (by omega : 1 ≤ r + 1)) x
  have hfderiv_sum : Summable (fun k : Fin d → ℤ ↦ fderiv ℝ (f k) x) := by
    refine Summable.of_norm_bounded (g := v_w) hv_sum fun k ↦ ?_
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := f k) (x := x)]
    exact hbound 1 k x (by exact_mod_cast (by omega : 1 ≤ r + 1))
  have hfd_apply : ∀ w : Euc d, fderiv ℝ (fourierEval u) x w = ∑' k, fderiv ℝ (f k) x w := by
    intro w
    have h1 := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ Euc d) ℝ ↦
      M (fun _ : Fin 1 ↦ w)) htsum1
    rw [iteratedFDeriv_one_apply] at h1
    have hts_apply : (∑' k, iteratedFDeriv ℝ 1 (f k) x) (fun _ ↦ w) =
        ∑' k, (iteratedFDeriv ℝ 1 (f k) x) (fun _ ↦ w) := by
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ Euc d) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Euc d) ℝ (fun _ ↦ w)
      have hsumm : Summable (fun k ↦ iteratedFDeriv ℝ 1 (f k) x) :=
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun k ↦ hbound 1 k x (by exact_mod_cast (by omega : 1 ≤ r + 1))) hv_sum).of_norm
      change ev (∑' k, iteratedFDeriv ℝ 1 (f k) x) = ∑' k, ev (iteratedFDeriv ℝ 1 (f k) x)
      exact ev.map_tsum hsumm
    rw [hts_apply] at h1
    simp only [iteratedFDeriv_one_apply] at h1
    exact h1
  rw [partialDeriv_apply, hfd_apply]
  dsimp only [fourierEval]
  refine tsum_congr fun k ↦ ?_
  have hdc : DifferentiableAt ℝ (fourierCos k) x :=
    (isPeriodicContDiff_fourierCos k).1.differentiable (by simp) x
  have hds : DifferentiableAt ℝ (fourierSin k) x :=
    (isPeriodicContDiff_fourierSin k).1.differentiable (by simp) x
  have hterm : fderiv ℝ (f k) x =
      torusCosCoeff u.val k • fderiv ℝ (fourierCos k) x -
        torusSinCoeff u.val k • fderiv ℝ (fourierSin k) x := by
    rw [show f k = fun y ↦ torusCosCoeff u.val k * fourierCos k y -
        torusSinCoeff u.val k * fourierSin k y from rfl]
    exact ((hdc.hasFDerivAt.const_mul _).sub (hds.hasFDerivAt.const_mul _)).fderiv
  rw [hterm, sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← partialDeriv_apply, ← partialDeriv_apply, partialDeriv_fourierCos, partialDeriv_fourierSin,
    UnitAddTorus.torusCosCoeff_periodicPartialL, UnitAddTorus.torusSinCoeff_periodicPartialL,
    div_one, UnitAddTorus.PeriodicSobolev.val_toLower]
  ring

theorem laplacian_fourierEval {d m r : ℕ} (hm : r + 2 ≤ m) (hr : d < 2 * (m - (r + 2)))
    (u : UnitAddTorus.PeriodicSobolev d 1 m) :
    Δ (fourierEval u) =
      fourierEval (UnitAddTorus.periodicLaplacianL d 1 (m - 2)
        (u.toLower (by omega))) := by
  funext x
  have hu2 := fourierEval_isPeriodicContDiff (by omega : 2 ≤ m) (by omega : d < 2 * (m - 2)) u
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (hu2.1.contDiffAt)]
  have hterm : ∀ i : Fin d, partialDeriv i (partialDeriv i (fourierEval u)) x =
      fourierEval (UnitAddTorus.periodicSecondPartialL d 1 (m - 2) i i
        (u.toLower (by omega))) x := fun i ↦ by
    have hpd1 := partialDeriv_fourierEval (by omega : (r + 1) + 1 ≤ m)
      (by omega : d < 2 * (m - ((r + 1) + 1))) u i
    rw [hpd1]
    have hpd2 := partialDeriv_fourierEval (r := r) (m := m - 1)
      (by omega : r + 1 ≤ m - 1) (by omega : d < 2 * ((m - 1) - (r + 1)))
      (UnitAddTorus.periodicPartialL d 1 (m - 1) i
        (u.toLower (by omega))) i
    rw [hpd2]
    have hEqVal : (UnitAddTorus.periodicPartialL d 1 ((m - 1) - 1) i
        ((UnitAddTorus.periodicPartialL d 1 (m - 1) i (u.toLower (by omega))).toLower
          (by omega))).val =
        (UnitAddTorus.periodicSecondPartialL d 1 (m - 2) i i
          (u.toLower (by omega))).val := by
      refine UnitAddTorus.eq_of_torusCoeff_eq_periodic zero_lt_one (fun ξ ↦ ?_) (fun ξ ↦ ?_)
      · simp only [UnitAddTorus.periodicSecondPartialL_def, ContinuousLinearMap.comp_apply,
          UnitAddTorus.torusCosCoeff_periodicPartialL, UnitAddTorus.torusSinCoeff_periodicPartialL,
          UnitAddTorus.PeriodicSobolev.val_toLower]
      · simp only [UnitAddTorus.periodicSecondPartialL_def, ContinuousLinearMap.comp_apply,
          UnitAddTorus.torusCosCoeff_periodicPartialL, UnitAddTorus.torusSinCoeff_periodicPartialL,
          UnitAddTorus.PeriodicSobolev.val_toLower]
    dsimp only [fourierEval]
    simp_rw [hEqVal]
  simp_rw [hterm]
  have hsum_f : ∀ i : Fin d, Summable fun k : Fin d → ℤ ↦
      torusCosCoeff (UnitAddTorus.periodicSecondPartialL d 1 (m - 2) i i
          (u.toLower (by omega))).val k * fourierCos k x -
        torusSinCoeff (UnitAddTorus.periodicSecondPartialL d 1 (m - 2) i i
          (u.toLower (by omega))).val k * fourierSin k x := fun i ↦ by
    have hs := (summable_mode_weight_supercritical (r := r) (m := m - 2) (by omega)
      (by omega : d < 2 * ((m - 2) - r))
      (UnitAddTorus.periodicSecondPartialL d 1 (m - 2) i i
        (u.toLower (by omega)))).1
    refine hs.of_norm_bounded fun k ↦ ?_
    simp only [Real.norm_eq_abs]
    have hpow1 : 1 ≤ (Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k)) ^ r := by
      refine one_le_pow₀ ?_
      rw (occs := .pos [1]) [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (UnitAddTorus.one_le_one_add_periodicFreqSq 1 k)
    calc |torusCosCoeff _ k * fourierCos k x - torusSinCoeff _ k * fourierSin k x|
        ≤ |torusCosCoeff _ k * fourierCos k x| + |torusSinCoeff _ k * fourierSin k x| :=
          abs_sub _ _
      _ ≤ |torusCosCoeff _ k| * 1 + |torusSinCoeff _ k| * 1 := by
          rw [abs_mul, abs_mul]; gcongr
          · exact abs_fourierCos_le_one k x
          · exact abs_fourierSin_le_one k x
      _ ≤ (|torusCosCoeff _ k| + |torusSinCoeff _ k|) *
            (Real.sqrt (1 + UnitAddTorus.periodicFreqSq 1 k)) ^ r := by
          simpa using le_mul_of_one_le_right (by positivity) hpow1
  have hsum_comm : ∀ s : Finset (Fin d),
      (∑ i ∈ s, ∑' k : Fin d → ℤ,
        (torusCosCoeff (UnitAddTorus.periodicSecondPartialL d 1 (m - 2) i i
            (u.toLower (by omega))).val k * fourierCos k x -
          torusSinCoeff (UnitAddTorus.periodicSecondPartialL d 1 (m - 2) i i
            (u.toLower (by omega))).val k * fourierSin k x)) =
      ∑' k : Fin d → ℤ, ∑ i ∈ s,
        (torusCosCoeff (UnitAddTorus.periodicSecondPartialL d 1 (m - 2) i i
            (u.toLower (by omega))).val k * fourierCos k x -
          torusSinCoeff (UnitAddTorus.periodicSecondPartialL d 1 (m - 2) i i
            (u.toLower (by omega))).val k * fourierSin k x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [tsum_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      have hss : Summable fun k : Fin d → ℤ ↦ ∑ i ∈ s,
          (torusCosCoeff (UnitAddTorus.periodicSecondPartialL d 1 (m - 2) i i
              (u.toLower (by omega))).val k * fourierCos k x -
            torusSinCoeff (UnitAddTorus.periodicSecondPartialL d 1 (m - 2) i i
              (u.toLower (by omega))).val k * fourierSin k x) :=
        summable_sum fun i _ ↦ hsum_f i
      rw [← (hsum_f a).tsum_add hss]
      refine tsum_congr fun k ↦ ?_
      rw [Finset.sum_insert ha]
  dsimp only [fourierEval]
  rw [hsum_comm Finset.univ, ← UnitAddTorus.sum_periodicSecondPartialL_eq_periodicLaplacianL]
  refine tsum_congr fun k ↦ ?_
  have hcos : ∀ (s : Finset (Fin d))
      (f : Fin d → UnitAddTorus.PeriodicSobolev d 1 (m - 2)),
      torusCosCoeff (∑ i ∈ s, f i).val k = ∑ i ∈ s, torusCosCoeff (f i).val k := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [UnitAddTorus.PeriodicSobolev.val_zero,
        UnitAddTorus.torusCosCoeff_zero_periodic zero_lt_one]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, UnitAddTorus.PeriodicSobolev.val_add,
        UnitAddTorus.torusCosCoeff_add_periodic zero_lt_one, ih, Finset.sum_insert ha]
  have hsin : ∀ (s : Finset (Fin d))
      (f : Fin d → UnitAddTorus.PeriodicSobolev d 1 (m - 2)),
      torusSinCoeff (∑ i ∈ s, f i).val k = ∑ i ∈ s, torusSinCoeff (f i).val k := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [UnitAddTorus.PeriodicSobolev.val_zero,
        UnitAddTorus.torusSinCoeff_zero_periodic zero_lt_one]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, UnitAddTorus.PeriodicSobolev.val_add,
        UnitAddTorus.torusSinCoeff_add_periodic zero_lt_one, ih, Finset.sum_insert ha]
  rw [hcos, hsin, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]

theorem isPeriodicContDiff_top_of_forall_memPeriodicSobolev {d : ℕ} {u : Euc d → ℝ}
    (hu0 : MemLp u 2 (torusMeasure d))
    (hall : ∀ m : ℕ, UnitAddTorus.MemPeriodicSobolev 1 m (torusL2Equiv d (hu0.toLp u))) :
    ∃ uSmooth : Euc d → ℝ, IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) uSmooth ∧
      uSmooth =ᵐ[torusMeasure d] u := by
  let m0 := d + 1
  have hm0 : 0 < m0 := Nat.succ_pos d
  let uM0 : UnitAddTorus.PeriodicSobolev d 1 m0 := ⟨torusL2Equiv d (hu0.toLp u), hall m0⟩
  let uSmooth := fourierEval uM0
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) uSmooth := by
    rw [contDiff_infty]
    intro r
    let mr := r + d + 1
    let uMr : UnitAddTorus.PeriodicSobolev d 1 mr := ⟨torusL2Equiv d (hu0.toLp u), hall mr⟩
    have heval : uSmooth = fourierEval uMr := rfl
    rw [heval]
    exact (fourierEval_isPeriodicContDiff (by omega : r ≤ mr)
      (by omega : d < 2 * (mr - r)) uMr).1
  have hper : IsUnitPeriodic uSmooth :=
    (fourierEval_isPeriodicContDiff (by norm_num : 0 ≤ m0) (by omega : d < 2 * (m0 - 0)) uM0).2
  refine ⟨uSmooth, ⟨hsm, hper⟩, ?_⟩
  have hae := fourierEval_ae_eq hm0 (by omega : d < 2 * m0) uM0
  exact hae.trans (toEucFun_torusL2Equiv_ae hu0)

end SupercriticalSmoothEmbedding

end Papers.arxiv_2604_00681
