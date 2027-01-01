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

public import Papers.arxiv_2604_00681.QuadraticExistence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Smoothness Bootstrap for Regularized Quadratic MFG Solutions (`Section 5`)

This module upgrades the positive `H^{2k}(𝕋^d) × H^{2k}(𝕋^d)` regularized solution
`(m_H, u_H)` from `QuadraticExistence.exists_regularized_H2k_sol` to a genuine
classical `C^∞_per(𝕋^d; ℝ⁺) × C^∞_per(𝕋^d)` solution `IsRegularizedClassicalSol P k σ β m u`
of the regularized system `\eqref{Rmfg}` from:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

## Main declarations

* `isPer_rhs1Log`, `isPer_rhs2Log`: finite-order `C^t_per` closure of the untruncated
  logarithmic/penalty right-hand sides on `C^{t+2}_per` positive inputs.
* `exists_regularized_classical_sol`: for `d + 4 < 4 * k`, `σ ∈ (0, 1)`, `q > d`, and any
  admissible penalty `β`, there exists `(m, u) ∈ C^∞_per(𝕋^d; ℝ⁺) × C^∞_per(𝕋^d)`
  satisfying `IsRegularizedClassicalSol P k σ β m u`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Finite-Order `C^t_per` Closure of `rhs1Log` and `rhs2Log` -/

section BootstrapRegularityHelpers

private lemma isPer_grad_of_succ {d t : ℕ} {f : Euc d → ℝ}
    (hf : IsPeriodicContDiff ((t + 1 : ℕ) : WithTop ℕ∞) f) :
    IsPeriodicContDiff (t : WithTop ℕ∞) (gradient f) := by
  have hf' : IsPeriodicContDiff ((t : WithTop ℕ∞) + 1) f := by
    simpa only [Nat.cast_add, Nat.cast_one] using hf
  exact hf'.gradient_periodic

private lemma isPer_spatialDiv_of_succ {d t : ℕ} {g : Euc d → Euc d}
    (hg : IsPeriodicContDiff ((t + 1 : ℕ) : WithTop ℕ∞) g) :
    IsPeriodicContDiff (t : WithTop ℕ∞) (spatialDiv g) := by
  have hg' : IsPeriodicContDiff ((t : WithTop ℕ∞) + 1) g := by
    simpa only [Nat.cast_add, Nat.cast_one] using hg
  exact hg'.spatialDiv_periodic

private lemma isPer_smul_vec_of_coe {d t : ℕ} {c : Euc d → ℝ} {g : Euc d → Euc d}
    (hc : IsPeriodicContDiff (t : WithTop ℕ∞) c)
    (hg : IsPeriodicContDiff (t : WithTop ℕ∞) g) :
    IsPeriodicContDiff (t : WithTop ℕ∞) (fun y ↦ c y • g y) :=
  ⟨hc.1.smul hg.1, hc.2.comp₂ hg.2 (· • ·)⟩

private lemma isPer_normSq_grad_of_coe {d t : ℕ} {u : Euc d → ℝ}
    (hu : IsPeriodicContDiff ((t + 1 : ℕ) : WithTop ℕ∞) u) :
    IsPeriodicContDiff (t : WithTop ℕ∞) (fun x ↦ ‖∇ u x‖ ^ 2) := by
  have hgrad := isPer_grad_of_succ hu
  have hfun : (fun x ↦ ‖∇ u x‖ ^ 2) = fun x ↦ ⟪∇ u x, ∇ u x⟫_ℝ :=
    funext fun x ↦ (real_inner_self_eq_norm_sq (∇ u x)).symm
  rw [hfun]
  exact hgrad.inner hgrad

private lemma isPer_comp_beta_of_pos {d t : ℕ} {σ q : ℝ} {β : ℝ → ℝ}
    (hβ : IsAdmissiblePenalty σ q β) {m : Euc d → ℝ}
    (hm : IsPeriodicContDiff (t : WithTop ℕ∞) m) (hm_pos : ∀ x : Euc d, 0 < m x) :
    IsPeriodicContDiff (t : WithTop ℕ∞) (fun x ↦ β (m x)) :=
  ⟨(hβ.1.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiff hm.1 hm_pos,
    fun x k ↦ congrArg β (hm.2 x k)⟩

private lemma isPer_comp_log_of_pos {d t : ℕ} {m : Euc d → ℝ}
    (hm : IsPeriodicContDiff (t : WithTop ℕ∞) m) (hm_pos : ∀ x : Euc d, 0 < m x) :
    IsPeriodicContDiff (t : WithTop ℕ∞) (fun x ↦ Real.log (m x)) :=
  ⟨hm.1.log fun x ↦ (hm_pos x).ne', fun x k ↦ congrArg Real.log (hm.2 x k)⟩

/-- If `m, u ∈ C^{t+2}_per` and `m > 0` pointwise, then `rhs1Log P β m u ∈ C^t_per`. -/
theorem isPer_rhs1Log {d t : ℕ} (P : LogQuadraticProblem d) {σ q : ℝ} {β : ℝ → ℝ}
    (hβ : IsAdmissiblePenalty σ q β) {m u : Euc d → ℝ}
    (hm : IsPeriodicContDiff ((t + 2 : ℕ) : WithTop ℕ∞) m)
    (hu : IsPeriodicContDiff ((t + 2 : ℕ) : WithTop ℕ∞) u)
    (hm_pos : ∀ x : Euc d, 0 < m x) :
    IsPeriodicContDiff (t : WithTop ℕ∞) (rhs1Log P β m u) := by
  have hu_t : IsPeriodicContDiff (t : WithTop ℕ∞) u :=
    hu.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast (by omega : t ≤ t + 2)))
  have hu_t1 : IsPeriodicContDiff ((t + 1 : ℕ) : WithTop ℕ∞) u :=
    hu.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast (by omega : t + 1 ≤ t + 2)))
  have hm_t : IsPeriodicContDiff (t : WithTop ℕ∞) m :=
    hm.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast (by omega : t ≤ t + 2)))
  have hgrad_u_t1 : IsPeriodicContDiff ((t + 1 : ℕ) : WithTop ℕ∞) (gradient u) :=
    isPer_grad_of_succ hu
  have hgrad_u_t : IsPeriodicContDiff (t : WithTop ℕ∞) (gradient u) :=
    isPer_grad_of_succ hu_t1
  have ha_t1 : IsPeriodicContDiff ((t + 1 : ℕ) : WithTop ℕ∞) P.a := isPer_coe (t + 1) P.ha
  have hdiv : IsPeriodicContDiff (t : WithTop ℕ∞) (spatialDiv (fun y ↦ P.a y • ∇ u y)) :=
    isPer_spatialDiv_of_succ (isPer_smul_vec_of_coe ha_t1 hgrad_u_t1)
  have hbu : IsPeriodicContDiff (t : WithTop ℕ∞) (fun x ↦ ⟪P.b x, ∇ u x⟫_ℝ) :=
    (isPer_coe t P.hb).inner hgrad_u_t
  have hns : IsPeriodicContDiff (t : WithTop ℕ∞) (fun x ↦ ‖∇ u x‖ ^ 2 / 2) := by
    have hsq := isPer_normSq_grad_of_coe hu_t1
    exact ⟨hsq.1.div_const 2, fun x k ↦ congrArg (· / 2) (hsq.2 x k)⟩
  have hbeta := isPer_comp_beta_of_pos hβ hm_t hm_pos
  have hlog := isPer_comp_log_of_pos hm_t hm_pos
  exact ((((((hu_t.sub hdiv).add hbu).add hns).add (isPer_coe t P.hV)).sub hbeta).sub hlog)

/-- If `m, u ∈ C^{t+2}_per`, then `rhs2Log P m u ∈ C^t_per`. -/
theorem isPer_rhs2Log {d t : ℕ} (P : LogQuadraticProblem d) {m u : Euc d → ℝ}
    (hm : IsPeriodicContDiff ((t + 2 : ℕ) : WithTop ℕ∞) m)
    (hu : IsPeriodicContDiff ((t + 2 : ℕ) : WithTop ℕ∞) u) :
    IsPeriodicContDiff (t : WithTop ℕ∞) (rhs2Log P m u) := by
  have hm_t : IsPeriodicContDiff (t : WithTop ℕ∞) m :=
    hm.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast (by omega : t ≤ t + 2)))
  have hm_t1 : IsPeriodicContDiff ((t + 1 : ℕ) : WithTop ℕ∞) m :=
    hm.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast (by omega : t + 1 ≤ t + 2)))
  have hgrad_m_t1 : IsPeriodicContDiff ((t + 1 : ℕ) : WithTop ℕ∞) (gradient m) :=
    isPer_grad_of_succ hm
  have hgrad_u_t1 : IsPeriodicContDiff ((t + 1 : ℕ) : WithTop ℕ∞) (gradient u) :=
    isPer_grad_of_succ hu
  have ha_t1 : IsPeriodicContDiff ((t + 1 : ℕ) : WithTop ℕ∞) P.a := isPer_coe (t + 1) P.ha
  have hb_t1 : IsPeriodicContDiff ((t + 1 : ℕ) : WithTop ℕ∞) P.b := isPer_coe (t + 1) P.hb
  have hc1 : IsPeriodicContDiff (t : WithTop ℕ∞) (fun _ : Euc d ↦ (1 : ℝ)) :=
    isPer_coe t ⟨contDiff_const, IsUnitPeriodic.const 1⟩
  have hd1 : IsPeriodicContDiff (t : WithTop ℕ∞) (spatialDiv (fun y ↦ P.a y • ∇ m y)) :=
    isPer_spatialDiv_of_succ (isPer_smul_vec_of_coe ha_t1 hgrad_m_t1)
  have hd2 : IsPeriodicContDiff (t : WithTop ℕ∞) (spatialDiv (fun y ↦ m y • P.b y)) :=
    isPer_spatialDiv_of_succ (isPer_smul_vec_of_coe hm_t1 hb_t1)
  have hd3 : IsPeriodicContDiff (t : WithTop ℕ∞) (spatialDiv (fun y ↦ m y • ∇ u y)) :=
    isPer_spatialDiv_of_succ (isPer_smul_vec_of_coe hm_t1 hgrad_u_t1)
  exact (((hc1.sub hm_t).add hd1).add hd2).add hd3

end BootstrapRegularityHelpers

/-! ### 2. Elliptic Bootstrap and Classical Regularized Existence -/

section BootstrapExistence

private lemma val_eq_of_regResolvent {d m k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    (w_H : UnitAddTorus.PeriodicSobolev d 1 (2 * k))
    (r0 : UnitAddTorus.PeriodicSobolev d 1 0)
    (hw : w_H = regResolventCLM d k hk hσ r0)
    (rt : UnitAddTorus.PeriodicSobolev d 1 m) (hrt : rt.val = r0.val) :
    ((regEllipticCLE d m k hk hσ).symm rt).val = w_H.val := by
  let w_low : UnitAddTorus.PeriodicSobolev d 1 (0 + 4 * k) :=
    (regEllipticCLE d 0 k hk hσ).symm r0
  let w_high : UnitAddTorus.PeriodicSobolev d 1 (m + 4 * k) :=
    (regEllipticCLE d m k hk hσ).symm rt
  let w_mid : UnitAddTorus.PeriodicSobolev d 1 (0 + 4 * k) :=
    w_high.toLower (by omega : 0 + 4 * k ≤ m + 4 * k)
  have hcle_eq : regEllipticCLE d 0 k hk hσ w_mid = r0 := by
    refine UnitAddTorus.PeriodicSobolev.ext ?_
    refine UnitAddTorus.eq_of_torusCoeff_eq_periodic zero_lt_one (fun ξ ↦ ?_) (fun ξ ↦ ?_)
    · rw [torusCosCoeff_regEllipticCLE, show w_mid.val = w_high.val from
          UnitAddTorus.PeriodicSobolev.val_toLower _ _,
        ← torusCosCoeff_regEllipticCLE (m := m) hk hσ w_high ξ]
      dsimp only [w_high]
      rw [ContinuousLinearEquiv.apply_symm_apply, hrt]
    · rw [torusSinCoeff_regEllipticCLE, show w_mid.val = w_high.val from
          UnitAddTorus.PeriodicSobolev.val_toLower _ _,
        ← torusSinCoeff_regEllipticCLE (m := m) hk hσ w_high ξ]
      dsimp only [w_high]
      rw [ContinuousLinearEquiv.apply_symm_apply, hrt]
  have hmid_eq : w_mid = w_low := by
    dsimp only [w_low]
    rw [← hcle_eq, ContinuousLinearEquiv.symm_apply_apply]
  have hlow_val : w_H.val = w_low.val := by
    rw [hw, regResolventCLM_apply, UnitAddTorus.PeriodicSobolev.val_toLower]
  calc w_high.val = w_mid.val := (UnitAddTorus.PeriodicSobolev.val_toLower _ _).symm
    _ = w_low.val := congrArg UnitAddTorus.PeriodicSobolev.val hmid_eq
    _ = w_H.val := hlow_val.symm

private lemma torusL2Equiv_eq_of_fourierEval {d m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (hr₁ : d < 2 * m₁) (hm₂ : 0 < m₂) (hr₂ : d < 2 * m₂)
    (w₁ : UnitAddTorus.PeriodicSobolev d 1 m₁)
    (w₂ : UnitAddTorus.PeriodicSobolev d 1 m₂) (hval : w₁.val = w₂.val) :
    ∀ x : Euc d, fourierEval w₁ x = fourierEval w₂ x := by
  intro x
  refine eq_of_isPeriodicContDiff_ae_eq
    (fourierEval_isPeriodicContDiff (r := 0) hm₁.le (by simpa using hr₁) w₁)
    (fourierEval_isPeriodicContDiff (r := 0) hm₂.le (by simpa using hr₂) w₂) ?_ x
  have h1 := fourierEval_ae_eq hm₁ hr₁ w₁
  have h2 := fourierEval_ae_eq hm₂ hr₂ w₂
  rw [hval] at h1
  exact h1.trans h2.symm

private lemma inner_torusL2Equiv_fun {d : ℕ} {f g : Euc d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) (hg : MemLp g 2 (torusMeasure d)) :
    ⟪torusL2Equiv d (hf.toLp f), torusL2Equiv d (hg.toLp g)⟫_ℝ =
      ∫ x in unitCube d, f x * g x := by
  rw [inner_torusL2Equiv, L2.inner_def]
  calc (∫ a : Euc d, ⟪(hf.toLp f : Euc d → ℝ) a, (hg.toLp g : Euc d → ℝ) a⟫_ℝ
        ∂torusMeasure d)
      = ∫ x : Euc d, f x * g x ∂torusMeasure d := by
          refine integral_congr_ae ?_
          filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2
          rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    _ = ∫ x in unitCube d, f x * g x := by rw [torusMeasure_eq]

private lemma eq_rhs_of_regResolvent {d k : ℕ} (hk1 : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ)
    {w rhs : Euc d → ℝ} (hw_top : IsPeriodicContDiff ∞ w) (hrhs0 : IsPeriodicContDiff 0 rhs)
    (w_4k : UnitAddTorus.PeriodicSobolev d 1 (0 + 4 * k))
    (hw_eq : regEllipticCLE d 0 k hk1 hσ w_4k = toSob0 hrhs0)
    (hw_val : w_4k.val = torusL2Equiv d (((hw_top.of_le bot_le).memLp 2).toLp w)) :
    ∀ x : Euc d, σ * (w x + iterLaplacian (2 * k) w x) = rhs x := by
  intro x
  have hw_il : IsPeriodicContDiff 0 (iterLaplacian (2 * k) w) :=
    (isPer_top_iterLaplacian (2 * k) hw_top).of_le bot_le
  have hsum_cd : IsPeriodicContDiff 0 (fun y ↦ σ * (w y + iterLaplacian (2 * k) w y)) :=
    ((hw_top.of_le bot_le).add hw_il).smul σ
  refine eq_of_isPeriodicContDiff_ae_eq hsum_cd hrhs0 ?_ x
  have hae0 : (fun y ↦ σ * (w y + iterLaplacian (2 * k) w y) - rhs y) =ᵐ[torusMeasure d] 0 := by
    refine ae_eq_zero_of_integral_periodic_contDiff_mul_eq_zero
      ((hsum_cd.sub hrhs0).integrable) fun φ hφ ↦ ?_
    have hφ_2k_cd : IsPeriodicContDiff ((2 * k : ℕ) : WithTop ℕ∞) φ := isPer_coe (2 * k) hφ
    have hφ_0_2k_cd : IsPeriodicContDiff ((0 + 2 * k : ℕ) : WithTop ℕ∞) φ :=
      by simpa only [Nat.zero_add] using hφ_2k_cd
    have hw_0_2k_cd : IsPeriodicContDiff ((0 + 2 * k : ℕ) : WithTop ℕ∞) w :=
      isPer_coe (0 + 2 * k) hw_top
    let φ_2k : UnitAddTorus.PeriodicSobolev d 1 (2 * k) :=
      ⟨torusL2Equiv d (((hφ.of_le bot_le).memLp 2).toLp φ),
        memPeriodicSobolev_of_isPeriodicContDiff (2 * k) hφ_2k_cd⟩
    let w_2k : UnitAddTorus.PeriodicSobolev d 1 (0 + 2 * k) :=
      w_4k.toLower (by omega : 0 + 2 * k ≤ 0 + 4 * k)
    let φ_low : UnitAddTorus.PeriodicSobolev d 1 (0 + 2 * k) :=
      φ_2k.toLower (by omega : 0 + 2 * k ≤ 2 * k)
    have hw_2k_val : w_2k.val = torusL2Equiv d (((hw_0_2k_cd.of_le bot_le).memLp 2).toLp w) := by
      dsimp only [w_2k]
      rw [UnitAddTorus.PeriodicSobolev.val_toLower, hw_val]
    have hφ_low_val : φ_low.val =
        torusL2Equiv d (((hφ_0_2k_cd.of_le bot_le).memLp 2).toLp φ) := by
      dsimp only [φ_low, φ_2k]
      rw [UnitAddTorus.PeriodicSobolev.val_toLower]
    have hw_ilk : IsPeriodicContDiff 0 (iterLaplacian k w) :=
      (isPer_top_iterLaplacian k hw_top).of_le bot_le
    have hφ_ilk : IsPeriodicContDiff 0 (iterLaplacian k φ) :=
      (isPer_top_iterLaplacian k hφ).of_le bot_le
    have hiter_w : (iterPeriodicLaplacianL d 1 0 k w_2k).val =
        torusL2Equiv d ((hw_ilk.memLp 2).toLp (iterLaplacian k w)) := by
      have heq := torusL2Equiv_iterLaplacian (d := d) (m := 0) k hw_0_2k_cd
      have hw_eq_sob : w_2k =
          ⟨torusL2Equiv d (((hw_0_2k_cd.of_le bot_le).memLp 2).toLp w),
            memPeriodicSobolev_of_isPeriodicContDiff (0 + 2 * k) hw_0_2k_cd⟩ :=
        UnitAddTorus.PeriodicSobolev.ext hw_2k_val
      rw [hw_eq_sob]
      exact heq.trans (torusL2Equiv_congr_ae _ _ (EventuallyEq.of_eq rfl))
    have hiter_φ : (iterPeriodicLaplacianL d 1 0 k φ_low).val =
        torusL2Equiv d ((hφ_ilk.memLp 2).toLp (iterLaplacian k φ)) := by
      have heq := torusL2Equiv_iterLaplacian (d := d) (m := 0) k hφ_0_2k_cd
      have hφ_eq_sob : φ_low =
          ⟨torusL2Equiv d (((hφ_0_2k_cd.of_le bot_le).memLp 2).toLp φ),
            memPeriodicSobolev_of_isPeriodicContDiff (0 + 2 * k) hφ_0_2k_cd⟩ :=
        UnitAddTorus.PeriodicSobolev.ext hφ_low_val
      rw [hφ_eq_sob]
      exact heq.trans (torusL2Equiv_congr_ae _ _ (EventuallyEq.of_eq rfl))
    have hin := inner_regEllipticCLE_eq hk1 hσ w_4k φ_2k
    have hlhs : ⟪(regEllipticCLE d 0 k hk1 hσ w_4k).toL2, φ_2k.toL2⟫_ℝ =
        ∫ x in unitCube d, rhs x * φ x := by
      rw [hw_eq, UnitAddTorus.PeriodicSobolev.toL2_apply,
        UnitAddTorus.PeriodicSobolev.toL2_apply, toSob0_val]
      exact inner_torusL2Equiv_fun (hrhs0.memLp 2) ((hφ.of_le bot_le).memLp 2)
    have hrhs1 : ⟪w_4k.toL2, φ_2k.toL2⟫_ℝ = ∫ x in unitCube d, w x * φ x := by
      rw [UnitAddTorus.PeriodicSobolev.toL2_apply, UnitAddTorus.PeriodicSobolev.toL2_apply,
        hw_val]
      exact inner_torusL2Equiv_fun ((hw_top.of_le bot_le).memLp 2) ((hφ.of_le bot_le).memLp 2)
    have hrhs2 :
        ⟪(iterPeriodicLaplacianL d 1 0 k w_2k).toL2,
          (iterPeriodicLaplacianL d 1 0 k φ_low).toL2⟫_ℝ =
        ∫ x in unitCube d, iterLaplacian k w x * iterLaplacian k φ x := by
      rw [UnitAddTorus.PeriodicSobolev.toL2_apply, UnitAddTorus.PeriodicSobolev.toL2_apply,
        hiter_w, hiter_φ]
      exact inner_torusL2Equiv_fun (hw_ilk.memLp 2) (hφ_ilk.memLp 2)
    have hibp : ∫ x in unitCube d, iterLaplacian k w x * iterLaplacian k φ x =
        ∫ x in unitCube d, iterLaplacian (2 * k) w x * φ x := by
      have h1 := integral_mul_iterLaplacian_eq k
        (isPer_coe (2 * k) (isPer_top_iterLaplacian k hw_top)) (isPer_coe (2 * k) hφ)
      rw [← iterLaplacian_add k k w, show k + k = 2 * k by ring] at h1
      exact h1
    have heq_int : ∫ x in unitCube d, σ * (w x + iterLaplacian (2 * k) w x) * φ x =
        ∫ x in unitCube d, rhs x * φ x := by
      have hmul : (fun x ↦ σ * (w x + iterLaplacian (2 * k) w x) * φ x) =
          fun x ↦ σ * (w x * φ x + iterLaplacian (2 * k) w x * φ x) :=
        funext fun y ↦ by ring
      rw [hmul, integral_const_mul_unitCube,
        integral_add_unitCube ((hw_top.of_le bot_le).mul (hφ.of_le bot_le)).integrable
          (hw_il.mul (hφ.of_le bot_le)).integrable,
        ← hrhs1, ← hibp, ← hrhs2, ← hin, hlhs]
    have hsub_fn : (fun x ↦ φ x * (σ * (w x + iterLaplacian (2 * k) w x) - rhs x)) =
        fun x ↦ σ * (w x + iterLaplacian (2 * k) w x) * φ x - rhs x * φ x :=
      funext fun y ↦ by ring
    rw [hsub_fn, integral_sub_unitCube (hsum_cd.mul (hφ.of_le bot_le)).integrable
      (hrhs0.mul (hφ.of_le bot_le)).integrable, heq_int, sub_self]
  filter_upwards [hae0] with y hy
  exact sub_eq_zero.mp hy

/-- Existence of a genuine classical `C^∞_per(𝕋^d; ℝ⁺) × C^∞_per(𝕋^d)` solution `(m, u)` to the
regularized system `\eqref{Rmfg}` for `4 * k > d + 4`, `σ ∈ (0, 1)`, `q > d`, and any admissible
penalty `β`. -/
theorem exists_regularized_classical_sol {d k : ℕ} (hk : d + 4 < 4 * k)
    (P : LogQuadraticProblem d) {σ q : ℝ} (hσ : σ ∈ Ioo 0 1) (hq : (d : ℝ) < q)
    {β : ℝ → ℝ} (hβ : IsAdmissiblePenalty σ q β) :
    ∃ m u : Euc d → ℝ, IsRegularizedClassicalSol P k σ β m u := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨m_H, u_H, ε₀, hε₀, hm_lb, hr1, hr2, hm_eq, hu_eq⟩ :=
    exists_regularized_H2k_sol hk P hσ hq hβ
  set m0 := fourierEval m_H
  set u0 := fourierEval u_H
  have hm0_pos : ∀ x : Euc d, 0 < m0 x := fun x ↦ by linarith [hm_lb x]
  have hall : ∀ t : ℕ,
      UnitAddTorus.MemPeriodicSobolev 1 (2 * k + t) m_H.val ∧
      UnitAddTorus.MemPeriodicSobolev 1 (2 * k + t) u_H.val := by
    intro t
    induction t with
    | zero => exact ⟨m_H.mem, u_H.mem⟩
    | succ t ih =>
      obtain ⟨hm_t, hu_t⟩ := ih
      let m_t : UnitAddTorus.PeriodicSobolev d 1 (2 * k + t) := ⟨m_H.val, hm_t⟩
      let u_t : UnitAddTorus.PeriodicSobolev d 1 (2 * k + t) := ⟨u_H.val, hu_t⟩
      have hm_cd_t : IsPeriodicContDiff ((t + 2 : ℕ) : WithTop ℕ∞) (fourierEval m_t) :=
        fourierEval_isPeriodicContDiff (r := t + 2) (by omega) (by omega) m_t
      have hu_cd_t : IsPeriodicContDiff ((t + 2 : ℕ) : WithTop ℕ∞) (fourierEval u_t) :=
        fourierEval_isPeriodicContDiff (r := t + 2) (by omega) (by omega) u_t
      have hm_fun : fourierEval m_t = m0 :=
        funext (torusL2Equiv_eq_of_fourierEval (by omega) (by omega) (by omega) (by omega)
          m_t m_H rfl)
      have hu_fun : fourierEval u_t = u0 :=
        funext (torusL2Equiv_eq_of_fourierEval (by omega) (by omega) (by omega) (by omega)
          u_t u_H rfl)
      rw [hm_fun] at hm_cd_t
      rw [hu_fun] at hu_cd_t
      have hr1_t : IsPeriodicContDiff (t : WithTop ℕ∞) (rhs1Log P β m0 u0) :=
        isPer_rhs1Log P hβ hm_cd_t hu_cd_t hm0_pos
      have hr2_t : IsPeriodicContDiff (t : WithTop ℕ∞) (rhs2Log P m0 u0) :=
        isPer_rhs2Log P hm_cd_t hu_cd_t
      let r1_t : UnitAddTorus.PeriodicSobolev d 1 t :=
        ⟨torusL2Equiv d (((hr1_t.of_le bot_le).memLp 2).toLp _),
          memPeriodicSobolev_of_isPeriodicContDiff t hr1_t⟩
      let r2_t : UnitAddTorus.PeriodicSobolev d 1 t :=
        ⟨torusL2Equiv d (((hr2_t.of_le bot_le).memLp 2).toLp _),
          memPeriodicSobolev_of_isPeriodicContDiff t hr2_t⟩
      have hr1_val : r1_t.val = (toSob0 hr1).val :=
        torusL2Equiv_congr_ae _ _ (EventuallyEq.of_eq rfl)
      have hr2_val : r2_t.val = (toSob0 hr2).val :=
        torusL2Equiv_congr_ae _ _ (EventuallyEq.of_eq rfl)
      let m_high := (regEllipticCLE d t k hk1 hσ.1).symm r1_t
      let u_high := (regEllipticCLE d t k hk1 hσ.1).symm r2_t
      have hm_high_val : m_high.val = m_H.val :=
        val_eq_of_regResolvent hk1 hσ.1 m_H (toSob0 hr1) hm_eq r1_t hr1_val
      have hu_high_val : u_high.val = u_H.val :=
        val_eq_of_regResolvent hk1 hσ.1 u_H (toSob0 hr2) hu_eq r2_t hr2_val
      have hm_next : UnitAddTorus.MemPeriodicSobolev 1 (2 * k + (t + 1)) m_high.val := by
        have hmem := (m_high.toLower (by omega : 2 * k + (t + 1) ≤ t + 4 * k)).mem
        rwa [UnitAddTorus.PeriodicSobolev.val_toLower] at hmem
      have hu_next : UnitAddTorus.MemPeriodicSobolev 1 (2 * k + (t + 1)) u_high.val := by
        have hmem := (u_high.toLower (by omega : 2 * k + (t + 1) ≤ t + 4 * k)).mem
        rwa [UnitAddTorus.PeriodicSobolev.val_toLower] at hmem
      rw [hm_high_val] at hm_next
      rw [hu_high_val] at hu_next
      exact ⟨hm_next, hu_next⟩
  have hm0_2 := fourierEval_isPeriodicContDiff (r := 0) (by omega : 0 ≤ 2 * k)
    (by omega : d < 2 * (2 * k - 0)) m_H
  have hm0_mem : MemLp m0 2 (torusMeasure d) := hm0_2.memLp 2
  have hu0_2 := fourierEval_isPeriodicContDiff (r := 0) (by omega : 0 ≤ 2 * k)
    (by omega : d < 2 * (2 * k - 0)) u_H
  have hu0_mem : MemLp u0 2 (torusMeasure d) := hu0_2.memLp 2
  have hm_top : IsPeriodicContDiff ∞ m0 := by
    have hall_m : ∀ s : ℕ, UnitAddTorus.MemPeriodicSobolev 1 s
        (torusL2Equiv d (hm0_mem.toLp m0)) := fun s ↦ by
      rw [torusL2Equiv_fourierEval (by omega) (by omega) m_H hm0_mem,
        UnitAddTorus.PeriodicSobolev.toL2_apply]
      let w_s : UnitAddTorus.PeriodicSobolev d 1 (2 * k + s) := ⟨m_H.val, (hall s).1⟩
      have hmem := (w_s.toLower (by omega : s ≤ 2 * k + s)).mem
      rwa [UnitAddTorus.PeriodicSobolev.val_toLower] at hmem
    obtain ⟨mSmooth, hmSmooth, hm_ae⟩ :=
      isPeriodicContDiff_top_of_forall_memPeriodicSobolev hm0_mem hall_m
    have hfun : m0 = mSmooth := funext fun x ↦
      eq_of_isPeriodicContDiff_ae_eq hm0_2 (hmSmooth.of_le bot_le) hm_ae.symm x
    rwa [hfun]
  have hu_top : IsPeriodicContDiff ∞ u0 := by
    have hall_u : ∀ s : ℕ, UnitAddTorus.MemPeriodicSobolev 1 s
        (torusL2Equiv d (hu0_mem.toLp u0)) := fun s ↦ by
      rw [torusL2Equiv_fourierEval (by omega) (by omega) u_H hu0_mem,
        UnitAddTorus.PeriodicSobolev.toL2_apply]
      let w_s : UnitAddTorus.PeriodicSobolev d 1 (2 * k + s) := ⟨u_H.val, (hall s).2⟩
      have hmem := (w_s.toLower (by omega : s ≤ 2 * k + s)).mem
      rwa [UnitAddTorus.PeriodicSobolev.val_toLower] at hmem
    obtain ⟨uSmooth, huSmooth, hu_ae⟩ :=
      isPeriodicContDiff_top_of_forall_memPeriodicSobolev hu0_mem hall_u
    have hfun : u0 = uSmooth := funext fun x ↦
      eq_of_isPeriodicContDiff_ae_eq hu0_2 (huSmooth.of_le bot_le) hu_ae.symm x
    rwa [hfun]
  let m_4k : UnitAddTorus.PeriodicSobolev d 1 (0 + 4 * k) :=
    ⟨torusL2Equiv d (((hm_top.of_le bot_le).memLp 2).toLp m0),
      memPeriodicSobolev_of_isPeriodicContDiff (0 + 4 * k) (isPer_coe (0 + 4 * k) hm_top)⟩
  let u_4k : UnitAddTorus.PeriodicSobolev d 1 (0 + 4 * k) :=
    ⟨torusL2Equiv d (((hu_top.of_le bot_le).memLp 2).toLp u0),
      memPeriodicSobolev_of_isPeriodicContDiff (0 + 4 * k) (isPer_coe (0 + 4 * k) hu_top)⟩
  have hr1_0 : IsPeriodicContDiff 0 (rhs1Log P β m0 u0) := hr1
  have hr2_0 : IsPeriodicContDiff 0 (rhs2Log P m0 u0) := hr2
  have hm_4k_val : m_4k.val = ((regEllipticCLE d 0 k hk1 hσ.1).symm (toSob0 hr1_0)).val := by
    dsimp only [m_4k]
    rw [torusL2Equiv_fourierEval (by omega) (by omega) m_H ((hm_top.of_le bot_le).memLp 2),
      UnitAddTorus.PeriodicSobolev.toL2_apply, hm_eq, regResolventCLM_apply,
      UnitAddTorus.PeriodicSobolev.val_toLower]
    exact congrArg (fun z ↦ ((regEllipticCLE d 0 k hk1 hσ.1).symm z).val)
      (UnitAddTorus.PeriodicSobolev.ext (torusL2Equiv_congr_ae _ _ (EventuallyEq.of_eq rfl)))
  have hu_4k_val : u_4k.val = ((regEllipticCLE d 0 k hk1 hσ.1).symm (toSob0 hr2_0)).val := by
    dsimp only [u_4k]
    rw [torusL2Equiv_fourierEval (by omega) (by omega) u_H ((hu_top.of_le bot_le).memLp 2),
      UnitAddTorus.PeriodicSobolev.toL2_apply, hu_eq, regResolventCLM_apply,
      UnitAddTorus.PeriodicSobolev.val_toLower]
    exact congrArg (fun z ↦ ((regEllipticCLE d 0 k hk1 hσ.1).symm z).val)
      (UnitAddTorus.PeriodicSobolev.ext (torusL2Equiv_congr_ae _ _ (EventuallyEq.of_eq rfl)))
  have hcle1 : regEllipticCLE d 0 k hk1 hσ.1 m_4k = toSob0 hr1_0 := by
    rw [show m_4k = (regEllipticCLE d 0 k hk1 hσ.1).symm (toSob0 hr1_0) from
      UnitAddTorus.PeriodicSobolev.ext hm_4k_val, ContinuousLinearEquiv.apply_symm_apply]
  have hcle2 : regEllipticCLE d 0 k hk1 hσ.1 u_4k = toSob0 hr2_0 := by
    rw [show u_4k = (regEllipticCLE d 0 k hk1 hσ.1).symm (toSob0 hr2_0) from
      UnitAddTorus.PeriodicSobolev.ext hu_4k_val, ContinuousLinearEquiv.apply_symm_apply]
  have hpde1 := eq_rhs_of_regResolvent hk1 hσ.1 hm_top hr1_0 m_4k hcle1 rfl
  have hpde2 := eq_rhs_of_regResolvent hk1 hσ.1 hu_top hr2_0 u_4k hcle2 rfl
  refine ⟨m0, u0, hm_top, hu_top, hm0_pos, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h := hpde1 x
    dsimp only [rhs1Log] at h
    linarith
  · have h := hpde2 x
    dsimp only [rhs2Log] at h
    linarith

end BootstrapExistence

end Papers.arxiv_2604_00681
