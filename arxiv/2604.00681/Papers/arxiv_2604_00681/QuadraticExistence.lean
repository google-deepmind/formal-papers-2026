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

public import Papers.arxiv_2604_00681.QuadraticFixedPoint

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import PaperLib.Analysis.FixedPoint.SchaeferRetraction

/-!
# Regularized `H^{2k}` Existence via Schaefer Fixed-Point Theorem (`Section 5`)

This module proves the existence of uniformly strictly positive `H^{2k}` solutions to the
regularized quadratic logarithmic MFG system `\eqref{Rmfg}` (`\sigma \in (0, 1)`, `4k > d + 4`,
`q > d`) from:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

Combining the compact continuous truncated fixed-point map `TEps` from `QuadraticFixedPoint`
with an `ε`- and `θ`-independent Schaefer energy estimate and a shifted-cube Morrey-Lipschitz
blowup argument forces `m ≥ 2 ε₀ > 0` everywhere, yielding `exists_regularized_H2k_sol`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Uniform `(θ, ε)`-Independent Schaefer & Penalty Estimates -/

section UniformSchaeferAndPenaltyEstimate

private theorem inner_toL2_fourierEval {d m : ℕ} (hm : 0 < m) (hr : d < 2 * m)
    (u v : UnitAddTorus.PeriodicSobolev d 1 m) :
    ⟪u.toL2, v.toL2⟫_ℝ = ∫ x in unitCube d, fourierEval u x * fourierEval v x := by
  have hu := (fourierEval_isPeriodicContDiff hm.le (by omega) u).of_le bot_le
  have hv := (fourierEval_isPeriodicContDiff hm.le (by omega) v).of_le bot_le
  have hu2 := hu.memLp 2
  have hv2 := hv.memLp 2
  rw [← torusL2Equiv_fourierEval hm hr u hu2, ← torusL2Equiv_fourierEval hm hr v hv2,
    inner_torusL2Equiv, L2.inner_def]
  calc (∫ a : Euc d, ⟪(hu2.toLp (fourierEval u) : Euc d → ℝ) a,
        (hv2.toLp (fourierEval v) : Euc d → ℝ) a⟫_ℝ ∂torusMeasure d)
      = ∫ x : Euc d, fourierEval u x * fourierEval v x ∂torusMeasure d := by
          refine integral_congr_ae ?_
          filter_upwards [hu2.coeFn_toLp, hv2.coeFn_toLp] with x hx1 hx2
          rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    _ = ∫ x in unitCube d, fourierEval u x * fourierEval v x := by rw [torusMeasure_eq]

private theorem inner_toSob0_toL2_fourierEval {d m : ℕ} (hm : 0 < m) (hr : d < 2 * m)
    {f : Euc d → ℝ} (hf : IsPeriodicContDiff 0 f) (v : UnitAddTorus.PeriodicSobolev d 1 m) :
    ⟪(toSob0 hf).toL2, v.toL2⟫_ℝ = ∫ x in unitCube d, f x * fourierEval v x := by
  have hv := (fourierEval_isPeriodicContDiff hm.le (by omega) v).of_le bot_le
  have hf2 := hf.memLp 2
  have hv2 := hv.memLp 2
  rw [← torusL2Equiv_fourierEval hm hr v hv2, UnitAddTorus.PeriodicSobolev.toL2_apply,
    toSob0_val, inner_torusL2Equiv, L2.inner_def]
  calc (∫ a : Euc d, ⟪(hf2.toLp f : Euc d → ℝ) a,
        (hv2.toLp (fourierEval v) : Euc d → ℝ) a⟫_ℝ ∂torusMeasure d)
      = ∫ x : Euc d, f x * fourierEval v x ∂torusMeasure d := by
          refine integral_congr_ae ?_
          filter_upwards [hf2.coeFn_toLp, hv2.coeFn_toLp] with x hx1 hx2
          rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    _ = ∫ x in unitCube d, f x * fourierEval v x := by rw [torusMeasure_eq]

private noncomputable def uniformSchaeferEnergyConst {d : ℕ} (P : LogQuadraticProblem d)
    (σ : ℝ) : ℝ :=
  let MV := (isPer_coe 0 P.hV).bounded.choose
  let Mb := (isPer_coe 0 P.hb).bounded.choose
  σ + MV ^ 2 / σ + MV + Mb ^ 2 / 2

private lemma uniformSchaeferEnergyConst_nonneg {d : ℕ} (P : LogQuadraticProblem d)
    {σ : ℝ} (hσ : 0 < σ) : 0 ≤ uniformSchaeferEnergyConst P σ := by
  have hMV0 : 0 ≤ (isPer_coe 0 P.hV).bounded.choose :=
    (isPer_coe 0 P.hV).bounded.choose_spec.1
  dsimp only [uniformSchaeferEnergyConst]
  positivity

private theorem schaefer_energy_bound {d k : ℕ} (hk : d + 4 < 4 * k)
    (P : LogQuadraticProblem d) {σ q : ℝ} (hσ : σ ∈ Ioo 0 1)
    {β : ℝ → ℝ} (hβ : IsAdmissiblePenalty σ q β) {ε : ℝ} (hε : 0 < ε) (h2ε : 2 * ε ≤ 1)
    {w : UnitAddTorus.PeriodicSobolev d 1 (2 * k) ×
      UnitAddTorus.PeriodicSobolev d 1 (2 * k)}
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hfp : w = θ • TEps hk P hσ.1 hβ hε w) :
    (σ / 2) * (‖w.1.toL2‖ ^ 2 +
      ‖(iterPeriodicLaplacianL d 1 0 k (w.1.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^ 2 +
      ‖w.2.toL2‖ ^ 2 +
      ‖(iterPeriodicLaplacianL d 1 0 k (w.2.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^ 2) +
    θ * (1 - σ) * (∫ x in unitCube d, (-β (posFloor ε (fourierEval w.1 x)))) ≤
      uniformSchaeferEnergyConst P σ := by
  have hk1 : 1 ≤ k := by omega
  set m_H := w.1
  set u_H := w.2
  set m := fourierEval m_H
  set u := fourierEval u_H
  have hm2 : IsPeriodicContDiff 2 m :=
    fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) m_H
  have hu2 : IsPeriodicContDiff 2 u :=
    fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) u_H
  have hr1 := isPer_zero_rhs1Eps P hβ hε hm2 hu2
  have hr2 := isPer_zero_rhs2Eps P (ε := ε) hm2 hu2
  have hfp1 : m_H = θ • regResolventCLM d k hk1 hσ.1 (toSob0 hr1) := by
    have h := congrArg Prod.fst hfp
    rw [Prod.smul_fst, TEps_fst hk P hσ.1 hβ hε w] at h
    exact h
  have hfp2 : u_H = θ • regResolventCLM d k hk1 hσ.1 (toSob0 hr2) := by
    have h := congrArg Prod.snd hfp
    rw [Prod.smul_snd, TEps_snd hk P hσ.1 hβ hε w] at h
    exact h
  let m_hat : UnitAddTorus.PeriodicSobolev d 1 (0 + 4 * k) :=
    θ • (regEllipticCLE d 0 k hk1 hσ.1).symm (toSob0 hr1)
  let u_hat : UnitAddTorus.PeriodicSobolev d 1 (0 + 4 * k) :=
    θ • (regEllipticCLE d 0 k hk1 hσ.1).symm (toSob0 hr2)
  have hm_eq_low : m_H = m_hat.toLower (by omega : 2 * k ≤ 0 + 4 * k) := by
    rw [hfp1]; dsimp only [m_hat]; rw [map_smul, regResolventCLM_apply]
  have hu_eq_low : u_H = u_hat.toLower (by omega : 2 * k ≤ 0 + 4 * k) := by
    rw [hfp2]; dsimp only [u_hat]; rw [map_smul, regResolventCLM_apply]
  have hm_hat_L2 : m_hat.toL2 = m_H.toL2 := by
    rw [hm_eq_low, UnitAddTorus.PeriodicSobolev.toL2_toLower]
  have hu_hat_L2 : u_hat.toL2 = u_H.toL2 := by
    rw [hu_eq_low, UnitAddTorus.PeriodicSobolev.toL2_toLower]
  have hm_hat_low : m_hat.toLower (by omega : 0 + 2 * k ≤ 0 + 4 * k) =
      m_H.toLower (by omega : 0 + 2 * k ≤ 2 * k) :=
    UnitAddTorus.PeriodicSobolev.ext (by
      rw [hm_eq_low, UnitAddTorus.PeriodicSobolev.val_toLower,
        UnitAddTorus.PeriodicSobolev.val_toLower, UnitAddTorus.PeriodicSobolev.val_toLower])
  have hu_hat_low : u_hat.toLower (by omega : 0 + 2 * k ≤ 0 + 4 * k) =
      u_H.toLower (by omega : 0 + 2 * k ≤ 2 * k) :=
    UnitAddTorus.PeriodicSobolev.ext (by
      rw [hu_eq_low, UnitAddTorus.PeriodicSobolev.val_toLower,
        UnitAddTorus.PeriodicSobolev.val_toLower, UnitAddTorus.PeriodicSobolev.val_toLower])
  have hin1 := inner_regEllipticCLE_eq hk1 hσ.1 m_hat (m_H - oneSob d (2 * k))
  have hin2 := inner_regEllipticCLE_eq hk1 hσ.1 u_hat u_H
  have hcle1 : regEllipticCLE d 0 k hk1 hσ.1 m_hat = θ • toSob0 hr1 := by
    dsimp only [m_hat]; rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
  have hcle2 : regEllipticCLE d 0 k hk1 hσ.1 u_hat = θ • toSob0 hr2 := by
    dsimp only [u_hat]; rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
  rw [hcle1, hm_hat_L2, hm_hat_low] at hin1
  rw [hcle2, hu_hat_L2, hu_hat_low] at hin2
  have h_one_Dk :
      (iterPeriodicLaplacianL d 1 0 k
        ((m_H - oneSob d (2 * k)).toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2 =
      (iterPeriodicLaplacianL d 1 0 k (m_H.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2 := by
    rw [map_sub, map_sub, map_sub, iterPeriodicLaplacianL_oneSob hk1, sub_zero]
  rw [h_one_Dk, real_inner_self_eq_norm_sq] at hin1
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hin2
  have hL2_m1 : ⟪m_H.toL2, (m_H - oneSob d (2 * k)).toL2⟫_ℝ =
      ‖m_H.toL2‖ ^ 2 - ∫ x in unitCube d, m x := by
    rw [map_sub, inner_sub_right, real_inner_self_eq_norm_sq,
      inner_toL2_fourierEval (by omega) (by omega) m_H (oneSob d (2 * k))]
    congr 1
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
    rw [fourierEval_oneSob (by omega) (by omega), mul_one]
  rw [hL2_m1] at hin1
  have hrhs1_eq : ⟪(θ • toSob0 hr1).toL2, (m_H - oneSob d (2 * k)).toL2⟫_ℝ =
      θ * ∫ x in unitCube d, rhs1Eps P β ε m u x * (m x - 1) := by
    rw [map_smul, inner_smul_left, inner_toSob0_toL2_fourierEval (by omega) (by omega) hr1]
    simp only [starRingEnd_apply, star_trivial]
    congr 1
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
    rw [fourierEval_sub (by omega) (by omega), fourierEval_oneSob (by omega) (by omega)]
  have hrhs2_eq : ⟪(θ • toSob0 hr2).toL2, u_H.toL2⟫_ℝ =
      θ * ∫ x in unitCube d, rhs2Eps P ε m u x * u x := by
    rw [map_smul, inner_smul_left, inner_toSob0_toL2_fourierEval (by omega) (by omega) hr2]
    simp only [starRingEnd_apply, star_trivial]; rfl
  rw [hrhs1_eq] at hin1
  rw [hrhs2_eq] at hin2
  have hm1 : IsPeriodicContDiff 1 m := hm2.of_le (by simp)
  have hu1 : IsPeriodicContDiff 1 u := hu2.of_le (by simp)
  have hm_sub1 : IsPeriodicContDiff 1 (fun x ↦ m x - 1) :=
    hm1.sub (isPer_coe 1 ⟨contDiff_const, IsUnitPeriodic.const 1⟩)
  have hgrad_m : IsPeriodicContDiff 1 (gradient m) := isPer_one_grad_fourierEval hk m_H
  have hgrad_u : IsPeriodicContDiff 1 (gradient u) := isPer_one_grad_fourierEval hk u_H
  have ha1 : IsPeriodicContDiff 1 P.a := isPer_coe 1 P.ha
  have hb1 : IsPeriodicContDiff 1 P.b := isPer_coe 1 P.hb
  have ha_gu : IsPeriodicContDiff 1 (fun y ↦ P.a y • ∇ u y) :=
    ⟨ha1.1.smul hgrad_u.1, ha1.2.comp₂ hgrad_u.2 (· • ·)⟩
  have ha_gm : IsPeriodicContDiff 1 (fun y ↦ P.a y • ∇ m y) :=
    ⟨ha1.1.smul hgrad_m.1, ha1.2.comp₂ hgrad_m.2 (· • ·)⟩
  have hmb : IsPeriodicContDiff 1 (fun y ↦ m y • P.b y) :=
    ⟨hm1.1.smul hb1.1, hm1.2.comp₂ hb1.2 (· • ·)⟩
  have hmfl1 : IsPeriodicContDiff 1 (fun y ↦ posFloor ε (m y)) :=
    ⟨(contDiff_posFloor.of_le (by simp)).comp hm1.1,
      fun x k ↦ congrArg (posFloor ε) (hm1.2 x k)⟩
  have hfl_gu : IsPeriodicContDiff 1 (fun y ↦ posFloor ε (m y) • ∇ u y) :=
    ⟨hmfl1.1.smul hgrad_u.1, hmfl1.2.comp₂ hgrad_u.2 (· • ·)⟩
  have hgrad_m_sub : ∀ x, ∇ (fun y ↦ m y - 1) x = ∇ m x := fun x ↦ by
    change (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ (fun y ↦ m y - 1) x) = _
    rw [fderiv_sub_const]; rfl
  have hibp_au : (∫ x in unitCube d, (m x - 1) * spatialDiv (fun y ↦ P.a y • ∇ u y) x) =
      -(∫ x in unitCube d, ⟪∇ m x, P.a x • ∇ u x⟫_ℝ) := by
    rw [integral_mul_spatialDiv_eq_neg hm_sub1 ha_gu]
    simp_rw [hgrad_m_sub]
  have hibp_am : (∫ x in unitCube d, u x * spatialDiv (fun y ↦ P.a y • ∇ m y) x) =
      -(∫ x in unitCube d, ⟪∇ u x, P.a x • ∇ m x⟫_ℝ) :=
    integral_mul_spatialDiv_eq_neg hu1 ha_gm
  have hibp_a_cancel : -(∫ x in unitCube d, (m x - 1) * spatialDiv (fun y ↦ P.a y • ∇ u y) x) +
      (∫ x in unitCube d, u x * spatialDiv (fun y ↦ P.a y • ∇ m y) x) = 0 := by
    rw [hibp_au, hibp_am]
    have heq_in : ∀ x, ⟪∇ m x, P.a x • ∇ u x⟫_ℝ = ⟪∇ u x, P.a x • ∇ m x⟫_ℝ := fun x ↦ by
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
    simp_rw [heq_in]; ring
  have hibp_mb : (∫ x in unitCube d, u x * spatialDiv (fun y ↦ m y • P.b y) x) =
      -(∫ x in unitCube d, m x * ⟪P.b x, ∇ u x⟫_ℝ) := by
    rw [integral_mul_spatialDiv_eq_neg hu1 hmb]
    congr 1
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm]
  have hibp_mDu : (∫ x in unitCube d, u x * spatialDiv (fun y ↦ posFloor ε (m y) • ∇ u y) x) =
      -(∫ x in unitCube d, posFloor ε (m x) * ‖∇ u x‖ ^ 2) := by
    rw [integral_mul_spatialDiv_eq_neg hu1 hfl_gu]
    congr 1
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hm0 := hm2.of_le bot_le
  have hu0 := hu2.of_le bot_le
  have hgrad_u0 := hgrad_u.of_le bot_le
  have hfl0 := hmfl1.of_le bot_le
  have hfl_pos : ∀ x, 0 < posFloor ε (m x) := fun x ↦ hε.trans_le (posFloor_ge hε _)
  have hβfl0 := isPer_zero_beta_pos hβ hfl0 hfl_pos
  have hlogfl0 := isPer_zero_log_pos hfl0 hfl_pos
  have hm_sub0 := hm_sub1.of_le bot_le
  have ha_gu01 : IsPeriodicContDiff (↑(0 + 1 : ℕ)) (fun y ↦ P.a y • ∇ u y) := ha_gu
  have ha_gm01 : IsPeriodicContDiff (↑(0 + 1 : ℕ)) (fun y ↦ P.a y • ∇ m y) := ha_gm
  have hmb01 : IsPeriodicContDiff (↑(0 + 1 : ℕ)) (fun y ↦ m y • P.b y) := hmb
  have hfl_gu01 : IsPeriodicContDiff (↑(0 + 1 : ℕ)) (fun y ↦ posFloor ε (m y) • ∇ u y) :=
    hfl_gu
  simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one] at ha_gu01 ha_gm01 hmb01 hfl_gu01
  have hdiv_au0 : IsPeriodicContDiff 0 (spatialDiv (fun y ↦ P.a y • ∇ u y)) :=
    ha_gu01.spatialDiv_periodic
  have hdiv_am0 : IsPeriodicContDiff 0 (spatialDiv (fun y ↦ P.a y • ∇ m y)) :=
    ha_gm01.spatialDiv_periodic
  have hdiv_mb0 : IsPeriodicContDiff 0 (spatialDiv (fun y ↦ m y • P.b y)) :=
    hmb01.spatialDiv_periodic
  have hdiv_flDu0 : IsPeriodicContDiff 0 (spatialDiv (fun y ↦ posFloor ε (m y) • ∇ u y)) :=
    hfl_gu01.spatialDiv_periodic
  have hbu0 : IsPeriodicContDiff 0 (fun x ↦ ⟪P.b x, ∇ u x⟫_ℝ) :=
    (isPer_coe 0 P.hb).inner hgrad_u0
  have hDu2_0 : IsPeriodicContDiff 0 (fun x ↦ ‖∇ u x‖ ^ 2) :=
    ⟨contDiff_zero.mpr (hgrad_u0.1.continuous.norm.pow 2),
      fun x k ↦ by dsimp only; rw [hgrad_u0.2 x k]⟩
  have h_c1m : IsPeriodicContDiff 0 (fun x ↦ 1 - m x) :=
    (isPer_coe 0 ⟨contDiff_const, IsUnitPeriodic.const 1⟩).sub hm0
  have hi_u_m1 := (hu0.mul hm_sub0).integrable
  have hi_m1_divau := (hm_sub0.mul hdiv_au0).integrable
  have hi_m1_bu := (hm_sub0.mul hbu0).integrable
  have hi_m1_Du2 : Integrable (fun x ↦ (m x - 1) * (‖∇ u x‖ ^ 2 / 2)) (torusMeasure d) := by
    have hns2 : IsPeriodicContDiff 0 (fun x ↦ ‖∇ u x‖ ^ 2 / 2) :=
      ⟨hDu2_0.1.div_const 2, fun x k ↦ congrArg (· / 2) (hDu2_0.2 x k)⟩
    exact (hm_sub0.mul hns2).integrable
  have hi_m1_V := (hm_sub0.mul (isPer_coe 0 P.hV)).integrable
  have hi_m1_β := (hm_sub0.mul hβfl0).integrable
  have hi_m1_log := (hm_sub0.mul hlogfl0).integrable
  have hi_u_1m := (hu0.mul h_c1m).integrable
  have hi_u_divam := (hu0.mul hdiv_am0).integrable
  have hi_u_divmb := (hu0.mul hdiv_mb0).integrable
  have hi_u_divfl := (hu0.mul hdiv_flDu0).integrable
  have hr1_split : (∫ x in unitCube d, rhs1Eps P β ε m u x * (m x - 1)) =
      (∫ x in unitCube d, u x * (m x - 1)) -
      (∫ x in unitCube d, (m x - 1) * spatialDiv (fun y ↦ P.a y • ∇ u y) x) +
      (∫ x in unitCube d, (m x - 1) * ⟪P.b x, ∇ u x⟫_ℝ) +
      (∫ x in unitCube d, (m x - 1) * (‖∇ u x‖ ^ 2 / 2)) +
      (∫ x in unitCube d, (m x - 1) * P.V x) -
      (∫ x in unitCube d, (m x - 1) * β (posFloor ε (m x))) -
      (∫ x in unitCube d, (m x - 1) * Real.log (posFloor ε (m x))) := by
    let f1 : Euc d → ℝ := fun x ↦ u x * (m x - 1)
    let f2 : Euc d → ℝ := fun x ↦ (m x - 1) * spatialDiv (fun y ↦ P.a y • ∇ u y) x
    let f3 : Euc d → ℝ := fun x ↦ (m x - 1) * ⟪P.b x, ∇ u x⟫_ℝ
    let f4 : Euc d → ℝ := fun x ↦ (m x - 1) * (‖∇ u x‖ ^ 2 / 2)
    let f5 : Euc d → ℝ := fun x ↦ (m x - 1) * P.V x
    let f6 : Euc d → ℝ := fun x ↦ (m x - 1) * β (posFloor ε (m x))
    let f7 : Euc d → ℝ := fun x ↦ (m x - 1) * Real.log (posFloor ε (m x))
    have hi12 : Integrable (fun x ↦ f1 x - f2 x) (torusMeasure d) := hi_u_m1.sub hi_m1_divau
    have hi13 : Integrable (fun x ↦ f1 x - f2 x + f3 x) (torusMeasure d) := hi12.add hi_m1_bu
    have hi14 : Integrable (fun x ↦ f1 x - f2 x + f3 x + f4 x) (torusMeasure d) :=
      hi13.add hi_m1_Du2
    have hi15 : Integrable (fun x ↦ f1 x - f2 x + f3 x + f4 x + f5 x) (torusMeasure d) :=
      hi14.add hi_m1_V
    have hi16 : Integrable (fun x ↦ f1 x - f2 x + f3 x + f4 x + f5 x - f6 x) (torusMeasure d) :=
      hi15.sub hi_m1_β
    have hfn : (fun x ↦ rhs1Eps P β ε m u x * (m x - 1)) =
        fun x ↦ f1 x - f2 x + f3 x + f4 x + f5 x - f6 x - f7 x :=
      funext fun x ↦ by dsimp only [f1, f2, f3, f4, f5, f6, f7, rhs1Eps, rhs1Log]; ring
    rw [hfn,
      integral_sub_unitCube hi16 hi_m1_log,
      integral_sub_unitCube hi15 hi_m1_β,
      integral_add_unitCube hi14 hi_m1_V,
      integral_add_unitCube hi13 hi_m1_Du2,
      integral_add_unitCube hi12 hi_m1_bu,
      integral_sub_unitCube hi_u_m1 hi_m1_divau]
  have hr2_split : (∫ x in unitCube d, rhs2Eps P ε m u x * u x) =
      (∫ x in unitCube d, u x * (1 - m x)) +
      (∫ x in unitCube d, u x * spatialDiv (fun y ↦ P.a y • ∇ m y) x) +
      (∫ x in unitCube d, u x * spatialDiv (fun y ↦ m y • P.b y) x) +
      (∫ x in unitCube d, u x * spatialDiv (fun y ↦ posFloor ε (m y) • ∇ u y) x) := by
    let g1 : Euc d → ℝ := fun x ↦ u x * (1 - m x)
    let g2 : Euc d → ℝ := fun x ↦ u x * spatialDiv (fun y ↦ P.a y • ∇ m y) x
    let g3 : Euc d → ℝ := fun x ↦ u x * spatialDiv (fun y ↦ m y • P.b y) x
    let g4 : Euc d → ℝ := fun x ↦ u x * spatialDiv (fun y ↦ posFloor ε (m y) • ∇ u y) x
    have hi12 : Integrable (fun x ↦ g1 x + g2 x) (torusMeasure d) := hi_u_1m.add hi_u_divam
    have hi13 : Integrable (fun x ↦ g1 x + g2 x + g3 x) (torusMeasure d) := hi12.add hi_u_divmb
    have hfn : (fun x ↦ rhs2Eps P ε m u x * u x) = fun x ↦ g1 x + g2 x + g3 x + g4 x :=
      funext fun x ↦ by dsimp only [g1, g2, g3, g4, rhs2Eps]; ring
    rw [hfn,
      integral_add_unitCube hi13 hi_u_divfl,
      integral_add_unitCube hi12 hi_u_divmb,
      integral_add_unitCube hi_u_1m hi_u_divam]
  have hlin_u : (∫ x in unitCube d, u x * (m x - 1)) +
      (∫ x in unitCube d, u x * (1 - m x)) = 0 := by
    rw [← integral_add_unitCube hi_u_m1 hi_u_1m]
    simp_rw [show ∀ x, u x * (m x - 1) + u x * (1 - m x) = 0 from fun _ ↦ by ring]
    exact integral_const_unitCube 0
  have hb_comb : (∫ x in unitCube d, (m x - 1) * ⟪P.b x, ∇ u x⟫_ℝ) +
      (∫ x in unitCube d, u x * spatialDiv (fun y ↦ m y • P.b y) x) =
      -(∫ x in unitCube d, ⟪P.b x, ∇ u x⟫_ℝ) := by
    rw [hibp_mb, ← integral_neg_unitCube,
      ← integral_add_unitCube hi_m1_bu (hm0.mul hbu0).neg.integrable]
    simp_rw [show ∀ x, (m x - 1) * ⟪P.b x, ∇ u x⟫_ℝ + -(m x * ⟪P.b x, ∇ u x⟫_ℝ) =
      -⟪P.b x, ∇ u x⟫_ℝ from fun _ ↦ by ring]
    exact integral_neg_unitCube _
  have hq_comb : (∫ x in unitCube d, (m x - 1) * (‖∇ u x‖ ^ 2 / 2)) +
      (∫ x in unitCube d, u x * spatialDiv (fun y ↦ posFloor ε (m y) • ∇ u y) x) ≤
      -(1 / 2 : ℝ) * (∫ x in unitCube d, ‖∇ u x‖ ^ 2) := by
    rw [hibp_mDu, ← integral_neg_unitCube,
      ← integral_add_unitCube hi_m1_Du2 (hfl0.mul hDu2_0).neg.integrable,
      ← integral_const_mul_unitCube]
    refine setIntegral_mono_unitCube
      (hi_m1_Du2.add (hfl0.mul hDu2_0).neg.integrable)
      (hDu2_0.integrable.const_mul _) fun x _ ↦ ?_
    have hs := quad_floor_sign hε (m x)
    nlinarith only [hs, sq_nonneg ‖∇ u x‖]
  have hβ_comb : -(∫ x in unitCube d, (m x - 1) * β (posFloor ε (m x))) ≤
      (1 - σ) * (∫ x in unitCube d, β (posFloor ε (m x))) := by
    rw [← integral_neg_unitCube, ← integral_const_mul_unitCube]
    refine setIntegral_mono_unitCube hi_m1_β.neg (hβfl0.integrable.const_mul _) fun x _ ↦
      by simpa only [neg_mul] using beta_floor_sign hβ hε (m x)
  have hlog_comb : -(∫ x in unitCube d, (m x - 1) * Real.log (posFloor ε (m x))) ≤ 0 := by
    rw [← integral_neg_unitCube, ← integral_const_unitCube (0 : ℝ)]
    refine setIntegral_mono_unitCube hi_m1_log.neg (integrable_const_unitCube _) fun x _ ↦
      by simpa only [neg_mul] using log_floor_sign hε h2ε (m x)
  have hm_L2_sq : ‖m_H.toL2‖ ^ 2 = ∫ x in unitCube d, m x ^ 2 := by
    have := inner_toL2_fourierEval (by omega) (by omega) m_H m_H
    rw [real_inner_self_eq_norm_sq] at this
    rw [this]
    exact setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ (sq (m x)).symm
  let MV := (isPer_coe 0 P.hV).bounded.choose
  have hMV0 : 0 ≤ MV := (isPer_coe 0 P.hV).bounded.choose_spec.1
  have hMV : ∀ x, ‖P.V x‖ ≤ MV := (isPer_coe 0 P.hV).bounded.choose_spec.2
  let Mb := (isPer_coe 0 P.hb).bounded.choose
  have hMb0 : 0 ≤ Mb := (isPer_coe 0 P.hb).bounded.choose_spec.1
  have hMb : ∀ x, ‖P.b x‖ ≤ Mb := (isPer_coe 0 P.hb).bounded.choose_spec.2
  have hmV_bd : θ * (∫ x in unitCube d, (m x - 1) * P.V x) ≤
      (σ / 4) * ‖m_H.toL2‖ ^ 2 + MV ^ 2 / σ + MV := by
    have hpt : ∀ x : Euc d, θ * ((m x - 1) * P.V x) ≤
        (σ / 4) * m x ^ 2 + MV ^ 2 / σ + MV := fun x ↦ by
      have hmV_x : θ * (m x * P.V x) ≤ |m x| * MV := by
        have h1 : θ * (m x * P.V x) ≤ |θ| * (|m x| * |P.V x|) := by
          calc θ * (m x * P.V x) ≤ |θ * (m x * P.V x)| := le_abs_self _
            _ = |θ| * (|m x| * |P.V x|) := by rw [abs_mul, abs_mul]
        rw [abs_of_nonneg hθ0] at h1
        have h2 : θ * (|m x| * |P.V x|) ≤ 1 * (|m x| * MV) :=
          mul_le_mul hθ1 (mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using hMV x) (abs_nonneg _))
            (by positivity) zero_le_one
        linarith
      have hsq : 0 ≤ (Real.sqrt σ / 2 * |m x| - MV / Real.sqrt σ) ^ 2 := sq_nonneg _
      have ha : (Real.sqrt σ / 2 * |m x|) ^ 2 = (σ / 4) * m x ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hσ.1.le, sq_abs]; ring
      have hb : (MV / Real.sqrt σ) ^ 2 = MV ^ 2 / σ := by
        rw [div_pow, Real.sq_sqrt hσ.1.le]
      have hpr : 2 * (Real.sqrt σ / 2 * |m x| * (MV / Real.sqrt σ)) = |m x| * MV := by
        field_simp [Real.sqrt_ne_zero'.mpr hσ.1]
      have hmV_neg : -(θ * P.V x) ≤ MV := by
        have h1 : -(θ * P.V x) ≤ θ * |P.V x| := by
          calc -(θ * P.V x) ≤ |θ * P.V x| := neg_le_abs _
            _ = θ * |P.V x| := by rw [abs_mul, abs_of_nonneg hθ0]
        have h2 : θ * |P.V x| ≤ 1 * MV :=
          mul_le_mul hθ1 (by simpa [Real.norm_eq_abs] using hMV x) (abs_nonneg _) zero_le_one
        linarith
      nlinarith only [hmV_x, hsq, ha, hb, hpr, hmV_neg]
    have hm_sq_cd : IsPeriodicContDiff 0 (fun x ↦ m x ^ 2) :=
      ⟨hm0.1.pow 2, fun x k ↦ by dsimp only; rw [hm0.2 x k]⟩
    let s1 : Euc d → ℝ := fun x ↦ (σ / 4) * m x ^ 2
    let s2 : Euc d → ℝ := fun _ ↦ MV ^ 2 / σ
    let s3 : Euc d → ℝ := fun _ ↦ MV
    have hi_s1 : Integrable s1 (torusMeasure d) := hm_sq_cd.integrable.const_mul (σ / 4)
    have hi_s2 : Integrable s2 (torusMeasure d) := integrable_const_unitCube _
    have hi_s3 : Integrable s3 (torusMeasure d) := integrable_const_unitCube _
    have hi_s12 : Integrable (fun x ↦ s1 x + s2 x) (torusMeasure d) := hi_s1.add hi_s2
    have hi_s123 : Integrable (fun x ↦ s1 x + s2 x + s3 x) (torusMeasure d) := hi_s12.add hi_s3
    have hpt' : ∀ x ∈ unitCube d, θ * ((m x - 1) * P.V x) ≤ s1 x + s2 x + s3 x :=
      fun x _ ↦ hpt x
    have hmono := setIntegral_mono_unitCube (hi_m1_V.const_mul θ) hi_s123 hpt'
    rw [integral_const_mul_unitCube,
      integral_add_unitCube hi_s12 hi_s3,
      integral_add_unitCube hi_s1 hi_s2] at hmono
    have hs1 : (∫ x in unitCube d, s1 x) = (σ / 4) * ‖m_H.toL2‖ ^ 2 := by
      change (∫ x in unitCube d, (σ / 4) * m x ^ 2) = _
      rw [integral_const_mul_unitCube, ← hm_L2_sq]
    have hs2 : (∫ x in unitCube d, s2 x) = MV ^ 2 / σ := integral_const_unitCube _
    have hs3 : (∫ x in unitCube d, s3 x) = MV := integral_const_unitCube _
    linarith only [hmono, hs1, hs2, hs3]
  have hb_quad : -(∫ x in unitCube d, ⟪P.b x, ∇ u x⟫_ℝ) -
      (1 / 2 : ℝ) * (∫ x in unitCube d, ‖∇ u x‖ ^ 2) ≤ Mb ^ 2 / 2 := by
    let q1 : Euc d → ℝ := fun x ↦ -⟪P.b x, ∇ u x⟫_ℝ
    let q2 : Euc d → ℝ := fun x ↦ -(1 / 2 : ℝ) * ‖∇ u x‖ ^ 2
    have hq1 : Integrable q1 (torusMeasure d) := hbu0.integrable.neg
    have hq2 : Integrable q2 (torusMeasure d) := hDu2_0.integrable.const_mul _
    have hq12 : Integrable (fun x ↦ q1 x + q2 x) (torusMeasure d) := hq1.add hq2
    have hlow : (∫ x in unitCube d, q1 x + q2 x) ≤
        ∫ _ : Euc d in unitCube d, (Mb ^ 2 / 2 : ℝ) := by
      refine setIntegral_mono_unitCube hq12 (integrable_const_unitCube _) fun x _ ↦ ?_
      have hcs : -⟪P.b x, ∇ u x⟫_ℝ ≤ Mb * ‖∇ u x‖ :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hMb x) (norm_nonneg _)))
      change -⟪P.b x, ∇ u x⟫_ℝ + -(1 / 2 : ℝ) * ‖∇ u x‖ ^ 2 ≤ Mb ^ 2 / 2
      nlinarith only [sq_nonneg (Mb - ‖∇ u x‖), hcs]
    rw [integral_add_unitCube hq1 hq2, integral_const_unitCube] at hlow
    have hq1_eq : (∫ x in unitCube d, q1 x) = -(∫ x in unitCube d, ⟪P.b x, ∇ u x⟫_ℝ) :=
      integral_neg_unitCube _
    have hq2_eq : (∫ x in unitCube d, q2 x) =
        -(1 / 2 : ℝ) * (∫ x in unitCube d, ‖∇ u x‖ ^ 2) := integral_const_mul_unitCube _ _
    linarith only [hlow, hq1_eq, hq2_eq]
  have hθ_hbq : θ * (-(∫ x in unitCube d, ⟪P.b x, ∇ u x⟫_ℝ) -
      (1 / 2 : ℝ) * (∫ x in unitCube d, ‖∇ u x‖ ^ 2)) ≤ Mb ^ 2 / 2 := by
    calc θ * (-(∫ x in unitCube d, ⟪P.b x, ∇ u x⟫_ℝ) -
          (1 / 2 : ℝ) * (∫ x in unitCube d, ‖∇ u x‖ ^ 2))
        ≤ θ * (Mb ^ 2 / 2) := mul_le_mul_of_nonneg_left hb_quad hθ0
      _ ≤ 1 * (Mb ^ 2 / 2) := mul_le_mul_of_nonneg_right hθ1 (by positivity)
      _ = Mb ^ 2 / 2 := one_mul _
  have hβ_neg : -(θ * (1 - σ) * ∫ x in unitCube d, β (posFloor ε (m x))) =
      θ * (1 - σ) * ∫ x in unitCube d, (-β (posFloor ε (m x))) := by
    rw [integral_neg_unitCube]; ring
  have hnn_mDk : 0 ≤ ‖(iterPeriodicLaplacianL d 1 0 k
      (m_H.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^ 2 := sq_nonneg _
  have hnn_uL2 : 0 ≤ ‖u_H.toL2‖ ^ 2 := sq_nonneg _
  have hnn_uDk : 0 ≤ ‖(iterPeriodicLaplacianL d 1 0 k
      (u_H.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^ 2 := sq_nonneg _
  have hm_quart : (σ / 4) * ‖m_H.toL2‖ ^ 2 - σ * (∫ x in unitCube d, m x) + σ ≥ 0 := by
    have hm_sq_cd : IsPeriodicContDiff 0 (fun x ↦ m x ^ 2) :=
      ⟨hm0.1.pow 2, fun x k ↦ by dsimp only; rw [hm0.2 x k]⟩
    let t1 : Euc d → ℝ := fun x ↦ (σ / 4) * m x ^ 2
    let t2 : Euc d → ℝ := fun x ↦ σ * m x
    have ht1 : Integrable t1 (torusMeasure d) := hm_sq_cd.integrable.const_mul (σ / 4)
    have ht2 : Integrable t2 (torusMeasure d) := hm0.integrable.const_mul σ
    have ht12 : Integrable (fun x ↦ t1 x - t2 x) (torusMeasure d) := ht1.sub ht2
    have hlow : (∫ _ : Euc d in unitCube d, (-σ : ℝ)) ≤
        ∫ x in unitCube d, t1 x - t2 x :=
      setIntegral_mono_unitCube (integrable_const_unitCube _) ht12
        fun x _ ↦ by dsimp only [t1, t2]; nlinarith only [hσ.1, sq_nonneg (m x - 2)]
    rw [integral_const_unitCube, integral_sub_unitCube ht1 ht2] at hlow
    have ht1_eq : (∫ x in unitCube d, t1 x) = (σ / 4) * ‖m_H.toL2‖ ^ 2 := by
      change (∫ x in unitCube d, (σ / 4) * m x ^ 2) = _
      rw [integral_const_mul_unitCube, ← hm_L2_sq]
    have ht2_eq : (∫ x in unitCube d, t2 x) = σ * ∫ x in unitCube d, m x :=
      integral_const_mul_unitCube _ _
    linarith only [hlow, ht1_eq, ht2_eq]
  have hsum_ident :
      σ * (‖m_H.toL2‖ ^ 2 - (∫ x in unitCube d, m x) +
        ‖(iterPeriodicLaplacianL d 1 0 k (m_H.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^ 2) +
      σ * (‖u_H.toL2‖ ^ 2 +
        ‖(iterPeriodicLaplacianL d 1 0 k (u_H.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^ 2) =
      θ * ((∫ x in unitCube d, rhs1Eps P β ε m u x * (m x - 1)) +
        (∫ x in unitCube d, rhs2Eps P ε m u x * u x)) := by
    linarith only [hin1, hin2]
  have h_rhs_le : θ * ((∫ x in unitCube d, rhs1Eps P β ε m u x * (m x - 1)) +
      (∫ x in unitCube d, rhs2Eps P ε m u x * u x)) ≤
      (σ / 4) * ‖m_H.toL2‖ ^ 2 + MV ^ 2 / σ + MV + Mb ^ 2 / 2 -
        θ * (1 - σ) * ∫ x in unitCube d, (-β (posFloor ε (m x))) := by
    rw [hr1_split, hr2_split]
    have hcombine :
        (∫ x in unitCube d, u x * (m x - 1)) -
          (∫ x in unitCube d, (m x - 1) * spatialDiv (fun y ↦ P.a y • ∇ u y) x) +
          (∫ x in unitCube d, (m x - 1) * ⟪P.b x, ∇ u x⟫_ℝ) +
          (∫ x in unitCube d, (m x - 1) * (‖∇ u x‖ ^ 2 / 2)) +
          (∫ x in unitCube d, (m x - 1) * P.V x) -
          (∫ x in unitCube d, (m x - 1) * β (posFloor ε (m x))) -
          (∫ x in unitCube d, (m x - 1) * Real.log (posFloor ε (m x))) +
          ((∫ x in unitCube d, u x * (1 - m x)) +
          (∫ x in unitCube d, u x * spatialDiv (fun y ↦ P.a y • ∇ m y) x) +
          (∫ x in unitCube d, u x * spatialDiv (fun y ↦ m y • P.b y) x) +
          (∫ x in unitCube d, u x * spatialDiv (fun y ↦ posFloor ε (m y) • ∇ u y) x)) ≤
        -(1 / 2 : ℝ) * (∫ x in unitCube d, ‖∇ u x‖ ^ 2) -
          (∫ x in unitCube d, ⟪P.b x, ∇ u x⟫_ℝ) +
          (∫ x in unitCube d, (m x - 1) * P.V x) +
          (1 - σ) * (∫ x in unitCube d, β (posFloor ε (m x))) := by
      linarith [hlin_u, hibp_a_cancel, hb_comb, hq_comb, hβ_comb, hlog_comb]
    have hmul_θ := mul_le_mul_of_nonneg_left hcombine hθ0
    linarith [hmV_bd, hθ_hbq, hβ_neg]
  have hcoeff1 : (σ / 2) * ‖m_H.toL2‖ ^ 2 ≤ σ * ‖m_H.toL2‖ ^ 2 - (σ / 2) * ‖m_H.toL2‖ ^ 2 := by
    linarith
  have hcoeff2 : (σ / 2) * ‖(iterPeriodicLaplacianL d 1 0 k
      (m_H.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^ 2 ≤
      σ * ‖(iterPeriodicLaplacianL d 1 0 k
        (m_H.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [hσ.1]) hnn_mDk
  have hcoeff3 : (σ / 2) * ‖u_H.toL2‖ ^ 2 ≤ σ * ‖u_H.toL2‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [hσ.1]) hnn_uL2
  have hcoeff4 : (σ / 2) * ‖(iterPeriodicLaplacianL d 1 0 k
      (u_H.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^ 2 ≤
      σ * ‖(iterPeriodicLaplacianL d 1 0 k
        (u_H.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [hσ.1]) hnn_uDk
  dsimp only [uniformSchaeferEnergyConst]
  linarith [hm_quart, hsum_ident, h_rhs_le, hcoeff1, hcoeff2, hcoeff3, hcoeff4]

private theorem schaeferBounded_TEps {d k : ℕ} (hk : d + 4 < 4 * k)
    (P : LogQuadraticProblem d) {σ q : ℝ} (hσ : σ ∈ Ioo 0 1)
    {β : ℝ → ℝ} (hβ : IsAdmissiblePenalty σ q β) {ε : ℝ} (hε : 0 < ε) (h2ε : 2 * ε ≤ 1) :
    SchaeferBounded (TEps hk P hσ.1 hβ hε)
      (Real.sqrt ((2 : ℝ) ^ (2 * k + 1) * uniformSchaeferEnergyConst P σ / σ)) := by
  intro w θ hθ0 hθ1 hfp
  have hE := schaefer_energy_bound hk P hσ hβ hε h2ε hθ0 hθ1 hfp
  have hfl_pos : ∀ x, 0 < posFloor ε (fourierEval w.1 x) := fun x ↦ hε.trans_le (posFloor_ge hε _)
  have hβ_nn : 0 ≤ θ * (1 - σ) * (∫ x in unitCube d, (-β (posFloor ε (fourierEval w.1 x)))) :=
    mul_nonneg (mul_nonneg hθ0 (by linarith [hσ.2]))
      (setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦
        neg_nonneg.mpr (hβ.2.1 _ (hfl_pos x)))
  have hsob_sum : ‖w.1.toL2‖ ^ 2 +
      ‖(iterPeriodicLaplacianL d 1 0 k (w.1.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^ 2 +
      ‖w.2.toL2‖ ^ 2 +
      ‖(iterPeriodicLaplacianL d 1 0 k (w.2.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^ 2 ≤
      2 * uniformSchaeferEnergyConst P σ / σ := by
    have hsig : (σ / 2) * (‖w.1.toL2‖ ^ 2 +
        ‖(iterPeriodicLaplacianL d 1 0 k (w.1.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^ 2 +
        ‖w.2.toL2‖ ^ 2 +
        ‖(iterPeriodicLaplacianL d 1 0 k (w.2.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^ 2) ≤
        uniformSchaeferEnergyConst P σ := by linarith
    have hmul :=
      mul_le_mul_of_nonneg_left hsig (show (0 : ℝ) ≤ 2 / σ from div_nonneg zero_le_two hσ.1.le)
    calc ‖w.1.toL2‖ ^ 2 + _ + ‖w.2.toL2‖ ^ 2 + _
        = (2 / σ) * ((σ / 2) * (‖w.1.toL2‖ ^ 2 + _ + ‖w.2.toL2‖ ^ 2 + _)) := by
            field_simp [hσ.1.ne']
      _ ≤ (2 / σ) * uniformSchaeferEnergyConst P σ := hmul
      _ = 2 * uniformSchaeferEnergyConst P σ / σ := by ring
  have h1 := norm_sq_periodicSobolev_le_laplacian (d := d) (by omega : 1 ≤ k) w.1
  have h2 := norm_sq_periodicSobolev_le_laplacian (d := d) (by omega : 1 ≤ k) w.2
  have hmax_sq : ‖w‖ ^ 2 ≤ max (‖w.1‖ ^ 2) (‖w.2‖ ^ 2) := by
    rw [Prod.norm_def]
    rcases le_total ‖w.1‖ ‖w.2‖ with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_max_left _ _
  have hw_sq : ‖w‖ ^ 2 ≤ (2 : ℝ) ^ (2 * k + 1) * uniformSchaeferEnergyConst P σ / σ := by
    have hsum_w : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ≤
        (2 : ℝ) ^ (2 * k) * (2 * uniformSchaeferEnergyConst P σ / σ) := by
      calc ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2
          ≤ (2 : ℝ) ^ (2 * k) * (‖w.1.toL2‖ ^ 2 + _) +
              (2 : ℝ) ^ (2 * k) * (‖w.2.toL2‖ ^ 2 + _) := add_le_add h1 h2
        _ = (2 : ℝ) ^ (2 * k) * (‖w.1.toL2‖ ^ 2 + _ + ‖w.2.toL2‖ ^ 2 + _) := by ring
        _ ≤ (2 : ℝ) ^ (2 * k) * (2 * uniformSchaeferEnergyConst P σ / σ) :=
            mul_le_mul_of_nonneg_left hsob_sum (by positivity)
    have hpow : (2 : ℝ) ^ (2 * k) * (2 * uniformSchaeferEnergyConst P σ / σ) =
        (2 : ℝ) ^ (2 * k + 1) * uniformSchaeferEnergyConst P σ / σ := by
      rw [pow_succ]; ring
    have hle_sum : ‖w‖ ^ 2 ≤ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 :=
      hmax_sq.trans (max_le (le_add_of_nonneg_right (sq_nonneg _))
        (le_add_of_nonneg_left (sq_nonneg _)))
    linarith only [hle_sum, hsum_w, hpow]
  rw [← Real.sqrt_sq (norm_nonneg w)]
  exact Real.sqrt_le_sqrt hw_sq

end UniformSchaeferAndPenaltyEstimate

/-! ### 2. Shifted-Cube Lower Bound and `H^{2k}` Existence -/

section LowerBoundAndH2kExistence

private def smallCube (d : ℕ) (r : ℝ) : Set (Euc d) :=
  {y : Euc d | ∀ i : Fin d, y i ∈ Set.Ioo (-r) r}

private theorem measurableSet_smallCube (d : ℕ) (r : ℝ) :
    MeasurableSet (smallCube d r) := by
  have hpre : smallCube d r = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-r) r) := by
    ext x
    simp [smallCube]
  rw [hpre]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage
    (MeasurableEquiv.measurable _)

private theorem volume_smallCube (d : ℕ) {r : ℝ} (hr : 0 < r) :
    volume (smallCube d r) = ENNReal.ofReal ((2 * r) ^ d) := by
  have hpre : smallCube d r = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-r) r) := by
    ext x
    simp [smallCube]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r)]

private theorem lower_bound_of_penalty_bound {d : ℕ} {σ q ε Lm B : ℝ}
    (hσ : σ ∈ Ioo 0 1) (hq : (d : ℝ) < q) (hε : 0 < ε) (h2ε : 2 * ε ≤ σ / 3) (hLm : 0 ≤ Lm)
    {m : Euc d → ℝ} (hm0 : IsPeriodicContDiff 0 m)
    (hlip : ∀ x y : Euc d, |m x - m y| ≤ Lm * ‖x - y‖)
    {β : ℝ → ℝ} (hβ : IsAdmissiblePenalty σ q β)
    (hpen : (∫ x in unitCube d, (-β (posFloor ε (m x)))) ≤ B)
    (hblow : B < (2 * (ε / (Lm * Real.sqrt d + 1))) ^ d * (3 * ε) ^ (-q)) :
    ∀ x : Euc d, 2 * ε ≤ m x := by
  by_contra hneg
  push Not at hneg
  obtain ⟨x₀, hx₀⟩ := hneg
  let denom : ℝ := Lm * Real.sqrt d + 1
  have hden_pos : 0 < denom := by positivity
  let r : ℝ := ε / denom
  have hr_pos : 0 < r := div_pos hε hden_pos
  have hr_le : r ≤ 1 / 2 := by
    have : 2 * ε ≤ 1 := by linarith [hσ.2, h2ε]
    rw [div_le_iff₀ hden_pos]
    nlinarith [hLm, Real.sqrt_nonneg d]
  have hsub : smallCube d r ⊆ unitCube d := by
    intro y hy
    rw [mem_unitCube_iff]
    intro i
    have hyi := hy i
    simp only [Set.mem_Ioo] at hyi ⊢
    constructor <;> linarith
  have hnorm_y : ∀ y ∈ smallCube d r, ‖y‖ ≤ r * Real.sqrt d := fun y hy ↦ by
    have hsq : ‖y‖ ^ 2 ≤ (r * Real.sqrt d) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖y i‖ ^ 2 ≤ ∑ _ : Fin d, r ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi := abs_lt.mpr (hy i)
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hi.le 2
        _ = d * r ^ 2 := by simp
        _ = (r * Real.sqrt d) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
    nlinarith [norm_nonneg y, mul_nonneg hr_pos.le (Real.sqrt_nonneg d)]
  have hm_small : ∀ y ∈ smallCube d r, posFloor ε (m (y + x₀)) ≤ 3 * ε := fun y hy ↦ by
    have hdiff := (le_abs_self _).trans (hlip (y + x₀) x₀)
    have hyn : ‖y + x₀ - x₀‖ ≤ r * Real.sqrt d := by simpa using hnorm_y y hy
    have hstep : Lm * ‖y + x₀ - x₀‖ < ε := by
      calc Lm * ‖y + x₀ - x₀‖ ≤ Lm * (r * Real.sqrt d) := mul_le_mul_of_nonneg_left hyn hLm
        _ = ε * ((Lm * Real.sqrt d) / denom) := by dsimp only [r]; ring
        _ < ε * 1 :=
            mul_lt_mul_of_pos_left ((div_lt_one hden_pos).mpr (by dsimp [denom]; linarith)) hε
        _ = ε := mul_one _
    have hm_lt : m (y + x₀) < 3 * ε := by linarith
    exact (posFloor_le_max hε _).trans (max_le hm_lt.le (by linarith))
  have hq_nn : 0 ≤ q := (Nat.cast_nonneg d).trans hq.le
  have hpen_small : ∀ y ∈ smallCube d r, (3 * ε) ^ (-q) ≤ -β (posFloor ε (m (y + x₀))) := by
    intro y hy
    have hfl_pos : 0 < posFloor ε (m (y + x₀)) := hε.trans_le (posFloor_ge hε _)
    have hfl_le : posFloor ε (m (y + x₀)) ≤ σ / 2 := (hm_small y hy).trans (by linarith)
    rw [hβ.2.2.2.1 _ hfl_pos hfl_le, neg_neg]
    exact Real.rpow_le_rpow_of_nonpos hfl_pos (hm_small y hy) (by linarith)
  have hper_pen : IsUnitPeriodic (fun x ↦ -β (posFloor ε (m x))) := fun x k ↦ by
    simp [hm0.2 x k]
  have hfl_pos_all : ∀ x, 0 < posFloor ε (m x) := fun x ↦ hε.trans_le (posFloor_ge hε _)
  have hmfl0 : IsPeriodicContDiff 0 (fun x ↦ posFloor ε (m x)) :=
    ⟨contDiff_zero.mpr (contDiff_posFloor.continuous.comp hm0.1.continuous),
      fun x k ↦ congrArg (posFloor ε) (hm0.2 x k)⟩
  have hi_pen : Integrable (fun x ↦ -β (posFloor ε (m x))) (torusMeasure d) :=
    (isPer_zero_beta_pos hβ hmfl0 hfl_pos_all).neg.integrable
  have hi_shift : IntegrableOn (fun y ↦ -β (posFloor ε (m (y + x₀)))) (unitCube d) volume := by
    have hm_shift : IsPeriodicContDiff 0 (fun y ↦ m (y + x₀)) := by
      refine ⟨hm0.1.comp (contDiff_id.add contDiff_const), fun y k ↦ ?_⟩
      simpa [add_assoc, add_comm, add_left_comm] using hm0.2 (y + x₀) k
    have hmfl_shift : IsPeriodicContDiff 0 (fun y ↦ posFloor ε (m (y + x₀))) :=
      ⟨contDiff_zero.mpr (contDiff_posFloor.continuous.comp hm_shift.1.continuous),
        fun y k ↦ congrArg (posFloor ε) (hm_shift.2 y k)⟩
    exact (isPer_zero_beta_pos hβ hmfl_shift fun y ↦ hfl_pos_all (y + x₀)).neg.integrable
  have hshift_eq : (∫ y in unitCube d, (-β (posFloor ε (m (y + x₀))))) =
      ∫ x in unitCube d, (-β (posFloor ε (m x))) :=
    setIntegral_unitCube_add_right hper_pen x₀
  have hconst_le : (2 * r) ^ d * (3 * ε) ^ (-q) ≤
      ∫ y in smallCube d r, (-β (posFloor ε (m (y + x₀)))) := by
    have hle := setIntegral_mono_on (integrableOn_const (by rw [volume_smallCube d hr_pos]; simp))
      (hi_shift.mono_set hsub) (measurableSet_smallCube d r) hpen_small
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_smallCube d hr_pos,
      ENNReal.toReal_ofReal (by positivity)] at hle
    exact hle
  have hmono_set : (∫ y in smallCube d r, (-β (posFloor ε (m (y + x₀))))) ≤
      ∫ y in unitCube d, (-β (posFloor ε (m (y + x₀)))) :=
    setIntegral_mono_set hi_shift (ae_of_all _ fun y ↦ neg_nonneg.mpr (hβ.2.1 _ (hfl_pos_all _)))
      (Filter.Eventually.of_forall fun _ hy ↦ hsub hy)
  linarith

/-- Existence of uniformly strictly positive `H^{2k}` solutions to `\eqref{Rmfg}` for
`σ ∈ (0, 1)`, `4k > d + 4`, `q > d`, and any admissible penalty `β`. -/
theorem exists_regularized_H2k_sol {d k : ℕ} (hk : d + 4 < 4 * k)
    (P : LogQuadraticProblem d) {σ q : ℝ} (hσ : σ ∈ Ioo 0 1) (hq : (d : ℝ) < q)
    {β : ℝ → ℝ} (hβ : IsAdmissiblePenalty σ q β) :
    ∃ (m_H u_H : UnitAddTorus.PeriodicSobolev d 1 (2 * k)) (ε₀ : ℝ),
      0 < ε₀ ∧
      (∀ x : Euc d, 2 * ε₀ ≤ fourierEval m_H x) ∧
      ∃ (hr1 : IsPeriodicContDiff 0 (rhs1Log P β (fourierEval m_H) (fourierEval u_H)))
        (hr2 : IsPeriodicContDiff 0 (rhs2Log P (fourierEval m_H) (fourierEval u_H))),
        m_H = regResolventCLM d k (by omega) hσ.1
          ⟨torusL2Equiv d ((hr1.memLp 2).toLp _),
            memPeriodicSobolev_of_isPeriodicContDiff 0 hr1⟩ ∧
        u_H = regResolventCLM d k (by omega) hσ.1
          ⟨torusL2Equiv d ((hr2.memLp 2).toLp _),
            memPeriodicSobolev_of_isPeriodicContDiff 0 hr2⟩ := by
  have hk1 : 1 ≤ k := by omega
  let M := uniformSchaeferEnergyConst P σ
  have hM0 : 0 ≤ M := uniformSchaeferEnergyConst_nonneg P hσ.1
  let R := Real.sqrt ((2 : ℝ) ^ (2 * k + 1) * M / σ)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨Ce, hCe_pos, hCe⟩ := exists_fourierEval_C2_bounds hk
  let Lm := Ce * R
  have hLm0 : 0 ≤ Lm := mul_nonneg hCe_pos.le hR0
  let denom := Lm * Real.sqrt d + 1
  have hden_pos : 0 < denom := by positivity
  let K₀ := (2 / denom) ^ d * (3 : ℝ) ^ (-q)
  have hK₀_pos : 0 < K₀ := by positivity
  let B := M / (1 - σ)
  have h1σ : 0 < 1 - σ := by linarith [hσ.2]
  have hB0 : 0 ≤ B := div_nonneg hM0 h1σ.le
  let A := (B + 1) / K₀
  have hA_pos : 0 < A := by positivity
  let α := q - (d : ℝ)
  have hα_pos : 0 < α := by linarith
  let ε₀ := (1 / 2) * min (min (1 / 2) (σ / 6)) (min (denom / 2) (A ^ (-(1 / α))))
  have hσ_pos : 0 < σ := hσ.1
  have hε₀_pos : 0 < ε₀ := by positivity
  have h2ε₀_1 : 2 * ε₀ ≤ 1 := by
    have : ε₀ ≤ (1 / 2) * (1 / 2) := mul_le_mul_of_nonneg_left
      ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    linarith
  have h2ε₀_σ : 2 * ε₀ ≤ σ / 3 := by
    have : ε₀ ≤ (1 / 2) * (σ / 6) := mul_le_mul_of_nonneg_left
      ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    linarith
  have hε₀_lt_A : ε₀ < A ^ (-(1 / α)) := by
    have hmin_le : min (min (1 / 2) (σ / 6)) (min (denom / 2) (A ^ (-(1 / α)))) ≤
        A ^ (-(1 / α)) := (min_le_right _ _).trans (min_le_right _ _)
    have hε₀_le : ε₀ ≤ (1 / 2) * A ^ (-(1 / α)) :=
      mul_le_mul_of_nonneg_left hmin_le (by norm_num)
    have hpow_pos : 0 < A ^ (-(1 / α)) := by positivity
    linarith only [hε₀_le, hpow_pos]
  have hblow : B < (2 * (ε₀ / denom)) ^ d * (3 * ε₀) ^ (-q) := by
    have hmul_ε : (2 * (ε₀ / denom)) ^ d * (3 * ε₀) ^ (-q) =
        K₀ * ε₀ ^ (-α) := by
      have h1 : (2 * (ε₀ / denom)) ^ d = (2 / denom) ^ d * ε₀ ^ (d : ℝ) := by
        rw [show 2 * (ε₀ / denom) = (2 / denom) * ε₀ by ring, mul_pow, Real.rpow_natCast]
      have h2 : (3 * ε₀) ^ (-q) = (3 : ℝ) ^ (-q) * ε₀ ^ (-q) :=
        Real.mul_rpow (by norm_num) hε₀_pos.le
      rw [h1, h2]
      calc (2 / denom) ^ d * ε₀ ^ (d : ℝ) * ((3 : ℝ) ^ (-q) * ε₀ ^ (-q))
          = K₀ * (ε₀ ^ (d : ℝ) * ε₀ ^ (-q)) := by dsimp only [K₀]; ring
        _ = K₀ * ε₀ ^ ((d : ℝ) + (-q)) := by rw [← Real.rpow_add hε₀_pos]
        _ = K₀ * ε₀ ^ (-α) := by dsimp only [α]; ring_nf
    have hpow_A : ε₀ ^ α < A⁻¹ := by
      have hlt := Real.rpow_lt_rpow hε₀_pos.le hε₀_lt_A hα_pos
      rw [← Real.rpow_mul hA_pos.le] at hlt
      have hexp : -(1 / α) * α = -1 := by field_simp [hα_pos.ne']
      rw [hexp, Real.rpow_neg_one] at hlt
      exact hlt
    have hA_lt : A < ε₀ ^ (-α) := by
      rw [Real.rpow_neg hε₀_pos.le]
      exact (lt_inv_comm₀ hA_pos (Real.rpow_pos_of_pos hε₀_pos α)).mpr (by simpa using hpow_A)
    have hKA : B + 1 < K₀ * ε₀ ^ (-α) := by
      calc B + 1 = K₀ * A := by dsimp only [A]; field_simp [hK₀_pos.ne']
        _ < K₀ * ε₀ ^ (-α) := mul_lt_mul_of_pos_left hA_lt hK₀_pos
    rw [hmul_ε]; linarith
  obtain ⟨K, hK_comp, hVK⟩ := compact_image_TEps hk P hσ.1 hβ hε₀_pos hR0
  obtain ⟨w, hw_mem, hw_fp⟩ := exists_fixed_point_of_schaeferBounded hR0
    (schaeferBounded_TEps hk P hσ hβ hε₀_pos h2ε₀_1)
    (continuous_TEps hk P hσ.1 hβ hε₀_pos) hK_comp hVK
  have hE := schaefer_energy_bound hk P hσ hβ hε₀_pos h2ε₀_1 zero_le_one le_rfl
    (by rw [one_smul]; exact hw_fp.symm)
  have hsob_nn : 0 ≤ (σ / 2) * (‖w.1.toL2‖ ^ 2 +
      ‖(iterPeriodicLaplacianL d 1 0 k (w.1.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^ 2 +
      ‖w.2.toL2‖ ^ 2 +
      ‖(iterPeriodicLaplacianL d 1 0 k (w.2.toLower (by omega : 0 + 2 * k ≤ 2 * k))).toL2‖ ^ 2) :=
    mul_nonneg (by positivity) (by positivity)
  have hpen : (∫ x in unitCube d, (-β (posFloor ε₀ (fourierEval w.1 x)))) ≤ B := by
    have h1 : (1 - σ) * (∫ x in unitCube d, (-β (posFloor ε₀ (fourierEval w.1 x)))) ≤ M := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h1σ.le)
    rw [← mul_assoc, inv_mul_cancel₀ h1σ.ne', one_mul] at h2
    simpa only [B, div_eq_inv_mul] using h2
  have hw1_bd : ‖w.1‖ ≤ R := (le_max_left _ _).trans (mem_closedBall_zero_iff.mp hw_mem)
  have hlip : ∀ x y : Euc d, |fourierEval w.1 x - fourierEval w.1 y| ≤ Lm * ‖x - y‖ :=
    fun x y ↦ (hCe w.1 x y).2.2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw1_bd hCe_pos.le) (norm_nonneg _))
  have hm0 := (fourierEval_isPeriodicContDiff (by omega : 2 ≤ 2 * k) (by omega) w.1).of_le bot_le
  have hm_lb := lower_bound_of_penalty_bound hσ hq hε₀_pos h2ε₀_σ hLm0 hm0 hlip hβ hpen hblow
  have hfl_eq : (fun x ↦ posFloor ε₀ (fourierEval w.1 x)) = fourierEval w.1 :=
    funext fun x ↦ posFloor_eq_self hε₀_pos (hm_lb x)
  have hm2 := fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) w.1
  have hu2 := fourierEval_isPeriodicContDiff (r := 2) (by omega) (by omega) w.2
  have hr1_eps := isPer_zero_rhs1Eps P hβ hε₀_pos hm2 hu2
  have hr2_eps := isPer_zero_rhs2Eps P (ε := ε₀) hm2 hu2
  have hr1_eq : rhs1Eps P β ε₀ (fourierEval w.1) (fourierEval w.2) =
      rhs1Log P β (fourierEval w.1) (fourierEval w.2) := by
    funext x; dsimp only [rhs1Eps, rhs1Log]; rw [posFloor_eq_self hε₀_pos (hm_lb x)]
  have hr2_eq : rhs2Eps P ε₀ (fourierEval w.1) (fourierEval w.2) =
      rhs2Log P (fourierEval w.1) (fourierEval w.2) := by
    funext x; dsimp only [rhs2Eps, rhs2Log]; simp_rw [posFloor_eq_self hε₀_pos (hm_lb _)]
  have hr1 : IsPeriodicContDiff 0 (rhs1Log P β (fourierEval w.1) (fourierEval w.2)) :=
    hr1_eq ▸ hr1_eps
  have hr2 : IsPeriodicContDiff 0 (rhs2Log P (fourierEval w.1) (fourierEval w.2)) :=
    hr2_eq ▸ hr2_eps
  refine ⟨w.1, w.2, ε₀, hε₀_pos, hm_lb, hr1, hr2, ?_, ?_⟩
  · have heq := (congrArg Prod.fst hw_fp).symm
    rw [TEps_fst hk P hσ.1 hβ hε₀_pos w] at heq
    nth_rw 1 [heq]
    congr 1
    refine UnitAddTorus.PeriodicSobolev.ext ?_
    rw [toSob0_val]
    congr 2
  · have heq := (congrArg Prod.snd hw_fp).symm
    rw [TEps_snd hk P hσ.1 hβ hε₀_pos w] at heq
    nth_rw 1 [heq]
    congr 1
    refine UnitAddTorus.PeriodicSobolev.ext ?_
    rw [toSob0_val]
    congr 2

end LowerBoundAndH2kExistence

end Papers.arxiv_2604_00681
