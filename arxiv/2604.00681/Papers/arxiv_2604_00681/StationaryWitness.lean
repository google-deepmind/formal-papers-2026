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

public import Papers.arxiv_2604_00681.StationaryUniqueness

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Unconditional Non-Degenerate Stationary Witness (`Theorem 1.9` / `\label{Th:uniq-stat}`)

This module constructs an unconditional non-degenerate joint-hypothesis witness satisfying
all hypotheses of `theorem_1_9_stationary_weak_strong_uniqueness` in dimension `d = 1` with
`r = γ = r₁ = γ₁ = 4`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

section Witness

private def witStatProb : StationaryProblem 1 where
  E := .pos
  a _ := 1
  ha := ⟨contDiff_const, fun _ _ ↦ rfl⟩
  ha_pos _ := zero_lt_one
  H _ p m := ‖p‖ ^ 2 / 2 - m
  hH_cd := by
    let pProj : Euc 1 × Euc 1 × ℝ →L[ℝ] Euc 1 :=
      (ContinuousLinearMap.fst ℝ (Euc 1) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Euc 1) (Euc 1 × ℝ))
    let mProj : Euc 1 × Euc 1 × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (Euc 1) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Euc 1) (Euc 1 × ℝ))
    have hc : ContDiff ℝ 2 (fun z : Euc 1 × Euc 1 × ℝ ↦ ‖z.2.1‖ ^ 2 / 2 - z.2.2) := by
      have heq : (fun z : Euc 1 × Euc 1 × ℝ ↦ ‖z.2.1‖ ^ 2 / 2 - z.2.2) =
          fun z ↦ ⟪pProj z, pProj z⟫_ℝ / 2 - mProj z := by
        funext z; simp [pProj, mProj]
      rw [heq]
      exact (((pProj.contDiff).inner ℝ (pProj.contDiff)).div_const 2).sub mProj.contDiff
    exact hc.contDiffOn
  hH_per _ _ _ _ := rfl

private lemma wit_gradP (x p : Euc 1) (m : ℝ) : witStatProb.gradP x p m = p := by
  change ∇ (fun q : Euc 1 ↦ ‖q‖ ^ 2 / 2 - m) p = p
  have h1 : HasFDerivAt (fun q : Euc 1 ↦ ⟪q, q⟫_ℝ)
      (2 • (InnerProductSpace.toDual ℝ (Euc 1) p : Euc 1 →L[ℝ] ℝ)) p :=
    ((hasFDerivAt_id p).inner ℝ (hasFDerivAt_id p)).congr_fderiv (by
      ext v; simp [two_smul, real_inner_comm])
  have hf : HasFDerivAt (fun q : Euc 1 ↦ ‖q‖ ^ 2 / 2 - m)
      (InnerProductSpace.toDual ℝ (Euc 1) p : Euc 1 →L[ℝ] ℝ) p := by
    have heq : (fun q : Euc 1 ↦ ‖q‖ ^ 2 / 2 - m) = fun q ↦ ⟪q, q⟫_ℝ * (1 / 2 : ℝ) - m := by
      funext q; rw [real_inner_self_eq_norm_sq]; ring
    rw [heq]
    exact ((h1.mul_const (1 / 2 : ℝ)).sub_const m).congr_fderiv (by
      ext v; simp)
  rw [hf.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]

private lemma wit_derivM (x p : Euc 1) (m : ℝ) : witStatProb.derivM x p m = -1 := by
  change deriv (fun s : ℝ ↦ ‖p‖ ^ 2 / 2 - s) m = -1
  exact ((hasDerivAt_id m).const_sub (‖p‖ ^ 2 / 2)).deriv

private lemma wit_hessPP (x p : Euc 1) (m : ℝ) :
    witStatProb.hessPP x p m = ContinuousLinearMap.id ℝ (Euc 1) := by
  change fderiv ℝ (fun q ↦ witStatProb.gradP x q m) p = ContinuousLinearMap.id ℝ (Euc 1)
  simp_rw [wit_gradP]
  exact (hasFDerivAt_id p).fderiv

private lemma wit_derivPM (x p : Euc 1) (m : ℝ) : witStatProb.derivPM x p m = 0 := by
  change deriv (fun s ↦ witStatProb.gradP x p s) m = 0
  simp_rw [wit_gradP]
  exact (hasDerivAt_const m p).deriv

/-- **Unconditional non-degenerate joint-hypothesis witness** for Theorem 1.9
(`theorem_1_9_stationary_weak_strong_uniqueness`) in dimension `d = 1` with `r = γ = r₁ = γ₁ = 4`,
`H(x, p, m) = ‖p‖^2 / 2 - m`, and constant solution `m = u = m_t = u_t = 1`. -/
theorem witness_theorem_1_9_stationary :
    ∃ (P : StationaryProblem 1) (r γ r₁ γ₁ : ℝ) (m u m_t u_t : Euc 1 → ℝ),
      Assump2_1 r γ r₁ γ₁ ∧ Assump2_2 m ∧ StatAssump24 P r γ r₁ γ₁ m u ∧
      StatAssump210 P r γ m u ∧ Assump29 1 r γ ∧ StatAssump212 P r γ m u ∧
      StatAssump213 P m u ∧ IsStationaryStrongSol P r₁ γ₁ m u ∧
      IsStationaryWeakSol P r γ m_t u_t := by
  let P := witStatProb
  let m : Euc 1 → ℝ := fun _ ↦ 1
  let u : Euc 1 → ℝ := fun _ ↦ 1
  have hu_wg : periodicWeakGrad u =ᵐ[torusMeasure 1] 0 := by
    have hcd : IsPeriodicContDiff 1 u := ⟨contDiff_const, fun _ _ ↦ rfl⟩
    filter_upwards [hcd.hasPeriodicWeakGrad.periodicWeakGrad_ae_eq] with x hx
    dsimp [u] at hx
    rw [hx]
    simp only [gradient, show (fun _ : Euc 1 ↦ (1 : ℝ)) = Function.const (Euc 1) (1 : ℝ) from rfl,
      fderiv_const, Pi.zero_apply, map_zero]
  have hm_W1 : MemPeriodicW1p (ENNReal.ofReal 4) m := memPeriodicW1p_const _ 1
  have hu_W1 : MemPeriodicW1p (ENNReal.ofReal 4) u := memPeriodicW1p_const _ 1
  have h1 : Assump2_1 4 4 4 4 := ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩
  have h2 : Assump2_2 m := ⟨1, zero_lt_one, ae_of_all _ fun _ ↦ le_rfl⟩
  have h9 : Assump29 1 4 4 := fun h ↦ by norm_num at h
  have hconj4 : Real.conjExponent 4 = 4 / 3 := by
    rw [Real.conjExponent, show (4 : ℝ) - 1 = 3 by norm_num]
  have h12 : StatAssump212 P 4 4 m u := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
    · refine MemLp.zero.ae_eq ?_
      filter_upwards [hu_wg] with x hx
      dsimp [P]; rw [wit_gradP, hx]; rfl
    · dsimp only [P]; simp_rw [wit_derivM]; exact memLp_const (-1)
    · dsimp only [P]; simp_rw [wit_hessPP]; exact memLp_const _
    · dsimp only [P]; simp_rw [wit_derivPM]; exact MemLp.zero
  have h13 : StatAssump213 P m u := by
    refine ⟨fun _ ↦ 1, measurable_const, ae_of_all _ fun _ ↦ zero_lt_one,
      ae_of_all _ fun x p s ↦ ?_⟩
    dsimp [P, m]
    rw [wit_hessPP, wit_derivPM, wit_derivM, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq, inner_zero_left]
    exact le_of_eq (by ring)
  have h10 : StatAssump210 P 4 4 m u := by
    intro ηbar vbar hηbar hvbar
    obtain ⟨Mη, hMη_nn, hη_bd⟩ := (hηbar.of_le bot_le).bounded
    let epsBar : ℝ := 1 / (2 * (Mη + 1))
    have hepsBar : 0 < epsBar := by positivity
    have h_abs_zero : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal |ε|) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ ENNReal.ofReal |ε|) :=
        ENNReal.continuous_ofReal.comp continuous_abs
      simpa using hc.tendsto 0
    have hgrad_lim : Tendsto (fun ε : ℝ ↦
        eLpNorm (fun x ↦ P.gradP x (periodicWeakGrad u x + ε • ∇ vbar x) (m x + ε * ηbar x) -
          P.gradP x (periodicWeakGrad u x) (m x))
          (ENNReal.ofReal (Real.conjExponent 4)) (torusMeasure 1)) (𝓝 0) (𝓝 0) := by
      dsimp only [P]; simp_rw [wit_gradP, add_sub_cancel_left]
      have hDv_mem : MemLp (∇ vbar) (ENNReal.ofReal (Real.conjExponent 4)) (torusMeasure 1) :=
        ((show IsPeriodicContDiff ((0 : WithTop ℕ∞) + 1) vbar by
          simpa using hvbar.of_le (by simp)).gradient_periodic).memLp _
      have hlim : Tendsto (fun ε : ℝ ↦
          ENNReal.ofReal |ε| * eLpNorm (∇ vbar) (ENNReal.ofReal (Real.conjExponent 4))
            (torusMeasure 1)) (𝓝 0) (𝓝 0) := by
        simpa [zero_mul] using
          ENNReal.Tendsto.mul_const h_abs_zero (Or.inr hDv_mem.eLpNorm_lt_top.ne)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ ↦ bot_le) (fun ε ↦ ?_)
      change eLpNorm (ε • ∇ vbar) _ _ ≤ _
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]
    refine ⟨epsBar, hepsBar, ?_, hgrad_lim, hgrad_lim, ?_, ?_, ?_⟩
    · intro ε hε
      refine ae_of_all _ fun x ↦ ?_
      have hbd : |ε * ηbar x| ≤ 1 / 2 := by
        rw [abs_mul, ← Real.norm_eq_abs (ηbar x)]
        calc |ε| * ‖ηbar x‖ ≤ epsBar * Mη :=
              mul_le_mul hε (hη_bd x) (norm_nonneg _) hepsBar.le
          _ = (1 / 2) * (Mη / (Mη + 1)) := by dsimp [epsBar]; field_simp
          _ ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by positivity)).mpr (by linarith)) (by norm_num)
          _ = 1 / 2 := mul_one _
      dsimp [m]; linarith [(abs_le.mp hbd).1]
    · dsimp only [P]
      have hz : (fun _ : Euc 1 ↦ (-1 : ℝ) - (-1 : ℝ)) = 0 := by funext _; norm_num
      simp_rw [wit_derivM, hz, eLpNorm_zero]; exact tendsto_const_nhds
    · dsimp only [P]; simp_rw [wit_hessPP]
      have h_eq : ∀ ε : ℝ,
          (fun x ↦ (m x + ε * ηbar x) • ContinuousLinearMap.id ℝ (Euc 1) -
            m x • ContinuousLinearMap.id ℝ (Euc 1)) =
          fun x ↦ ε • (ηbar x • ContinuousLinearMap.id ℝ (Euc 1)) := by
        intro ε; funext x; dsimp [m]; rw [add_smul, add_sub_cancel_left, mul_smul]
      simp_rw [h_eq]
      have hid_cd : IsPeriodicContDiff 0 (fun _ : Euc 1 ↦ ContinuousLinearMap.id ℝ (Euc 1)) :=
        ⟨contDiff_const, fun _ _ ↦ rfl⟩
      have hη_cd : IsPeriodicContDiff 0 (fun x ↦ ηbar x • ContinuousLinearMap.id ℝ (Euc 1)) :=
        ⟨(hηbar.of_le bot_le).1.smul hid_cd.1, fun x k ↦ by
          change ηbar (x + intVec k) • _ = ηbar x • _
          rw [hηbar.2 x k]⟩
      have hη_mem : MemLp (fun x ↦ ηbar x • ContinuousLinearMap.id ℝ (Euc 1))
          (ENNReal.ofReal (Real.conjExponent 4)) (torusMeasure 1) := hη_cd.memLp _
      have hlim : Tendsto (fun ε : ℝ ↦
          ENNReal.ofReal |ε| * eLpNorm (fun x ↦ ηbar x • ContinuousLinearMap.id ℝ (Euc 1))
            (ENNReal.ofReal (Real.conjExponent 4)) (torusMeasure 1)) (𝓝 0) (𝓝 0) := by
        simpa [zero_mul] using
          ENNReal.Tendsto.mul_const h_abs_zero (Or.inr hη_mem.eLpNorm_lt_top.ne)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ ↦ bot_le) (fun ε ↦ ?_)
      change eLpNorm (ε • (fun x ↦ ηbar x • ContinuousLinearMap.id ℝ (Euc 1))) _ _ ≤ _
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]
    · dsimp only [P]; simp_rw [wit_derivPM, smul_zero, sub_self]
      have hz : (fun _ : Euc 1 ↦ (0 : Euc 1)) = 0 := rfl
      rw [hz, eLpNorm_zero]; exact tendsto_const_nhds
  have h4 : StatAssump24 P 4 4 4 4 m u := by
    obtain ⟨C_inf, hC_inf⟩ := periodic_W1p_lpInfty_le 1 (q := (4 : ℝ≥0)) ⟨by norm_num⟩
      (by norm_num : ((1 : ℕ) : ℝ≥0) < 4)
    let ε₀ : ℝ := min 1 (1 / (4 * ((C_inf : ℝ) + 1)))
    have hε₀ : 0 < ε₀ := by positivity
    refine ⟨ε₀, hε₀, ?_⟩
    intro η v hη_W1 hv_W1 hnear ⟨cη, hcη, hη_pos⟩
    have h4_eq : ((4 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    have hη_Lr : MemLp η (ENNReal.ofReal 4) (torusMeasure 1) := hη_W1.memLp
    have hDv_L4 : MemLp (periodicWeakGrad v) (ENNReal.ofReal 4) (torusMeasure 1) := hv_W1.memLp_grad
    have h24 : (4 : ℝ).HolderTriple 4 2 := holderTriple_of_inv_add (by norm_num) (by norm_num)
      (by norm_num)
    have hr'_le2 : ENNReal.ofReal (Real.conjExponent 4) ≤ ENNReal.ofReal 2 := by
      rw [hconj4]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have hH_mem : MemLp (fun x ↦ P.H x (periodicWeakGrad v x) (η x))
        (ENNReal.ofReal (Real.conjExponent 4)) (torusMeasure 1) := by
      have hsq : MemLp (fun x ↦ ‖periodicWeakGrad v x‖ ^ 2 / 2)
          (ENNReal.ofReal (Real.conjExponent 4)) (torusMeasure 1) := by
        have hin := memLp_bilin_of_holder (innerSL ℝ) h24 hDv_L4 hDv_L4
        have heq : (fun x ↦ ‖periodicWeakGrad v x‖ ^ 2 / 2) =
            fun x ↦ (1 / 2 : ℝ) • innerSL ℝ (periodicWeakGrad v x) (periodicWeakGrad v x) := by
          funext x; simp [innerSL_apply_apply]; ring
        rw [heq]
        exact (hin.const_smul (1 / 2 : ℝ)).mono_exponent hr'_le2
      have hr'_le4 : ENNReal.ofReal (Real.conjExponent 4) ≤ ENNReal.ofReal 4 :=
        ENNReal.ofReal_le_ofReal (by rw [hconj4]; norm_num)
      exact hsq.sub (hη_Lr.mono_exponent hr'_le4)
    have hG_mem : MemLp (fun x ↦ η x • P.gradP x (periodicWeakGrad v x) (η x))
        (ENNReal.ofReal (Real.conjExponent 4)) (torusMeasure 1) := by
      have hpr := memLp_bilin_of_holder (ContinuousLinearMap.lsmul ℝ ℝ) h24 hη_Lr hDv_L4
      have heq : (fun x ↦ η x • P.gradP x (periodicWeakGrad v x) (η x)) =
          fun x ↦ ContinuousLinearMap.lsmul ℝ ℝ (η x) (periodicWeakGrad v x) := by
        funext x; dsimp only [P]; rw [wit_gradP]; rfl
      rw [heq]
      exact hpr.mono_exponent hr'_le2
    refine ⟨hH_mem, hG_mem, ?_⟩
    let ηsub : Euc 1 → ℝ := fun x ↦ η x - 1
    have hηsub_W1 : MemPeriodicW1p (ENNReal.ofReal 4) ηsub := hη_W1.sub hm_W1
    have hη_near : periodicW1pNorm 1 (ENNReal.ofReal 4) (fun x ↦ m x - η x) ≤ ε₀ := by
      have hvn := periodicW1pNorm_nonneg 1 (ENNReal.ofReal 4) (fun x ↦ u x - v x)
      linarith
    have hηsub_norm : periodicW1pNorm 1 (ENNReal.ofReal 4) ηsub ≤ ε₀ := by
      have hneg : (fun x ↦ m x - η x) = fun x ↦ -ηsub x := by funext x; dsimp [m, ηsub]; ring
      have hwg_neg : periodicWeakGrad (fun x ↦ m x - η x) =ᵐ[torusMeasure 1]
          fun x ↦ -periodicWeakGrad ηsub x := by
        have hs := periodicWeakGrad_smul_ae_eq (-1 : ℝ) hηsub_W1
        have heq : (fun x ↦ (-1 : ℝ) * ηsub x) = fun x ↦ m x - η x := by
          funext x; dsimp [m, ηsub]; ring
        rw [heq] at hs
        filter_upwards [hs] with x hx; rw [hx]; simp
      rw [periodicW1pNorm_def, eLpNorm_congr_ae hwg_neg, hneg] at hη_near
      change (eLpNorm (-ηsub) _ _).toReal +
          (eLpNorm (-periodicWeakGrad ηsub) _ _).toReal ≤ ε₀ at hη_near
      rw [eLpNorm_neg, eLpNorm_neg] at hη_near
      simpa [periodicW1pNorm_def] using hη_near
    have hηsub_inf := hC_inf ηsub (by rwa [h4_eq])
    have hηsub_top : eLpNorm ηsub (∞ : ℝ≥0∞) (torusMeasure 1) ≤ ENNReal.ofReal (1 / 4) := by
      have hle1 : (eLpNorm ηsub ((4 : ℝ≥0) : ℝ≥0∞) (torusMeasure 1) +
          eLpNorm (periodicWeakGrad ηsub) ((4 : ℝ≥0) : ℝ≥0∞) (torusMeasure 1)) ≤
          ENNReal.ofReal ε₀ := by
        rw [periodicW1pNorm_def] at hηsub_norm
        rw [h4_eq]
        have hlt1 := hηsub_W1.memLp.eLpNorm_lt_top
        have hlt2 := hηsub_W1.memLp_grad.eLpNorm_lt_top
        rw [← ENNReal.ofReal_toReal hlt1.ne, ← ENNReal.ofReal_toReal hlt2.ne,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal hηsub_norm
      refine hηsub_inf.2.trans ((mul_le_mul_of_nonneg_left hle1 (by positivity)).trans ?_)
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hε₀_le : ε₀ ≤ 1 / (4 * ((C_inf : ℝ) + 1)) := min_le_right _ _
      calc (C_inf : ℝ) * ε₀ ≤ (C_inf : ℝ) * (1 / (4 * ((C_inf : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hε₀_le (by positivity)
        _ = (1 / 4) * ((C_inf : ℝ) / ((C_inf : ℝ) + 1)) := by field_simp
        _ ≤ (1 / 4) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith)) (by norm_num)
        _ = 1 / 4 := mul_one _
    have hηsub_int : Integrable ηsub (torusMeasure 1) :=
      memLp_one_iff_integrable.mp (hηsub_W1.memLp.mono_exponent (by norm_num))
    let δk : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let ηk : ℕ → Euc 1 → ℝ := fun k x ↦ 1 + periodicMollify (δk k) (by positivity) ηsub x
    let vk : ℕ → Euc 1 → ℝ := fun k ↦ periodicMollify (δk k) (by positivity) v
    have hv_int : Integrable v (torusMeasure 1) :=
      memLp_one_iff_integrable.mp (hv_W1.memLp.mono_exponent (by norm_num))
    have h1_cd : IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : Euc 1 ↦ (1 : ℝ)) :=
      ⟨contDiff_const, fun _ _ ↦ rfl⟩
    have hm_wg : periodicWeakGrad m =ᵐ[torusMeasure 1] 0 := by
      have hcd : IsPeriodicContDiff 1 m := ⟨contDiff_const, fun _ _ ↦ rfl⟩
      filter_upwards [hcd.hasPeriodicWeakGrad.periodicWeakGrad_ae_eq] with x hx
      dsimp [m] at hx
      rw [hx]
      simp only [gradient,
        show (fun _ : Euc 1 ↦ (1 : ℝ)) = Function.const (Euc 1) (1 : ℝ) from rfl,
        fderiv_const, Pi.zero_apply, map_zero]
    have hwg_ηsub : periodicWeakGrad ηsub =ᵐ[torusMeasure 1] periodicWeakGrad η := by
      have hs := periodicWeakGrad_sub_ae_eq hη_W1 hm_W1
      filter_upwards [hs, hm_wg] with x hxs hxm
      rw [hxs, hxm]
      change periodicWeakGrad η x - 0 = periodicWeakGrad η x
      rw [sub_zero]
    have hlim_η : Tendsto (fun k ↦
        periodicW1pNorm 1 (ENNReal.ofReal 4) (fun x ↦ ηk k x - η x)) atTop (𝓝 0) := by
      have h0 := tendsto_inv_add_two_periodicMollify (p := ENNReal.ofReal 4)
        (by norm_num) ENNReal.ofReal_ne_top hηsub_W1.memLp
      have h1_lim := tendsto_inv_add_two_periodicMollify (p := ENNReal.ofReal 4)
        (by norm_num) ENNReal.ofReal_ne_top hηsub_W1.memLp_grad
      have hsum := h0.add h1_lim
      rw [zero_add] at hsum
      refine squeeze_zero (fun k ↦ periodicW1pNorm_nonneg _ _ _) (fun k ↦ ?_) hsum
      have hδ : 0 < δk k := by positivity
      have heq_f : (fun x ↦ ηk k x - η x) = fun x ↦ periodicMollify (δk k) hδ ηsub x - ηsub x := by
        funext x; dsimp [ηk, ηsub]; ring
      have hηk_W1 : MemPeriodicW1p (ENNReal.ofReal 4) (ηk k) :=
        ((h1_cd.add (isPeriodicContDiff_periodicMollify hδ hηsub_int)).of_le
          (WithTop.coe_le_coe.mpr (by simp))).memPeriodicW1p _
      have hwg : periodicWeakGrad (fun x ↦ ηk k x - η x) =ᵐ[torusMeasure 1]
          fun x ↦ periodicMollify (δk k) hδ (periodicWeakGrad ηsub) x -
            periodicWeakGrad ηsub x := by
        have hs1 := periodicWeakGrad_sub_ae_eq hηk_W1 hη_W1
        have hm_cd : IsPeriodicContDiff 1 (ηk k) :=
          (h1_cd.add (isPeriodicContDiff_periodicMollify hδ hηsub_int)).of_le
            (WithTop.coe_le_coe.mpr le_top)
        have hs_cd := hm_cd.hasPeriodicWeakGrad.periodicWeakGrad_ae_eq
        have hgm := gradient_periodicMollify_eq hδ hηsub_W1.hasPeriodicWeakGrad
        filter_upwards [hs1, hs_cd, hwg_ηsub] with x hx1 hxc hxw
        change periodicWeakGrad (fun y ↦ ηk k y - η y) x = _
        have hgr : ∇ (ηk k) x = ∇ (periodicMollify (δk k) hδ ηsub) x := by
          dsimp [ηk]; simp only [gradient, fderiv_const_add]
        rw [hx1, hxc, hgr, hgm, hxw]
      rw [periodicW1pNorm_def, eLpNorm_congr_ae hwg, heq_f]
    have hlim_v : Tendsto (fun k ↦
        periodicW1pNorm 1 (ENNReal.ofReal 4) (fun x ↦ vk k x - v x)) atTop (𝓝 0) := by
      have h0 := tendsto_inv_add_two_periodicMollify (p := ENNReal.ofReal 4)
        (by norm_num) ENNReal.ofReal_ne_top hv_W1.memLp
      have h1_lim := tendsto_inv_add_two_periodicMollify (p := ENNReal.ofReal 4)
        (by norm_num) ENNReal.ofReal_ne_top hv_W1.memLp_grad
      have hsum := h0.add h1_lim
      rw [zero_add] at hsum
      refine squeeze_zero (fun k ↦ periodicW1pNorm_nonneg _ _ _) (fun k ↦ ?_) hsum
      have hδ : 0 < δk k := by positivity
      have hvk_W1 : MemPeriodicW1p (ENNReal.ofReal 4) (vk k) :=
        ((isPeriodicContDiff_periodicMollify hδ hv_int).of_le
          (WithTop.coe_le_coe.mpr (by simp))).memPeriodicW1p _
      have hwg : periodicWeakGrad (fun x ↦ vk k x - v x) =ᵐ[torusMeasure 1]
          fun x ↦ periodicMollify (δk k) hδ (periodicWeakGrad v) x - periodicWeakGrad v x := by
        have hs1 := periodicWeakGrad_sub_ae_eq hvk_W1 hv_W1
        have hm_cd : IsPeriodicContDiff 1 (vk k) :=
          (isPeriodicContDiff_periodicMollify hδ hv_int).of_le (WithTop.coe_le_coe.mpr le_top)
        have hs_cd := hm_cd.hasPeriodicWeakGrad.periodicWeakGrad_ae_eq
        have hgm := gradient_periodicMollify_eq hδ hv_W1.hasPeriodicWeakGrad
        filter_upwards [hs1, hs_cd] with x hx1 hxc
        change periodicWeakGrad (fun y ↦ vk k y - v y) x = _
        rw [hx1, hxc, hgm]
      rw [periodicW1pNorm_def, eLpNorm_congr_ae hwg]
    have hη_L4_diff : Tendsto (fun k ↦
        eLpNorm (fun x ↦ ηk k x - η x) (ENNReal.ofReal 4) (torusMeasure 1)) atTop (𝓝 0) := by
      have heq_f : ∀ k, (fun x ↦ ηk k x - η x) =
          fun x ↦ periodicMollify (δk k) (by positivity) ηsub x - ηsub x := fun k ↦ by
        funext x; dsimp [ηk, ηsub]; ring
      simp_rw [heq_f]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by
          have h0 := tendsto_inv_add_two_periodicMollify (p := ENNReal.ofReal 4)
            (by norm_num) ENNReal.ofReal_ne_top hηsub_W1.memLp
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0 |>.trans_eq
            (by rw [ENNReal.ofReal_zero]))
        (fun _ ↦ bot_le) (fun k ↦ ?_)
      have hm_le := (memLp_periodicMollify (by norm_num) (by positivity : 0 < δk k)
        hηsub_W1.memLp).sub hηsub_W1.memLp
      change _ ≤ ENNReal.ofReal (eLpNorm _ (ENNReal.ofReal 4) (torusMeasure 1)).toReal
      exact (ENNReal.ofReal_toReal hm_le.eLpNorm_lt_top.ne).ge
    have hDv_L4_diff : Tendsto (fun k ↦
        eLpNorm (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x)
          (ENNReal.ofReal 4) (torusMeasure 1)) atTop (𝓝 0) := by
      have heq_g : ∀ k, (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x) =
          fun x ↦ periodicMollify (δk k) (by positivity) (periodicWeakGrad v) x -
            periodicWeakGrad v x := fun k ↦ by
        have hgm :=
          gradient_periodicMollify_eq (δ := δk k) (by positivity) hv_W1.hasPeriodicWeakGrad
        funext x; rw [hgm]
      simp_rw [heq_g]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by
          have h0 := tendsto_inv_add_two_periodicMollify (p := ENNReal.ofReal 4)
            (by norm_num) ENNReal.ofReal_ne_top hv_W1.memLp_grad
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0 |>.trans_eq
            (by rw [ENNReal.ofReal_zero]))
        (fun _ ↦ bot_le) (fun k ↦ ?_)
      have hm_le := (memLp_periodicMollify (by norm_num) (by positivity : 0 < δk k)
        hv_W1.memLp_grad).sub hv_W1.memLp_grad
      change _ ≤ ENNReal.ofReal (eLpNorm _ (ENNReal.ofReal 4) (torusMeasure 1)).toReal
      exact (ENNReal.ofReal_toReal hm_le.eLpNorm_lt_top.ne).ge
    refine ⟨ηk, vk, ?_, hlim_η, hlim_v, ?_, ?_, ?_⟩
    · intro k
      refine ⟨h1_cd.add (isPeriodicContDiff_periodicMollify (by positivity) hηsub_int), fun x ↦ ?_,
        isPeriodicContDiff_periodicMollify (by positivity) hv_int⟩
      have hbd := periodicMollify_norm_le_of_eLpNorm_top (δ := δk k) (by positivity) (by norm_num)
        hηsub_int hηsub_top x
      dsimp [ηk]; linarith [(abs_le.mp hbd).1]
    · intro hv_W2
      exact tendsto_periodicMollify_W2p (by rw [hconj4]; norm_num) ENNReal.ofReal_ne_top hv_W2
    · let r' := ENNReal.ofReal (Real.conjExponent 4)
      have hr'_2 : r' ≤ ENNReal.ofReal 2 := hr'_le2
      have hr'_4 : r' ≤ ENNReal.ofReal 4 := by
        simpa [r', hconj4] using ENNReal.ofReal_le_ofReal (by norm_num : (4 / 3 : ℝ) ≤ 4)
      have h_sub_bound : ∀ k : ℕ,
          eLpNorm (fun x ↦ P.H x (∇ (vk k) x) (ηk k x) - P.H x (periodicWeakGrad v x) (η x))
            r' (torusMeasure 1) ≤
          eLpNorm (periodicWeakGrad v) (ENNReal.ofReal 4) (torusMeasure 1) *
              eLpNorm (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x) (ENNReal.ofReal 4)
                (torusMeasure 1) +
            eLpNorm (fun x ↦ ηk k x - η x) (ENNReal.ofReal 4) (torusMeasure 1) := by
        intro k
        have hδ : 0 < δk k := by positivity
        have hDvk_cd : IsPeriodicContDiff 0 (∇ (vk k)) :=
          ((isPeriodicContDiff_periodicMollify hδ hv_int).of_le
            (WithTop.coe_le_coe.mpr (by simp))).gradient_of_one.of_le bot_le
        have hDvk_L4 : MemLp (∇ (vk k)) (ENNReal.ofReal 4) (torusMeasure 1) :=
          hDvk_cd.memLp (ENNReal.ofReal 4)
        have hadd_L4 : MemLp (fun x ↦ ∇ (vk k) x + periodicWeakGrad v x)
            (ENNReal.ofReal 4) (torusMeasure 1) := hDvk_L4.add hDv_L4
        have hsub_L4 : MemLp (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x)
            (ENNReal.ofReal 4) (torusMeasure 1) := hDvk_L4.sub hDv_L4
        have hterm1 : MemLp (fun x ↦ (1 / 2 : ℝ) •
            innerSL ℝ (∇ (vk k) x + periodicWeakGrad v x) (∇ (vk k) x - periodicWeakGrad v x))
            r' (torusMeasure 1) :=
          ((memLp_bilin_of_holder (innerSL ℝ) h24 hadd_L4 hsub_L4).const_smul
            (1 / 2 : ℝ)).mono_exponent hr'_2
        have hterm2 : MemLp (fun x ↦ ηk k x - η x) r' (torusMeasure 1) :=
          ((((h1_cd.add (isPeriodicContDiff_periodicMollify hδ hηsub_int)).of_le bot_le).memLp
            _).sub hη_Lr).mono_exponent hr'_4
        have heqH : (fun x ↦ P.H x (∇ (vk k) x) (ηk k x) - P.H x (periodicWeakGrad v x) (η x)) =
            (fun x ↦ (1 / 2 : ℝ) • innerSL ℝ (∇ (vk k) x + periodicWeakGrad v x)
                (∇ (vk k) x - periodicWeakGrad v x)) -
              (fun x ↦ ηk k x - η x) := by
          funext x; dsimp [P, witStatProb]
          simp only [inner_add_left, inner_sub_right,
            real_inner_self_eq_norm_sq, real_inner_comm (periodicWeakGrad v x) (∇ (vk k) x)]
          ring
        rw [heqH]
        have htri : eLpNorm ((fun x ↦ (1 / 2 : ℝ) • innerSL ℝ (∇ (vk k) x + periodicWeakGrad v x)
              (∇ (vk k) x - periodicWeakGrad v x)) - fun x ↦ ηk k x - η x) r'
              (torusMeasure 1) ≤
            eLpNorm (fun x ↦ (1 / 2 : ℝ) • innerSL ℝ (∇ (vk k) x + periodicWeakGrad v x)
              (∇ (vk k) x - periodicWeakGrad v x)) r' (torusMeasure 1) +
            eLpNorm (fun x ↦ ηk k x - η x) r' (torusMeasure 1) :=
          eLpNorm_sub_le (by
            rw [show r' = ENNReal.ofReal (Real.conjExponent 4) from rfl, hconj4]
            norm_num)
        refine htri.trans (add_le_add ?_
          (eLpNorm_mono_exponent_torusMeasure hr'_4 hterm2.aestronglyMeasurable))
        refine (eLpNorm_mono_exponent_torusMeasure hr'_2 hterm1.aestronglyMeasurable).trans ?_
        have hsm : eLpNorm (fun x ↦ (1 / 2 : ℝ) • innerSL ℝ (∇ (vk k) x + periodicWeakGrad v x)
            (∇ (vk k) x - periodicWeakGrad v x)) (ENNReal.ofReal 2) (torusMeasure 1) =
            ENNReal.ofReal (1 / 2) * eLpNorm (fun x ↦ innerSL ℝ
              (∇ (vk k) x + periodicWeakGrad v x) (∇ (vk k) x - periodicWeakGrad v x))
              (ENNReal.ofReal 2) (torusMeasure 1) := by
          change eLpNorm ((1 / 2 : ℝ) • fun x ↦ innerSL ℝ (∇ (vk k) x + periodicWeakGrad v x)
            (∇ (vk k) x - periodicWeakGrad v x)) (ENNReal.ofReal 2) (torusMeasure 1) = _
          rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num)]
        rw [hsm]
        have hbil := eLpNorm_bilin_ennreal_le (innerSL ℝ) h24 hadd_L4 hsub_L4
        have h1_le : ‖innerSL ℝ (E := Euc 1)‖ ≤ 1 := opNorm_innerSL_le (Euc 1)
        have hadd_le : eLpNorm (fun x ↦ ∇ (vk k) x + periodicWeakGrad v x) (ENNReal.ofReal 4)
            (torusMeasure 1) ≤
            2 * eLpNorm (periodicWeakGrad v) (ENNReal.ofReal 4) (torusMeasure 1) := by
          have ht : eLpNorm (fun x ↦ ∇ (vk k) x + periodicWeakGrad v x) (ENNReal.ofReal 4)
              (torusMeasure 1) ≤
              eLpNorm (∇ (vk k)) (ENNReal.ofReal 4) (torusMeasure 1) +
                eLpNorm (periodicWeakGrad v) (ENNReal.ofReal 4) (torusMeasure 1) :=
            eLpNorm_add_le (f := ∇ (vk k)) (g := periodicWeakGrad v) (by norm_num)
          have hcon : eLpNorm (∇ (vk k)) (ENNReal.ofReal 4) (torusMeasure 1) ≤
              eLpNorm (periodicWeakGrad v) (ENNReal.ofReal 4) (torusMeasure 1) := by
            rw [gradient_periodicMollify_eq hδ hv_W1.hasPeriodicWeakGrad]
            exact eLpNorm_periodicMollify_le (by norm_num) hδ hv_W1.memLp_grad
          calc eLpNorm (fun x ↦ ∇ (vk k) x + periodicWeakGrad v x) _ _
              ≤ eLpNorm (∇ (vk k)) _ _ + eLpNorm (periodicWeakGrad v) _ _ := ht
            _ ≤ eLpNorm (periodicWeakGrad v) _ _ + eLpNorm (periodicWeakGrad v) _ _ :=
                add_le_add hcon le_rfl
            _ = 2 * eLpNorm (periodicWeakGrad v) _ _ := (two_mul _).symm
        calc ENNReal.ofReal (1 / 2) * eLpNorm (fun x ↦ innerSL ℝ
                (∇ (vk k) x + periodicWeakGrad v x) (∇ (vk k) x - periodicWeakGrad v x))
                (ENNReal.ofReal 2) (torusMeasure 1)
            ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal ‖innerSL ℝ (E := Euc 1)‖ *
                eLpNorm (fun x ↦ ∇ (vk k) x + periodicWeakGrad v x) _ _ *
                eLpNorm (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x) _ _) :=
              mul_le_mul_of_nonneg_left hbil bot_le
          _ ≤ ENNReal.ofReal (1 / 2) * (1 *
                (2 * eLpNorm (periodicWeakGrad v) (ENNReal.ofReal 4) (torusMeasure 1)) *
                eLpNorm (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x) _ _) := by
              have h1e : ENNReal.ofReal ‖innerSL ℝ (E := Euc 1)‖ ≤ 1 := by
                simpa using ENNReal.ofReal_le_ofReal h1_le
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul' h1e hadd_le) bot_le) bot_le
          _ = (ENNReal.ofReal (1 / 2) * 2) *
                eLpNorm (periodicWeakGrad v) (ENNReal.ofReal 4) (torusMeasure 1) *
                eLpNorm (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x) _ _ := by ring
          _ = eLpNorm (periodicWeakGrad v) (ENNReal.ofReal 4) (torusMeasure 1) *
                eLpNorm (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x) _ _ := by
              have hh2 : ENNReal.ofReal (1 / 2) * (2 : ℝ≥0∞) = 1 := by
                rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
                norm_num
              rw [hh2, one_mul]
      have h_rhs_lim : Tendsto (fun k ↦
          eLpNorm (periodicWeakGrad v) (ENNReal.ofReal 4) (torusMeasure 1) *
              eLpNorm (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x) (ENNReal.ofReal 4)
                (torusMeasure 1) +
            eLpNorm (fun x ↦ ηk k x - η x) (ENNReal.ofReal 4) (torusMeasure 1)) atTop (𝓝 0) := by
        have hm := ENNReal.Tendsto.const_mul hDv_L4_diff (Or.inr hDv_L4.eLpNorm_lt_top.ne)
        rw [mul_zero] at hm
        simpa using hm.add hη_L4_diff
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs_lim
        (fun _ ↦ bot_le) h_sub_bound
    · let r' := ENNReal.ofReal (Real.conjExponent 4)
      have hr'_2 : r' ≤ ENNReal.ofReal 2 := by simpa [r'] using hr'_le2
      have h_sub_bound : ∀ k : ℕ,
          eLpNorm (fun x ↦ ηk k x • P.gradP x (∇ (vk k) x) (ηk k x) -
              η x • P.gradP x (periodicWeakGrad v x) (η x)) r' (torusMeasure 1) ≤
          eLpNorm (fun x ↦ ηk k x - η x) (ENNReal.ofReal 4) (torusMeasure 1) *
              eLpNorm (periodicWeakGrad v) (ENNReal.ofReal 4) (torusMeasure 1) +
            eLpNorm η (ENNReal.ofReal 4) (torusMeasure 1) *
              eLpNorm (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x) (ENNReal.ofReal 4)
                (torusMeasure 1) := by
        intro k
        have hδ : 0 < δk k := by positivity
        have hDvk_cd : IsPeriodicContDiff 0 (∇ (vk k)) :=
          ((isPeriodicContDiff_periodicMollify hδ hv_int).of_le
            (WithTop.coe_le_coe.mpr (by simp))).gradient_of_one.of_le bot_le
        have hDvk_L4 : MemLp (∇ (vk k)) (ENNReal.ofReal 4) (torusMeasure 1) :=
          hDvk_cd.memLp (ENNReal.ofReal 4)
        have hηk_L4 : MemLp (ηk k) (ENNReal.ofReal 4) (torusMeasure 1) :=
          ((h1_cd.add (isPeriodicContDiff_periodicMollify hδ hηsub_int)).of_le bot_le).memLp _
        have hterm1 : MemLp (fun x ↦ ContinuousLinearMap.lsmul ℝ ℝ (ηk k x - η x) (∇ (vk k) x))
            r' (torusMeasure 1) :=
          (memLp_bilin_of_holder (ContinuousLinearMap.lsmul ℝ ℝ) h24
            (hηk_L4.sub hη_Lr) hDvk_L4).mono_exponent hr'_2
        have hterm2 : MemLp (fun x ↦ ContinuousLinearMap.lsmul ℝ ℝ (η x)
            (∇ (vk k) x - periodicWeakGrad v x)) r' (torusMeasure 1) :=
          (memLp_bilin_of_holder (ContinuousLinearMap.lsmul ℝ ℝ) h24
            hη_Lr (hDvk_L4.sub hDv_L4)).mono_exponent hr'_2
        have heqG : (fun x ↦ ηk k x • P.gradP x (∇ (vk k) x) (ηk k x) -
              η x • P.gradP x (periodicWeakGrad v x) (η x)) =
            (fun x ↦ ContinuousLinearMap.lsmul ℝ ℝ (ηk k x - η x) (∇ (vk k) x)) +
              (fun x ↦ ContinuousLinearMap.lsmul ℝ ℝ (η x)
                (∇ (vk k) x - periodicWeakGrad v x)) := by
          funext x; dsimp only [P]
          simp only [wit_gradP, ContinuousLinearMap.lsmul_apply, Pi.add_apply]
          rw [sub_smul, smul_sub]; abel
        rw [heqG]
        have htri := eLpNorm_add_le (p := r') (μ := torusMeasure 1)
          (f := fun x ↦ ContinuousLinearMap.lsmul ℝ ℝ (ηk k x - η x) (∇ (vk k) x))
          (g := fun x ↦ ContinuousLinearMap.lsmul ℝ ℝ (η x) (∇ (vk k) x - periodicWeakGrad v x))
          (by rw [show r' = ENNReal.ofReal (Real.conjExponent 4) from rfl, hconj4]; norm_num)
        refine htri.trans (add_le_add ?_ ?_)
        · refine (eLpNorm_mono_exponent_torusMeasure hr'_2 hterm1.aestronglyMeasurable).trans ?_
          have hb := eLpNorm_bilin_ennreal_le (ContinuousLinearMap.lsmul ℝ ℝ) h24
            (hηk_L4.sub hη_Lr) hDvk_L4
          have h1_le : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Euc 1)‖ ≤ 1 := opNorm_lsmul_le (Euc 1)
          have hcon : eLpNorm (∇ (vk k)) (ENNReal.ofReal 4) (torusMeasure 1) ≤
              eLpNorm (periodicWeakGrad v) (ENNReal.ofReal 4) (torusMeasure 1) := by
            rw [gradient_periodicMollify_eq hδ hv_W1.hasPeriodicWeakGrad]
            exact eLpNorm_periodicMollify_le (by norm_num) hδ hv_W1.memLp_grad
          calc eLpNorm _ (ENNReal.ofReal 2) (torusMeasure 1)
              ≤ ENNReal.ofReal ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Euc 1)‖ *
                  eLpNorm (fun x ↦ ηk k x - η x) _ _ * eLpNorm (∇ (vk k)) _ _ := hb
            _ ≤ 1 * eLpNorm (fun x ↦ ηk k x - η x) _ _ *
                  eLpNorm (periodicWeakGrad v) _ _ := by
                have h1e : ENNReal.ofReal ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Euc 1)‖ ≤ 1 := by
                  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1_le
                exact mul_le_mul' (mul_le_mul_of_nonneg_right h1e bot_le) hcon
            _ = _ := by rw [one_mul]
        · refine (eLpNorm_mono_exponent_torusMeasure hr'_2 hterm2.aestronglyMeasurable).trans ?_
          have hb := eLpNorm_bilin_ennreal_le (ContinuousLinearMap.lsmul ℝ ℝ) h24
            hη_Lr (hDvk_L4.sub hDv_L4)
          have h1_le : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Euc 1)‖ ≤ 1 := opNorm_lsmul_le (Euc 1)
          calc eLpNorm _ (ENNReal.ofReal 2) (torusMeasure 1)
              ≤ ENNReal.ofReal ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Euc 1)‖ *
                  eLpNorm η _ _ * eLpNorm (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x) _ _ := hb
            _ ≤ 1 * eLpNorm η _ _ *
                  eLpNorm (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x) _ _ := by
                have h1e : ENNReal.ofReal ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Euc 1)‖ ≤ 1 := by
                  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1_le
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1e bot_le) bot_le
            _ = _ := by rw [one_mul]
      have h_rhs_lim : Tendsto (fun k ↦
          eLpNorm (fun x ↦ ηk k x - η x) (ENNReal.ofReal 4) (torusMeasure 1) *
              eLpNorm (periodicWeakGrad v) (ENNReal.ofReal 4) (torusMeasure 1) +
            eLpNorm η (ENNReal.ofReal 4) (torusMeasure 1) *
              eLpNorm (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x) (ENNReal.ofReal 4)
                (torusMeasure 1)) atTop (𝓝 0) := by
        have hm1 := ENNReal.Tendsto.mul_const hη_L4_diff (Or.inr hDv_L4.eLpNorm_lt_top.ne)
        have hm2 := ENNReal.Tendsto.const_mul hDv_L4_diff (Or.inr hη_Lr.eLpNorm_lt_top.ne)
        rw [zero_mul] at hm1; rw [mul_zero] at hm2
        simpa using hm1.add hm2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs_lim
        (fun _ ↦ bot_le) h_sub_bound
  have hstrong : IsStationaryStrongSol P 4 4 m u := by
    refine ⟨hm_W1, hu_W1, ae_of_all _ fun _ ↦ zero_lt_one, ?_, ?_, ?_, ?_⟩
    · refine (integrable_const (-1 : ℝ)).congr ?_
      filter_upwards [hu_wg] with x hx
      dsimp [P, witStatProb, m]; rw [hx]; norm_num
    · refine (integrable_zero (Euc 1) (Euc 1) (torusMeasure 1)).congr ?_
      filter_upwards [hu_wg] with x hx
      dsimp [P]; rw [wit_gradP, hx]; simp
    · intro φ hφ
      have hcongr : ∫ x in unitCube 1, (-u x * φ x + u x * Δ (fun y ↦ P.a y * φ y) x -
          P.H x (periodicWeakGrad u x) (m x) * φ x) = ∫ x in unitCube 1, Δ φ x := by
        refine integral_congr_ae ?_
        filter_upwards [hu_wg] with x hx
        dsimp [P, witStatProb, m, u] at hx ⊢
        rw [hx]; simp
      rw [hcongr]
      exact integral_laplacian_unitCube_eq_zero (hφ.of_le (WithTop.coe_le_coe.mpr (by simp)))
    · intro ψ hψ
      have hcongr : ∫ x in unitCube 1, ((m x - 1) * ψ x - (P.a x * m x) * Δ ψ x +
          ⟪m x • P.gradP x (periodicWeakGrad u x) (m x), ∇ ψ x⟫_ℝ) =
          - ∫ x in unitCube 1, Δ ψ x := by
        rw [← integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [hu_wg] with x hx
        dsimp [P, m] at hx ⊢
        rw [wit_gradP, hx, one_smul, inner_zero_left]
        dsimp [witStatProb]; ring
      rw [hcongr, integral_laplacian_unitCube_eq_zero
        (hψ.of_le (WithTop.coe_le_coe.mpr (by simp))), neg_zero]
  have hw : IsStationaryWeakSol P 4 4 m u := by
    refine ⟨hm_W1.memLp, hu_W1, ae_of_all _ fun _ ↦ zero_le_one, ?_⟩
    intro η v hη hη_mem hv
    have hη1 := hη.of_le (WithTop.coe_le_coe.mpr (by simp : (1 : ℕ∞) ≤ ⊤))
    have hv1 := hv.of_le (WithTop.coe_le_coe.mpr (by simp : (1 : ℕ∞) ≤ ⊤))
    have hη2 := hη.of_le (WithTop.coe_le_coe.mpr (by simp : (2 : ℕ∞) ≤ ⊤))
    have hv2 := hv.of_le (WithTop.coe_le_coe.mpr (by simp : (2 : ℕ∞) ≤ ⊤))
    have hv3 := hv.of_le (WithTop.coe_le_coe.mpr (by simp : (3 : ℕ∞) ≤ ⊤))
    have hη0 := hη.of_le bot_le
    have hv0 := hv.of_le bot_le
    have hη11 : IsPeriodicContDiff ((1 : WithTop ℕ∞) + 1) η := by
      rw [one_add_one_eq_two]; exact hη2
    have hv11 : IsPeriodicContDiff ((1 : WithTop ℕ∞) + 1) v := by
      rw [one_add_one_eq_two]; exact hv2
    have hη02 : IsPeriodicContDiff ((0 : WithTop ℕ∞) + 2) η := by simpa using hη2
    have hv02 : IsPeriodicContDiff ((0 : WithTop ℕ∞) + 2) v := by simpa using hv2
    have hη01 : IsPeriodicContDiff ((0 : WithTop ℕ∞) + 1) η := by simpa using hη1
    have hv01 : IsPeriodicContDiff ((0 : WithTop ℕ∞) + 1) v := by simpa using hv1
    have hη_mem' : ∀ x, η x ∈ P.E.set := hη_mem
    have hibp_v := (hv1.sub ⟨contDiff_const, IsUnitPeriodic.const 1⟩).hasPeriodicWeakGrad
      |>.integral_inner_eq_neg_mul_spatialDiv
      (hη11.gradient_periodic.add (P.isPeriodicContDiff_comp_mul_gradP hη2 hη_mem' hv3))
    have hibp_η := hη1.hasPeriodicWeakGrad.integral_inner_eq_neg_mul_spatialDiv
      hv11.gradient_periodic
    have hlap_v0 : ∫ x in unitCube 1, Δ v x = 0 := integral_laplacian_unitCube_eq_zero hv2
    have hDv_1 : ∇ (fun y ↦ v y - 1) = ∇ v := by
      funext y; simp only [gradient, fderiv_sub_const]
    have hdiv1 : ∀ y, spatialDiv (fun z ↦ ∇ η z + η z • P.gradP z (∇ v z) (η z)) y =
        Δ η y + spatialDiv (fun z ↦ η z • P.gradP z (∇ v z) (η z)) y := by
      intro y; rw [← spatialDiv_gradient_eq_laplacian hη2.1 y]
      simp only [spatialDiv_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ partialDeriv_add i
        ((hη11.gradient_periodic.proj i).1.differentiable one_ne_zero y)
        (((P.isPeriodicContDiff_comp_mul_gradP hη2 hη_mem' hv3).proj i).1.differentiable
          one_ne_zero y)
    have hdiv_v : ∀ y, spatialDiv (∇ v) y = Δ v y :=
      fun y ↦ spatialDiv_gradient_eq_laplacian hv2.1 y
    have h_pos_pt : ∀ x, 0 ≤ (η x - 1) ^ 2 + ((η x + 1) / 2) * ‖∇ v x‖ ^ 2 := fun x ↦ by
      have hx : 0 < η x := hη_mem x
      positivity
    have hint_pos : 0 ≤ ∫ x in unitCube 1, ((η x - 1) ^ 2 + ((η x + 1) / 2) * ‖∇ v x‖ ^ 2) :=
      integral_nonneg h_pos_pt
    have hη_lap_int : Integrable (fun x ↦ (η x - 1) * Δ v x) (torusMeasure 1) := by
      simpa only [smul_eq_mul] using integrable_smul_periodicContDiff
        ((hη0.sub ⟨contDiff_const, IsUnitPeriodic.const 1⟩).integrable) hv02.laplacian_periodic
    have hv_div_int : Integrable (fun x ↦ (v x - 1) *
        (Δ η x + spatialDiv (fun y ↦ η y • P.gradP y (∇ v y) (η y)) x)) (torusMeasure 1) := by
      simpa only [smul_eq_mul] using integrable_smul_periodicContDiff
        ((hv0.sub ⟨contDiff_const, IsUnitPeriodic.const 1⟩).integrable)
        (hη02.laplacian_periodic.add
          (P.isPeriodicContDiff_comp_mul_gradP hη2 hη_mem' hv3).spatialDiv_of_one)
    have h_in1_int : Integrable (fun x ↦ ⟪∇ v x, ∇ η x + η x • ∇ v x⟫_ℝ) (torusMeasure 1) :=
      integrable_inner_periodicContDiff (hv01.gradient_periodic.of_le bot_le |>.integrable)
        (hη01.gradient_periodic.add ⟨hη0.1.smul hv01.gradient_periodic.1, fun x k ↦ by
          dsimp only; rw [hη0.2 x k, hv01.gradient_periodic.2 x k]⟩)
    have h_in2_int : Integrable (fun x ↦ ⟪∇ η x, ∇ v x⟫_ℝ) (torusMeasure 1) :=
      integrable_inner_periodicContDiff (hη01.gradient_periodic.of_le bot_le |>.integrable)
        hv01.gradient_periodic
    have hlap_int : Integrable (Δ v) (torusMeasure 1) := hv02.laplacian_periodic.integrable
    have hibp_sum : ∫ x in unitCube 1, ((η x - 1) * Δ v x - (v x - 1) *
        (Δ η x + spatialDiv (fun y ↦ η y • P.gradP y (∇ v y) (η y)) x)) =
        ∫ x in unitCube 1, (η x * ‖∇ v x‖ ^ 2) := by
      have h1_eq : ∫ x in unitCube 1, (η x - 1) * Δ v x =
          - ∫ x in unitCube 1, ⟪∇ η x, ∇ v x⟫_ℝ := by
        have hsp : (fun x ↦ (η x - 1) * Δ v x) = fun x ↦ η x * Δ v x - Δ v x := by
          funext x; ring
        have hηΔ : Integrable (fun x ↦ η x * Δ v x) (torusMeasure 1) := by
          simpa only [smul_eq_mul] using integrable_smul_periodicContDiff hη0.integrable
            hv02.laplacian_periodic
        have hs := integral_sub hηΔ hlap_int
        change ∫ x in unitCube 1, η x * Δ v x - Δ v x =
          (∫ x in unitCube 1, η x * Δ v x) - ∫ x in unitCube 1, Δ v x at hs
        rw [hsp, hs, hlap_v0, sub_zero]
        have h2_eq : ∫ x in unitCube 1, ⟪∇ η x, ∇ v x⟫_ℝ = - ∫ x in unitCube 1, η x * Δ v x := by
          simpa [hdiv_v, hη1.periodicWeakGrad_ae_eq] using hibp_η
        linarith
      have h2_eq : - ∫ x in unitCube 1, (v x - 1) *
          (Δ η x + spatialDiv (fun y ↦ η y • P.gradP y (∇ v y) (η y)) x) =
          ∫ x in unitCube 1, ⟪∇ v x, ∇ η x + η x • ∇ v x⟫_ℝ := by
        have hsp := hibp_v
        simp_rw [hdiv1] at hsp
        dsimp only [P] at hsp ⊢
        simp_rw [wit_gradP] at hsp ⊢
        have hle : ∫ x in unitCube 1, ⟪∇ (fun x ↦ v x - 1) x, ∇ η x + η x • ∇ v x⟫_ℝ =
            ∫ x in unitCube 1, ⟪∇ v x, ∇ η x + η x • ∇ v x⟫_ℝ := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          change ⟪∇ (fun y ↦ v y - 1) x, _⟫_ℝ = _
          rw [hDv_1]
        linarith only [hsp, hle]
      have hs := integral_sub hη_lap_int hv_div_int
      change ∫ x in unitCube 1, ((η x - 1) * Δ v x - (v x - 1) *
          (Δ η x + spatialDiv (fun y ↦ η y • P.gradP y (∇ v y) (η y)) x)) =
          (∫ x in unitCube 1, (η x - 1) * Δ v x) - ∫ x in unitCube 1, (v x - 1) *
            (Δ η x + spatialDiv (fun y ↦ η y • P.gradP y (∇ v y) (η y)) x) at hs
      rw [hs, h1_eq, sub_eq_add_neg, h2_eq]
      have h3 : ∫ x in unitCube 1, (-(⟪∇ η x, ∇ v x⟫_ℝ) + ⟪∇ v x, ∇ η x + η x • ∇ v x⟫_ℝ) =
          ∫ x in unitCube 1, η x * ‖∇ v x‖ ^ 2 := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          real_inner_comm (∇ η x) (∇ v x)]
        ring
      have h4_eq := integral_add h_in2_int.neg h_in1_int
      simp only [Pi.neg_apply] at h4_eq
      rw [integral_neg] at h4_eq
      change ∫ x in unitCube 1, (-⟪∇ η x, ∇ v x⟫_ℝ + ⟪∇ v x, ∇ η x + η x • ∇ v x⟫_ℝ) =
        (-∫ x in unitCube 1, ⟪∇ η x, ∇ v x⟫_ℝ) +
          ∫ x in unitCube 1, ⟪∇ v x, ∇ η x + η x • ∇ v x⟫_ℝ at h4_eq
      linarith only [h3, h4_eq]
    have hDv_sq : IsPeriodicContDiff 0 (fun x ↦ ‖∇ v x‖ ^ 2) := by
      have heq : (fun x ↦ ‖∇ v x‖ ^ 2) = fun x ↦ ⟪∇ v x, ∇ v x⟫_ℝ := by
        funext x; rw [real_inner_self_eq_norm_sq]
      rw [heq]
      exact ⟨hv01.gradient_periodic.1.inner ℝ hv01.gradient_periodic.1,
        fun x k ↦ by dsimp only; rw [hv01.gradient_periodic.2 x k]⟩
    have hpos_int : Integrable (fun x ↦ (η x - 1) ^ 2 + ((η x + 1) / 2) * ‖∇ v x‖ ^ 2)
        (torusMeasure 1) := by
      have hsq : (fun x ↦ (η x - 1) ^ 2 + ((η x + 1) / 2) * ‖∇ v x‖ ^ 2) =
          fun x ↦ (η x - 1) * (η x - 1) + ((η x + 1) / 2) * ‖∇ v x‖ ^ 2 := by
        funext x; ring
      rw [hsq]
      have hηm1 : IsPeriodicContDiff 0 (fun x ↦ η x - 1) :=
        hη0.sub ⟨contDiff_const, IsUnitPeriodic.const 1⟩
      have hηp1 : IsPeriodicContDiff 0 (fun x ↦ η x + 1) :=
        hη0.add ⟨contDiff_const, IsUnitPeriodic.const 1⟩
      have hηp2 : IsPeriodicContDiff 0 (fun x ↦ (η x + 1) / 2) :=
        ⟨hηp1.1.div_const 2, fun x k ↦ by dsimp only; rw [hη.2 x k]⟩
      exact ((hηm1.mul hηm1).add (hηp2.mul hDv_sq)).integrable
    have hηDv2_int : Integrable (fun x ↦ η x * ‖∇ v x‖ ^ 2) (torusMeasure 1) :=
      (hη0.mul hDv_sq).integrable
    have heq_main : ∫ x in unitCube 1, ((η x - 1) ^ 2 + ((η x + 1) / 2) * ‖∇ v x‖ ^ 2) =
        ∫ x in unitCube 1,
          ((η x - m x) * (-v x + P.a x * Δ v x - P.H x (∇ v x) (η x)) +
            (v x - u x) * (η x - 1 - Δ (fun y ↦ P.a y * η y) x -
              spatialDiv (fun y ↦ η y • P.gradP y (∇ v y) (η y)) x)) := by
      have hdiff_zero : ∫ x in unitCube 1, ((η x - 1) * Δ v x - (v x - 1) *
          (Δ η x + spatialDiv (fun y ↦ η y • P.gradP y (∇ v y) (η y)) x) - η x * ‖∇ v x‖ ^ 2) =
          0 := by
        have hs := integral_sub (hη_lap_int.sub hv_div_int) hηDv2_int
        simp only [Pi.sub_apply] at hs
        change ∫ x in unitCube 1, _ = (∫ x in unitCube 1, _) - ∫ x in unitCube 1, _ at hs
        rw [hs, hibp_sum, sub_self]
      have hd := integral_add hpos_int ((hη_lap_int.sub hv_div_int).sub hηDv2_int)
      simp only [Pi.sub_apply] at hd
      change ∫ x in unitCube 1, _ = (∫ x in unitCube 1, _) + ∫ x in unitCube 1, _ at hd
      rw [hdiff_zero, add_zero] at hd
      rw [← hd]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp [P, witStatProb, m, u]
      have h1_mul : (fun y ↦ (1 : ℝ) * η y) = η := funext fun _ ↦ one_mul _
      rw [h1_mul]
      change ((η x - 1) ^ 2 + (η x + 1) / 2 * ‖∇ v x‖ ^ 2) +
          (((η x - 1) * Δ v x - (v x - 1) * (Δ η x +
            spatialDiv (fun y ↦ η y • P.gradP y (∇ v y) (η y)) x)) - η x * ‖∇ v x‖ ^ 2) =
        (η x - 1) * (-v x + 1 * Δ v x - (‖∇ v x‖ ^ 2 / 2 - η x)) +
          (v x - 1) * (η x - 1 - Δ η x -
            spatialDiv (fun y ↦ η y • P.gradP y (∇ v y) (η y)) x)
      ring
    linarith
  exact ⟨P, 4, 4, 4, 4, m, u, m, u, h1, h2, h4, h10, h9, h12, h13, hstrong, hw⟩

end Witness

end Papers.arxiv_2604_00681
