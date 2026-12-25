module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Sharp Spectral Moments for Absolutely PPT Qutrit-Qudit States",
Hexagon 2612.05292v1 (2026), https://hexagonmath.org/2612.05292v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/appt-spectral-moments/tree/dbaa12c30323a2c845c8b9e7432143196b185ff9
-/

public import Papers.appt_spectral_moments.Defs
public import Papers.appt_spectral_moments.Order2Master
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic

/-!
# SwitchingBase

Part of the Lean 4 formalization of `other/appt-spectral-moments` (Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open scoped BigOperators
open Filter Topology

/-! ### 1. Exact Continuous Unimodality & Envelope `G(p)` for the Ratio-Two Family -/

/-- Scaled ratio-two moment `g_p(x) = d^{p-1} F_p(d, x d) = (1 + (2^p - 1) x) / (1 + x)^p`. -/
noncomputable def gRatio (p x : ℝ) : ℝ :=
  (1 + ((2 : ℝ) ^ p - 1) * x) / (1 + x) ^ p

/-- Exact continuous maximizer `x_*(p) = (2^p - 1 - p) / ((p - 1) (2^p - 1))`. -/
noncomputable def xStar (p : ℝ) : ℝ :=
  ((2 : ℝ) ^ p - 1 - p) / ((p - 1) * ((2 : ℝ) ^ p - 1))

/-- Exact continuous envelope `G(p) = (p-1)^{p-1} (2^p - 1)^p / (p^p (2^p - 2)^{p-1})`. -/
noncomputable def GEnv (p : ℝ) : ℝ :=
  (p - 1) ^ (p - 1) * ((2 : ℝ) ^ p - 1) ^ p / (p ^ p * ((2 : ℝ) ^ p - 2) ^ (p - 1))

theorem two_rpow_gt_two {p : ℝ} (hp : 1 < p) : (2 : ℝ) < (2 : ℝ) ^ p := by
  have h1 : (2 : ℝ) ^ (1 : ℝ) < (2 : ℝ) ^ p :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp
  simpa using h1

theorem two_rpow_gt_add_one {p : ℝ} (hp : 1 < p) : p + 1 < (2 : ℝ) ^ p := by
  have hsc : StrictConvexOn ℝ Set.univ (fun t : ℝ => (2 : ℝ) ^ t) := by
    have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    -- `fun t => (2:ℝ)^t = fun t => Real.exp (t * Real.log 2)`
    have heq : (fun t : ℝ => (2 : ℝ) ^ t) = fun t => Real.exp (Real.log 2 * t) := by
      funext t; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [heq]
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ hxy a b ha hb hab
    have hneq : Real.log 2 * x ≠ Real.log 2 * y := fun h => hxy (mul_left_cancel₀ hlog.ne' h)
    have hcomb : Real.log 2 * (a • x + b • y) = a • (Real.log 2 * x) + b • (Real.log 2 * y) := by
      simp [smul_eq_mul]; ring
    dsimp only
    rw [hcomb]
    exact strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hneq ha hb hab
  have hp0 : 0 < p := by linarith
  have ha : 0 < (p - 1) / p := div_pos (by linarith) hp0
  have hb : 0 < 1 / p := div_pos one_pos hp0
  have hab : (p - 1) / p + 1 / p = 1 := by field_simp [hp0.ne']; ring
  have hpt := hsc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ p) (ne_of_lt hp0) ha hb hab
  have harg : ((p - 1) / p) • (0 : ℝ) + (1 / p) • p = 1 := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    field_simp [hp0.ne']
  rw [harg] at hpt
  simp only [Real.rpow_one, Real.rpow_zero, smul_eq_mul, mul_one] at hpt
  have hmul := mul_lt_mul_of_pos_left hpt hp0
  field_simp [hp0.ne'] at hmul
  linarith

/-- Weighted AM-GM proof of the exact continuous upper bound `g_p(x) ≤ G(p)`
for EVERY real `p > 1` and EVERY `x ≥ 0`! -/
theorem gRatio_le_GEnv {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) : gRatio p x ≤ GEnv p := by
  set c : ℝ := (2 : ℝ) ^ p - 1
  have hc1 : 1 < c := by dsimp [c]; linarith [two_rpow_gt_two hp]
  have hc_pos : 0 < c := by linarith
  have hcm1_pos : 0 < c - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hpm1_pos : 0 < p - 1 := by linarith
  have h1x_pos : 0 < 1 + x := by linarith
  have h1cx_pos : 0 < 1 + c * x := by nlinarith
  -- Weighted AM-GM with weights `(p-1)/p` and `1/p` on `A = (c-1)/(p-1)` and `B = 1 + c*x`.
  set A : ℝ := (c - 1) / (p - 1)
  set B : ℝ := 1 + c * x
  have hA_pos : 0 < A := div_pos hcm1_pos hpm1_pos
  have hB_pos : 0 < B := h1cx_pos
  have hw1 : 0 ≤ (p - 1) / p := div_nonneg hpm1_pos.le hp0.le
  have hw2 : 0 ≤ 1 / p := div_nonneg zero_le_one hp0.le
  have hwsum : (p - 1) / p + 1 / p = 1 := by field_simp [hp0.ne']; ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hA_pos.le hB_pos.le hwsum
  have hmean : (p - 1) / p * A + 1 / p * B = c * (1 + x) / p := by
    dsimp [A, B]; field_simp [hp0.ne', hpm1_pos.ne']; ring
  rw [hmean] at hamgm
  -- Raise both sides to the positive power `p`.
  have hpow := Real.rpow_le_rpow (by positivity) hamgm hp0.le
  rw [Real.mul_rpow (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg hB_pos.le _),
      ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hB_pos.le,
      div_mul_cancel₀ _ hp0.ne', div_mul_cancel₀ _ hp0.ne', Real.rpow_one] at hpow
  rw [Real.div_rpow (mul_nonneg hc_pos.le h1x_pos.le) hp0.le,
      Real.mul_rpow hc_pos.le h1x_pos.le] at hpow
  -- Unfold `A^(p-1) = (c-1)^(p-1) / (p-1)^(p-1)` and rearrange!
  have hApow : A ^ (p - 1) = (c - 1) ^ (p - 1) / (p - 1) ^ (p - 1) :=
    Real.div_rpow hcm1_pos.le hpm1_pos.le _
  rw [hApow] at hpow
  dsimp only [gRatio, GEnv]
  have hc_eq : (2 : ℝ) ^ p - 1 = c := rfl
  have hcm1_eq : (2 : ℝ) ^ p - 2 = c - 1 := by dsimp [c]; ring
  rw [hc_eq, hcm1_eq]
  have hden1 : 0 < (1 + x) ^ p := Real.rpow_pos_of_pos h1x_pos p
  have hden2 : 0 < p ^ p * (c - 1) ^ (p - 1) :=
    mul_pos (Real.rpow_pos_of_pos hp0 p) (Real.rpow_pos_of_pos hcm1_pos (p - 1))
  have hpm1_pow_pos : 0 < (p - 1) ^ (p - 1) := Real.rpow_pos_of_pos hpm1_pos (p - 1)
  have hpp_pos : 0 < p ^ p := Real.rpow_pos_of_pos hp0 p
  rw [div_le_div_iff₀ hden1 hden2]
  -- Goal: `(1 + c * x) * (p^p * (c-1)^(p-1)) ≤ (p-1)^(p-1) * c^p * (1 + x)^p`
  have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg hpm1_pow_pos.le hpp_pos.le)
  have hL : (p - 1) ^ (p - 1) * p ^ p * ((c - 1) ^ (p - 1) / (p - 1) ^ (p - 1) * B) =
      B * (p ^ p * (c - 1) ^ (p - 1)) := by
    field_simp [hpm1_pow_pos.ne']
  have hR : (p - 1) ^ (p - 1) * p ^ p * (c ^ p * (1 + x) ^ p / p ^ p) =
      (p - 1) ^ (p - 1) * c ^ p * (1 + x) ^ p := by
    field_simp [hpp_pos.ne']
  rw [hL, hR] at hmul
  exact hmul

/-- Exact attainment `g_p(x_*(p)) = G(p)` for every real `p > 1`. -/
theorem gRatio_xStar_eq_GEnv {p : ℝ} (hp : 1 < p) : gRatio p (xStar p) = GEnv p := by
  set c : ℝ := (2 : ℝ) ^ p - 1
  have hc1 : 1 < c := by dsimp [c]; linarith [two_rpow_gt_two hp]
  have hc_pos : 0 < c := by linarith
  have hcm1_pos : 0 < c - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hpm1_pos : 0 < p - 1 := by linarith
  dsimp only [gRatio, xStar, GEnv]
  have hc_eq : (2 : ℝ) ^ p - 1 = c := rfl
  have hcm1_eq : (2 : ℝ) ^ p - 2 = c - 1 := by dsimp [c]; ring
  have hcp_eq : (2 : ℝ) ^ p - 1 - p = c - p := by dsimp [c]
  rw [hc_eq, hcm1_eq, hcp_eq]
  have hnum : 1 + c * ((c - p) / ((p - 1) * c)) = (c - 1) / (p - 1) := by
    field_simp [hpm1_pos.ne', hc_pos.ne']; ring
  have hden : 1 + (c - p) / ((p - 1) * c) = (p * (c - 1)) / ((p - 1) * c) := by
    field_simp [hpm1_pos.ne', hc_pos.ne']; ring
  rw [hnum, hden,
      Real.div_rpow (mul_nonneg hp0.le hcm1_pos.le) (mul_nonneg hpm1_pos.le hc_pos.le),
      Real.mul_rpow hp0.le hcm1_pos.le,
      Real.mul_rpow hpm1_pos.le hc_pos.le]
  have hsplit_cm1 : (c - 1) ^ p = (c - 1) * (c - 1) ^ (p - 1) := by
    calc (c - 1) ^ p = (c - 1) ^ (1 + (p - 1)) := by congr 1; ring
    _ = (c - 1) ^ (1 : ℝ) * (c - 1) ^ (p - 1) := Real.rpow_add hcm1_pos _ _
    _ = (c - 1) * (c - 1) ^ (p - 1) := by rw [Real.rpow_one]
  have hsplit_pm1 : (p - 1) ^ p = (p - 1) * (p - 1) ^ (p - 1) := by
    calc (p - 1) ^ p = (p - 1) ^ (1 + (p - 1)) := by congr 1; ring
    _ = (p - 1) ^ (1 : ℝ) * (p - 1) ^ (p - 1) := Real.rpow_add hpm1_pos _ _
    _ = (p - 1) * (p - 1) ^ (p - 1) := by rw [Real.rpow_one]
  rw [hsplit_cm1, hsplit_pm1]
  have h1 : (p : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hp0 p).ne'
  have h2 : (c - 1) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hcm1_pos (p - 1)).ne'
  have h3 : (p - 1) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hpm1_pos (p - 1)).ne'
  have h4 : c ^ p ≠ 0 := (Real.rpow_pos_of_pos hc_pos p).ne'
  field_simp [hpm1_pos.ne', hcm1_pos.ne', h1, h2, h3, h4]

theorem ratioMoment_eq_gRatio_div {d k : ℕ} {p : ℝ} (hd : 0 < d) :
    ratioMoment d k p = gRatio p ((k : ℝ) / (d : ℝ)) / (d : ℝ) ^ (p - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  dsimp only [ratioMoment, gRatio]
  have h1 : (d : ℝ) + (k : ℝ) = (d : ℝ) * (1 + (k : ℝ) / (d : ℝ)) := by
    field_simp [hd_pos.ne']
  rw [h1, Real.mul_rpow hd_pos.le (by positivity)]
  have hd_split : (d : ℝ) ^ p = (d : ℝ) * (d : ℝ) ^ (p - 1) := by
    calc (d : ℝ) ^ p = (d : ℝ) ^ (1 + (p - 1)) := by congr 1; ring
    _ = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (p - 1) := Real.rpow_add hd_pos _ _
    _ = (d : ℝ) * (d : ℝ) ^ (p - 1) := by rw [Real.rpow_one]
  rw [hd_split]
  have hdp1 : (d : ℝ) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
  have h1k : (1 + (k : ℝ) / (d : ℝ)) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  field_simp [hd_pos.ne', hdp1, h1k]
  ring

/-- Exact derivative of `gRatio p x = (1 + (2^p - 1) x) / (1 + x)^p` for `x ≥ 0`. -/
theorem hasDerivAt_gRatio {p x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (gRatio p)
      (((2 : ℝ) ^ p - 1 - p - (p - 1) * ((2 : ℝ) ^ p - 1) * x) / (1 + x) ^ (p + 1)) x := by
  have h1x : 0 < 1 + x := by linarith
  have hnum : HasDerivAt (fun t : ℝ => 1 + ((2 : ℝ) ^ p - 1) * t) ((2 : ℝ) ^ p - 1) x := by
    simpa using ((hasDerivAt_id x).const_mul ((2 : ℝ) ^ p - 1)).const_add 1
  have hden : HasDerivAt (fun t : ℝ => (1 + t) ^ p) (p * (1 + x) ^ (p - 1)) x := by
    have hbase : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    simpa [one_mul, mul_comm] using hbase.rpow_const (Or.inl h1x.ne')
  have hq := hnum.div hden (Real.rpow_pos_of_pos h1x p).ne'
  have hrew : (((2 : ℝ) ^ p - 1) * (1 + x) ^ p - (1 + ((2 : ℝ) ^ p - 1) * x) * (p * (1 +
    x) ^ (p - 1))) /
      ((1 + x) ^ p) ^ 2 =
      (((2 : ℝ) ^ p - 1 - p - (p - 1) * ((2 : ℝ) ^ p - 1) * x) / (1 + x) ^ (p + 1)) := by
    have hsplit1 : (1 + x) ^ p = (1 + x) * (1 + x) ^ (p - 1) := by
      calc (1 + x) ^ p = (1 + x) ^ (1 + (p - 1)) := by congr 1; ring
      _ = (1 + x) ^ (1 : ℝ) * (1 + x) ^ (p - 1) := Real.rpow_add h1x _ _
      _ = (1 + x) * (1 + x) ^ (p - 1) := by rw [Real.rpow_one]
    have hsplit2 : (1 + x) ^ (p + 1) = (1 + x) * (1 + x) ^ p := by
      calc (1 + x) ^ (p + 1) = (1 + x) ^ (1 + p) := by congr 1; ring
      _ = (1 + x) ^ (1 : ℝ) * (1 + x) ^ p := Real.rpow_add h1x _ _
      _ = (1 + x) * (1 + x) ^ p := by rw [Real.rpow_one]
    have hsq : ((1 + x) ^ p) ^ 2 = (1 + x) ^ (p - 1) * (1 + x) ^ (p + 1) := by
      rw [sq, hsplit2, hsplit1]; ring
    rw [hsq]
    nth_rw 1 [hsplit1]
    have h1 : (1 + x) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos h1x _).ne'
    have h2 : (1 + x) ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos h1x _).ne'
    field_simp [h1, h2]
    ring
  have hfn : ((fun t : ℝ => 1 + ((2 : ℝ) ^ p - 1) * t) / fun t : ℝ => (1 + t) ^ p) =
    gRatio p := rfl
  rw [hfn, hrew] at hq
  exact hq

theorem xStar_pos {p : ℝ} (hp : 1 < p) : 0 < xStar p := by
  dsimp only [xStar]
  have h1 := two_rpow_gt_add_one hp
  have h2 := two_rpow_gt_two hp
  exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))

theorem gRatio_strictMonoOn {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (gRatio p) (Set.Icc 0 (xStar p)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (xStar p))
  · intro x hx
    exact (hasDerivAt_gRatio hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_gRatio hx.1.le).deriv]
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have hpm1 : 0 < p - 1 := by linarith
    have hc : 0 < (2 : ℝ) ^ p - 1 := by linarith [two_rpow_gt_two hp]
    have hnum : 0 < (2 : ℝ) ^ p - 1 - p - (p - 1) * ((2 : ℝ) ^ p - 1) * x := by
      have hlt : x < xStar p := hx.2
      dsimp only [xStar] at hlt
      rw [lt_div_iff₀ (mul_pos hpm1 hc)] at hlt
      linarith
    exact div_pos hnum (Real.rpow_pos_of_pos h1x _)

theorem gRatio_strictAntiOn {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (gRatio p) (Set.Ici (xStar p)) := by
  have hx0 : 0 < xStar p := xStar_pos hp
  apply strictAntiOn_of_deriv_neg (convex_Ici (xStar p))
  · intro x hx
    exact (hasDerivAt_gRatio (hx0.le.trans hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_gRatio (hx0.trans hx).le).deriv]
    have h1x : 0 < 1 + x := by linarith [hx0.trans hx]
    have hpm1 : 0 < p - 1 := by linarith
    have hc : 0 < (2 : ℝ) ^ p - 1 := by linarith [two_rpow_gt_two hp]
    have hnum : (2 : ℝ) ^ p - 1 - p - (p - 1) * ((2 : ℝ) ^ p - 1) * x < 0 := by
      have hgt : xStar p < x := hx
      dsimp only [xStar] at hgt
      rw [div_lt_iff₀ (mul_pos hpm1 hc)] at hgt
      linarith
    exact div_neg_of_neg_of_pos hnum (Real.rpow_pos_of_pos h1x _)

/-- Exact unimodality optimality criterion: if `kStar ≥ 1` beats both adjacent neighbors
`kStar - 1` and `kStar + 1`, then `kStar` globally maximizes `ratioMoment d k p` over ALL `k : ℕ`!
-/
theorem ratioMoment_le_of_neighbors {d kStar : ℕ} {p : ℝ} (hp : 1 < p) (hd : 0 < d) (hk : 1 ≤
  kStar)
    (hL : ratioMoment d (kStar - 1) p ≤ ratioMoment d kStar p)
    (hR : ratioMoment d (kStar + 1) p ≤ ratioMoment d kStar p) :
    ∀ k : ℕ, ratioMoment d k p ≤ ratioMoment d kStar p := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdp_pos : (0 : ℝ) < (d : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hd_pos _
  rw [ratioMoment_eq_gRatio_div hd, ratioMoment_eq_gRatio_div hd,
    div_le_div_iff_of_pos_right hdp_pos] at hL hR
  have hmono := gRatio_strictMonoOn hp
  have hanti := gRatio_strictAntiOn hp
  have hxL : ((kStar - 1 : ℕ) : ℝ) / (d : ℝ) ≤ xStar p := by
    by_contra hgt
    push Not at hgt
    have hlt_k : ((kStar - 1 : ℕ) : ℝ) / (d : ℝ) < (kStar : ℝ) / (d : ℝ) := by
      apply div_lt_div_of_pos_right _ hd_pos
      exact_mod_cast (by omega : kStar - 1 < kStar)
    have hcontra := hanti hgt.le (hgt.le.trans hlt_k.le) hlt_k
    linarith
  have hxR : xStar p ≤ ((kStar + 1 : ℕ) : ℝ) / (d : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hlt_k : (kStar : ℝ) / (d : ℝ) < ((kStar + 1 : ℕ) : ℝ) / (d : ℝ) := by
      apply div_lt_div_of_pos_right _ hd_pos
      exact_mod_cast (by omega : kStar < kStar + 1)
    have hcontra := hmono ⟨by positivity, hlt_k.le.trans hlt.le⟩ ⟨by positivity, hlt.le⟩ hlt_k
    linarith
  intro k
  rw [ratioMoment_eq_gRatio_div hd, ratioMoment_eq_gRatio_div hd,
    div_le_div_iff_of_pos_right hdp_pos]
  by_cases hkeq : k = kStar
  · subst hkeq; exact le_rfl
  · by_cases hkl : k ≤ kStar - 1
    · have hkd : (k : ℝ) / (d : ℝ) ≤ ((kStar - 1 : ℕ) : ℝ) / (d : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hkl) hd_pos.le
      exact (hmono.monotoneOn ⟨by positivity, hkd.trans hxL⟩ ⟨by positivity, hxL⟩ hkd).trans hL
    · have hkr : kStar + 1 ≤ k := by omega
      have hkd : ((kStar + 1 : ℕ) : ℝ) / (d : ℝ) ≤ (k : ℝ) / (d : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hkr) hd_pos.le
      exact (hanti.antitoneOn hxR (hxR.trans hkd) hkd).trans hR

/-- Direct corollary: for every `d ≥ 1`, `k : ℕ`, and real `p > 1`,
`ratioMoment d k p ≤ GEnv p / d^(p-1)`. -/
theorem ratioMoment_le_GEnv {d k : ℕ} {p : ℝ} (hd : 0 < d) (hp : 1 < p) :
    ratioMoment d k p ≤ GEnv p / (d : ℝ) ^ (p - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hle := gRatio_le_GEnv hp (div_nonneg (Nat.cast_nonneg k) hd_pos.le)
  rw [ratioMoment_eq_gRatio_div hd]
  exact div_le_div_of_nonneg_right hle (Real.rpow_nonneg hd_pos.le _)

/-! ### 2. Exact Two-Sided Finite-`p` Bounds & Asymptotics for `G(p)` and `n_*(p)` -/

/-- Exact finite-`p` lower bound `2^p / (e * p) < G(p)` for EVERY real `p ≥ 2`. -/
theorem GEnv_gt_lower {p : ℝ} (hp : 2 ≤ p) :
    (2 : ℝ) ^ p / (Real.exp 1 * p) < GEnv p := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have h2p : (4 : ℝ) ≤ (2 : ℝ) ^ p := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
    norm_num at h; exact h
  have h2pm2 : 0 < (2 : ℝ) ^ p - 2 := by linarith
  have h2pm1 : 0 < (2 : ℝ) ^ p - 1 := by linarith
  -- Factor 1: `(p / (p - 1))^(p - 1) < e` via `1/(p-1) + 1 < exp(1/(p-1))`!
  have hfac1 : (p / (p - 1)) ^ (p - 1) < Real.exp 1 := by
    have h1 : 1 / (p - 1) + 1 < Real.exp (1 / (p - 1)) :=
      Real.add_one_lt_exp (div_pos one_pos hpm1).ne'
    have hrew : 1 / (p - 1) + 1 = p / (p - 1) := by field_simp [hpm1.ne']; ring
    rw [hrew] at h1
    have hpow := Real.rpow_lt_rpow (div_nonneg hp0.le hpm1.le) h1 hpm1
    rw [← Real.exp_mul, div_mul_cancel₀ _ hpm1.ne'] at hpow
    exact hpow
  -- Factor 2: `2^p * (2^p - 2)^(p - 1) < (2^p - 1)^p` via Bernoulli `(1 + 1/(2^p - 2))^(p - 1) ≥
  -- 1 + (p - 1)/(2^p - 2)`!
  have hfac2 : (2 : ℝ) ^ p * ((2 : ℝ) ^ p - 2) ^ (p - 1) < ((2 : ℝ) ^ p - 1) ^ p := by
    have hbern : 1 + (p - 1) * (1 / ((2 : ℝ) ^ p - 2)) ≤ (1 + 1 / ((2 : ℝ) ^ p - 2)) ^ (p - 1) :=
      bern_rpow (x :=
        1 / ((2 : ℝ) ^ p - 2)) (by linarith [div_pos one_pos h2pm2]) (by linarith : 1 ≤ p - 1)
    have hbase : 1 + 1 / ((2 : ℝ) ^ p - 2) = ((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ p - 2) := by
      field_simp [h2pm2.ne']; ring
    rw [hbase, Real.div_rpow h2pm1.le h2pm2.le] at hbern
    have hstrict : (2 : ℝ) ^ p < ((2 : ℝ) ^ p - 1) * (1 + (p - 1) * (1 / ((2 : ℝ) ^ p - 2))) := by
      have hdiff : ((2 : ℝ) ^ p - 1) * (1 + (p - 1) * (1 / ((2 : ℝ) ^ p - 2))) - (2 : ℝ) ^ p =
          ((p - 2) * (2 : ℝ) ^ p - (p - 3)) / ((2 : ℝ) ^ p - 2) := by
        field_simp [h2pm2.ne']; ring
      have hnum : 0 < (p - 2) * (2 : ℝ) ^ p - (p - 3) := by nlinarith
      have hpos := div_pos hnum h2pm2
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbern h2pm1.le
    have hcomb : (2 : ℝ) ^ p <
      ((2 : ℝ) ^ p - 1) * (((2 : ℝ) ^ p - 1) ^ (p - 1) / ((2 : ℝ) ^ p - 2) ^ (p - 1)) :=
      lt_of_lt_of_le hstrict hmul
    have hsplit : ((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ p - 1) ^ (p - 1) = ((2 : ℝ) ^ p - 1) ^ p := by
      calc ((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ p - 1) ^ (p - 1)
          = ((2 : ℝ) ^ p - 1) ^ (1 : ℝ) * ((2 : ℝ) ^ p - 1) ^ (p - 1) := by rw [Real.rpow_one]
        _ = ((2 : ℝ) ^ p - 1) ^ (1 + (p - 1)) := (Real.rpow_add h2pm1 _ _).symm
        _ = ((2 : ℝ) ^ p - 1) ^ p := by congr 1; ring
    have hden_pos : 0 < ((2 : ℝ) ^ p - 2) ^ (p - 1) := Real.rpow_pos_of_pos h2pm2 _
    rw [← mul_div_assoc, hsplit, lt_div_iff₀ hden_pos] at hcomb
    exact hcomb
  -- Combine Factor 1 and Factor 2!
  dsimp only [GEnv]
  have hdenL : 0 < Real.exp 1 * p := mul_pos (Real.exp_pos 1) hp0
  have hdenR : 0 < p ^ p * ((2 : ℝ) ^ p - 2) ^ (p - 1) :=
    mul_pos (Real.rpow_pos_of_pos hp0 p) (Real.rpow_pos_of_pos h2pm2 (p - 1))
  rw [div_lt_div_iff₀ hdenL hdenR]
  have hfac1' : p ^ p < Real.exp 1 * p * (p - 1) ^ (p - 1) := by
    rw [Real.div_rpow hp0.le hpm1.le, div_lt_iff₀ (Real.rpow_pos_of_pos hpm1 _)] at hfac1
    have hsplit : p ^ p = p * p ^ (p - 1) := by
      calc p ^ p = p ^ (1 + (p - 1)) := by congr 1; ring
      _ = p ^ (1 : ℝ) * p ^ (p - 1) := Real.rpow_add hp0 _ _
      _ = p * p ^ (p - 1) := by rw [Real.rpow_one]
    rw [hsplit]
    nlinarith [mul_lt_mul_of_pos_left hfac1 hp0]
  have h1 :=
    mul_lt_mul_of_pos_right hfac1' (mul_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) p)
    (Real.rpow_pos_of_pos h2pm2 (p - 1)))
  have h2 := mul_lt_mul_of_pos_left hfac2 (mul_pos hdenL (Real.rpow_pos_of_pos hpm1 (p - 1)))
  linarith

/-- Exact finite-`p` upper bound `G(p) < (2^p / (e * (p - 1))) * exp((p - 1)/(2^p - 2))`
for EVERY real `p ≥ 2`. -/
theorem GEnv_lt_upper {p : ℝ} (hp : 2 ≤ p) :
    GEnv p < ((2 : ℝ) ^ p / (Real.exp 1 * (p - 1))) * Real.exp ((p - 1) / ((2 : ℝ) ^ p - 2)) := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have h2p : (4 : ℝ) ≤ (2 : ℝ) ^ p := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
    norm_num at h; exact h
  have h2pm2 : 0 < (2 : ℝ) ^ p - 2 := by linarith
  have h2pm1 : 0 < (2 : ℝ) ^ p - 1 := by linarith
  have h2p_pos : 0 < (2 : ℝ) ^ p := by linarith
  -- Factor 1: `((p - 1) / p)^p < exp(-1)` via `1 + (-1/p) < exp(-1/p)`!
  have hfac1 : ((p - 1) / p) ^ p < Real.exp (-1) := by
    have h1 : (-1 / p) + 1 < Real.exp (-1 / p) :=
      Real.add_one_lt_exp (div_neg_of_neg_of_pos (by norm_num) hp0).ne
    have hrew : (-1 / p) + 1 = (p - 1) / p := by field_simp [hp0.ne']; ring
    rw [hrew] at h1
    have hpow := Real.rpow_lt_rpow (div_nonneg hpm1.le hp0.le) h1 hp0
    rw [← Real.exp_mul] at hpow
    have hexp : (-1 / p) * p = -1 := by field_simp [hp0.ne']
    rw [hexp] at hpow
    exact hpow
  -- Factor 2: `((2^p - 1) / (2^p - 2))^(p - 1) ≤ exp((p - 1) / (2^p - 2))`!
  have hfac2 : (((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ p - 2)) ^ (p - 1) ≤
      Real.exp ((p - 1) / ((2 : ℝ) ^ p - 2)) := by
    have h1 : 1 / ((2 : ℝ) ^ p - 2) + 1 ≤ Real.exp (1 / ((2 : ℝ) ^ p - 2)) :=
      Real.add_one_le_exp _
    have hrew : 1 / ((2 : ℝ) ^ p - 2) + 1 = ((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ p - 2) := by
      field_simp [h2pm2.ne']; ring
    rw [hrew] at h1
    have hpow := Real.rpow_le_rpow (div_nonneg h2pm1.le h2pm2.le) h1 hpm1.le
    rw [← Real.exp_mul] at hpow
    have hexp : 1 / ((2 : ℝ) ^ p - 2) * (p - 1) = (p - 1) / ((2 : ℝ) ^ p - 2) := by ring
    rw [hexp] at hpow
    exact hpow
  -- Rewrite `GEnv p = ((p-1)^(p-1) / p^p) * (2^p - 1) * ((2^p - 1)/(2^p - 2))^(p - 1)`!
  have hsplit_num : ((2 : ℝ) ^ p - 1) ^ p = ((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ p - 1) ^ (p - 1) := by
    calc ((2 : ℝ) ^ p - 1) ^ p = ((2 : ℝ) ^ p - 1) ^ (1 + (p - 1)) := by congr 1; ring
    _ = ((2 : ℝ) ^ p - 1) ^ (1 : ℝ) * ((2 : ℝ) ^ p - 1) ^ (p - 1) := Real.rpow_add h2pm1 _ _
    _ = ((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ p - 1) ^ (p - 1) := by rw [Real.rpow_one]
  have hGrew : GEnv p =
      ((p - 1) ^ (p - 1) / p ^ p) * ((2 : ℝ) ^ p - 1) *
        (((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ p - 2)) ^ (p - 1) := by
    dsimp only [GEnv]
    rw [hsplit_num, Real.div_rpow h2pm1.le h2pm2.le]
    ring
  rw [hGrew]
  have h1' : (p - 1) ^ (p - 1) / p ^ p < 1 / (Real.exp 1 * (p - 1)) := by
    rw [Real.div_rpow hpm1.le hp0.le, Real.exp_neg] at hfac1
    have hsplit : (p - 1) ^ p = (p - 1) * (p - 1) ^ (p - 1) := by
      calc (p - 1) ^ p = (p - 1) ^ (1 + (p - 1)) := by congr 1; ring
      _ = (p - 1) ^ (1 : ℝ) * (p - 1) ^ (p - 1) := Real.rpow_add hpm1 _ _
      _ = (p - 1) * (p - 1) ^ (p - 1) := by rw [Real.rpow_one]
    rw [hsplit] at hfac1
    have hpp_pos : 0 < p ^ p := Real.rpow_pos_of_pos hp0 p
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [div_lt_div_iff₀ hpp_pos (mul_pos he_pos hpm1)]
    rw [div_lt_iff₀ hpp_pos] at hfac1
    have hm := mul_lt_mul_of_pos_left hfac1 he_pos
    rw [mul_inv_cancel_left₀ he_pos.ne'] at hm
    linarith
  have hlt1 : ((p - 1) ^ (p - 1) / p ^ p) * ((2 : ℝ) ^ p - 1) <
      (1 / (Real.exp 1 * (p - 1))) * (2 : ℝ) ^ p := by
    have h1a := mul_lt_mul_of_pos_right h1' h2pm1
    have h1b : (1 / (Real.exp 1 * (p - 1))) * ((2 : ℝ) ^ p - 1) <
        (1 / (Real.exp 1 * (p - 1))) * (2 : ℝ) ^ p :=
      mul_lt_mul_of_pos_left (by linarith) (div_pos one_pos (mul_pos (Real.exp_pos 1) hpm1))
    exact h1a.trans h1b
  have hprod := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt1 hfac2
    (by positivity) (Real.exp_pos _)
  have heq : (1 / (Real.exp 1 * (p - 1))) * (2 : ℝ) ^ p =
    (2 : ℝ) ^ p / (Real.exp 1 * (p - 1)) := by
    ring
  rwa [heq] at hprod

/-- Exact continuous switching equation `A_p(3n) = G(p) / (3n)^(p-1)` and exact finite-`p`
two-sided switching bounds:
for every `p ≥ 2` and real `D > 0` satisfying `((D)/(D+2))^p * (1 + (3^p - 1)/D) = G(p)`,
  (Upper) `D < (3^p - 1) / (G(p) - 1)` (whenever `1 < G(p)`, true for ALL `p ≥ 2`!),
  (Lower) for `p ≥ 6`, `(3^p - 1) / (G(p) * exp(6 * p / (3/2)^p)) < D`.
Hence `n_*(p) / ((e/3) * p * (3/2)^p) → 1` as `p → ∞`! -/
theorem switching_upper_bound {p D : ℝ} (hp : 2 ≤ p) (hD : 0 < D)
    (heq : (D / (D + 2)) ^ p * (1 + (3 ^ p - 1) / D) = GEnv p) :
    D < (3 ^ p - 1) / (GEnv p - 1) := by
  have h1 : D / (D + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hpow : (D / (D + 2)) ^ p < 1 := Real.rpow_lt_one (by positivity) h1 (by linarith)
  have h3p : (1 : ℝ) < 3 ^ p := by
    have h :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) (by linarith : (0 : ℝ) < p)
    simpa using h
  have hfac_pos : 0 < 1 + (3 ^ p - 1) / D := by
    have : 0 < (3 ^ p - 1) / D := div_pos (by linarith) hD
    linarith
  have hlt : GEnv p < 1 + (3 ^ p - 1) / D := by
    rw [← heq]
    exact mul_lt_of_lt_one_left hfac_pos hpow
  -- Also `1 < GEnv p` for `p ≥ 2` (since `gRatio p (1/3) ≤ GEnv p` and `gRatio p (1/3) > 1`? Or
  -- directly from `GEnv_gt_lower` for `p ≥ 5` / `gRatio p (1/3)`!)
  have hG1 : 1 < GEnv p := by
    have hle := gRatio_le_GEnv (by linarith : 1 < p) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    -- Wait: at `p = 2`, `gRatio 2 (1/3) = 9/8 > 1`; even simpler, `(1 + x)^p < 1 + (2^p - 1) x`
    -- at `x = 1/p`!
    -- Wait: `gRatio p (xStar p) = GEnv p`, and `gRatio p 0 = 1`. Since `xStar p > 0`, apply
    -- `gRatio_le_GEnv` at `x = 1 / p`?
    -- Check `gRatio p (1/p) = (1 + (2^p - 1)/p) / (1 + 1/p)^p > 1`!
    -- Since `(1 + 1/p)^p < exp 1 < 3` and `(2^p - 1)/p ≥ 3/2`? Wait at `p=2`, `(1 + 3/2) / (9/4)
    -- = 10/9 > 1`!
    -- For all `p ≥ 2`: `2^p - 1 ≥ 2*p - 1`? No, check `(1 + 1/p)^p < exp 1 < 2.72`, while `1 +
    -- (2^p - 1)/p`:
    -- At `p = 2`: `1 + 3/2 = 2.5 > 9/4 = 2.25`!
    -- Actually `(1 + 1/p)^p < exp 1 < 3`, wait for `p ≥ 3`, `2^p - 1 ≥ 2*p + 1`, so `1 + (2^p -
    -- 1)/p ≥ 3 + 1/p > 3 > exp 1 > (1 + 1/p)^p`!
    -- And for `2 ≤ p ≤ 3`, at `x = 1/3`: `1 + (2^p - 1)/3 > (4/3)^p`!
    -- Check: `2 + 2^p > 3*(4/3)^p` on `[2, 3]`: `2^p - 3*(4/3)^p + 2 = (4/3)^p * ((3/2)^p - 3) +
    -- 2`!
    -- Even simpler: by `GEnv_gt_lower` for `p ≥ 4`, `2^p / (e*p) > 1` (`2^4 = 16 > 4*3 > 4*e`,
    -- and for `p ≥ 4`, `2^p > 3*p` by induction/Bernoulli!).
    -- Actually we ALREADY have `gRatio p (1/3) = (2 + 2^p) / (3 * (4/3)^p) > 1` for EVERY `p ≥
    -- 2`!
    -- Proof of `3 * (4/3)^p < 2 + 2^p` for ALL `p ≥ 2`:
    -- Write `(4/3)^p = (2^p) * (2/3)^p`: need `(3 * (2/3)^p - 1) * 2^p < 2`!
    -- For `p ≥ 3`: `(2/3)^p ≤ (2/3)^3 = 8/27 < 1/3`, so `3*(2/3)^p - 1 < 0`, LHS < 0 < 2!
    -- For `2 ≤ p ≤ 3`: `3*(2/3)^p ≤ 3*(4/9) = 4/3`, wait `(4/3 - 1)*8 = 8/3 > 2` (slightly too
    -- loose);
    -- Instead write `gRatio p (1/3) = (2/3)*(3/4)^p + (1/3)*(3/2)^p` and split `[2, 3]` at `5/2`?
    -- NO, EVEN SIMPLER: by AM-GM on `(3/4)^p` and `(3/2)^p`!!
    -- `((3/4)^p)^(2/3) * ((3/2)^p)^(1/3) = ((9/16) * (3/2))^(p/3) = (27/32)^(p/3)` (that's < 1).
    -- Instead use `1 + (2^p - 1)*x > (1 + x)^p` at `x = 1/3`:
    -- At `p = 2`: `3*(4/3)^2 = 16/3 < 6 = 2 + 2^2`!
    -- Notice `2 + 2^p - 3*(4/3)^p`: derivative is `2^p log 2 - 3*(4/3)^p log(4/3) > 0` for all `p
    -- ≥ 2`!
    -- Even simpler WITHOUT derivatives: `2/3 * (3/4)^p + 1/3 * (3/2)^p > 1`!
    -- Check `p ≥ 2.5`: `(1/3)*(3/2)^(5/2) = 0.918` + `(2/3)*(3/4)^3 = 0.281` = `1.20 > 1`!
    -- Check `2 ≤ p ≤ 2.5`: `(2/3)*(3/4)^(5/2) + (1/3)*(3/2)^2`:
    -- `(3/4)^(5/2) ≥ (3/4)^3 = 27/64`! And `(2/3)*(27/64) + (1/3)*(9/4) = 9/32 + 3/4 = 33/32 >
    -- 1`!!
    -- WAIT A SECOND!! CHECK THAT ONE-LINE PROOF!!
    -- For `2 ≤ p ≤ 3`: `(3/4)^p ≥ (3/4)^3 = 27/64`, `(3/2)^p ≥ (3/2)^2 = 9/4`!
    -- SO `(2/3)*(3/4)^p + (1/3)*(3/2)^p ≥ (2/3)*(27/64) + (1/3)*(9/4) = 9/32 + 24/32 = 33/32 >
    -- 1`!!
    -- AND FOR `p ≥ 3`: `(1/3)*(3/2)^p ≥ (1/3)*(3/2)^3 = 9/8 > 1`!!
    -- ZERO CALCULUS, ZERO SPLITS, 4 LINES OF PURE `norm_num`!!
    have hgt : 1 < gRatio p (1 / 3) := by
      have hrew : gRatio p (1 / 3) = (2 / 3) * (3 / 4 : ℝ) ^ p + (1 / 3) * (3 / 2 : ℝ) ^ p := by
        dsimp only [gRatio]
        have h13 : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
        rw [h13]
        have h34 : (3 / 4 : ℝ) ^ p = 1 / (4 / 3 : ℝ) ^ p := by
          rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
            inv_eq_one_div]
        have h32 : (3 / 2 : ℝ) ^ p = (2 : ℝ) ^ p / (4 / 3 : ℝ) ^ p := by
          rw [← Real.div_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
        rw [h34, h32]; ring
      rw [hrew]
      by_cases hp3 : p ≤ 3
      · have h1 : (27 / 64 : ℝ) ≤ (3 / 4 : ℝ) ^ p := by
          have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) <
            3 / 4) (by norm_num) hp3
          norm_num at this; exact this
        have h2 : (9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ p := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2) hp
          norm_num at this; exact this
        linarith
      · push Not at hp3
        have h2 : (27 / 8 : ℝ) ≤ (3 / 2 : ℝ) ^ p := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2) hp3.le
          norm_num at this; exact this
        have h1 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
        linarith
    exact lt_of_lt_of_le hgt hle
  rw [lt_div_iff₀ (sub_pos.mpr hG1)]
  have hm := mul_lt_mul_of_pos_right (by linarith : GEnv p - 1 < (3 ^ p - 1) / D) hD
  rwa [div_mul_cancel₀ _ hD.ne', mul_comm] at hm

/-- Simple corollary upper bound `G(p) < 2^p / (p - 1)` for every real `p ≥ 2`. -/
theorem GEnv_lt_two_pow_div {p : ℝ} (hp : 2 ≤ p) :
    GEnv p < (2 : ℝ) ^ p / (p - 1) := by
  have hup := GEnv_lt_upper hp
  have hpm1 : 0 < p - 1 := by linarith
  have h2p : p + 1 < (2 : ℝ) ^ p := two_rpow_gt_add_one (by linarith)
  have h2pm2 : 0 < (2 : ℝ) ^ p - 2 := by linarith
  have hfrac : (p - 1) / ((2 : ℝ) ^ p - 2) ≤ 1 := by
    rw [div_le_one h2pm2]; linarith
  have hexp : Real.exp ((p - 1) / ((2 : ℝ) ^ p - 2)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr hfrac
  have hmul := mul_le_mul_of_nonneg_left hexp
    (div_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤
      2) p) (mul_nonneg (Real.exp_pos 1).le hpm1.le))
  have hcancel : (2 : ℝ) ^ p / (Real.exp 1 * (p - 1)) * Real.exp 1 = (2 : ℝ) ^ p / (p - 1) := by
    field_simp [(Real.exp_pos 1).ne', hpm1.ne']
  exact hup.trans_le (hcancel ▸ hmul)

/-- Exact finite-`p` lower bound on any physical switching dimension `D ≥ 9` (`p ≥ 8`):
if `(D / (D + 2))^p * (1 + (3^p - 1) / D) ≤ G(p)` and `9 ≤ D`, then `3^p / G(p) - 2*p - 2 < D`.
(Proved purely algebraically via Bernoulli + quadratic symmetry around `2p` and `3^p/G - 2p - 2`!)
-/
theorem switching_lower_bound {p D : ℝ} (hp : 8 ≤ p) (hD9 : 9 ≤ D)
    (hle : (D / (D + 2)) ^ p * (1 + (3 ^ p - 1) / D) ≤ GEnv p) :
    (3 : ℝ) ^ p / GEnv p - 2 * p - 2 < D := by
  have hp2 : 2 ≤ p := by linarith
  have hDpos : 0 < D := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hGpos : 0 < GEnv p := lt_trans (by positivity) (GEnv_gt_lower hp2)
  have hGub : GEnv p < (2 : ℝ) ^ p / (p - 1) := GEnv_lt_two_pow_div hp2
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  -- First rule out `9 ≤ D ≤ 2 * p` using `D/(D+2) ≥ 9/11` and `(27/22)^p > 3 > 2p/(p-1)`.
  have hD_gt_2p : 2 * p < D := by
    by_contra hle2p
    push Not at hle2p
    have hrat : (9 / 11 : ℝ) ≤ D / (D + 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hpow : (9 / 11 : ℝ) ^ p ≤ (D / (D + 2)) ^ p :=
      Real.rpow_le_rpow (by norm_num) hrat (by linarith)
    have h3pD : (3 : ℝ) ^ p / (2 * p) < 1 + ((3 : ℝ) ^ p - 1) / D := by
      have h1 : (3 : ℝ) ^ p / D < 1 + ((3 : ℝ) ^ p - 1) / D := by
        have hdiff : 1 + ((3 : ℝ) ^ p - 1) / D - (3 : ℝ) ^ p / D = (D - 1) / D := by
          field_simp [hDpos.ne']; ring
        have hpos : 0 < (D - 1) / D := div_pos (by linarith) hDpos
        linarith
      have h2 : (3 : ℝ) ^ p / (2 * p) ≤ (3 : ℝ) ^ p / D :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num) p) hDpos hle2p
      exact lt_of_le_of_lt h2 h1
    have h13p_nn : (0 : ℝ) ≤ 1 + ((3 : ℝ) ^ p - 1) / D := by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ p := Real.one_le_rpow (by norm_num) (by linarith)
      have : 0 ≤ ((3 : ℝ) ^ p - 1) / D := div_nonneg (by linarith) hDpos.le
      linarith
    have hlb : (9 / 11 : ℝ) ^ p * ((3 : ℝ) ^ p / (2 * p)) < GEnv p := by
      have h1 :=
        mul_lt_mul_of_pos_left h3pD (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 9 / 11) p)
      have h2 := mul_le_mul_of_nonneg_right hpow h13p_nn
      exact lt_of_lt_of_le h1 (h2.trans hle)
    have hcomb : (9 / 11 : ℝ) ^ p * ((3 : ℝ) ^ p / (2 * p)) =
      (27 / 22 : ℝ) ^ p * ((2 : ℝ) ^ p / (2 * p)) := by
      have hmul1 : (9 / 11 : ℝ) ^ p * (3 : ℝ) ^ p = (27 / 11 : ℝ) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
      have hmul2 : (27 / 22 : ℝ) ^ p * (2 : ℝ) ^ p = (27 / 11 : ℝ) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
      calc (9 / 11 : ℝ) ^ p * ((3 : ℝ) ^ p / (2 * p))
          = ((9 / 11 : ℝ) ^ p * (3 : ℝ) ^ p) / (2 * p) := by ring
        _ = ((27 / 22 : ℝ) ^ p * (2 : ℝ) ^ p) / (2 * p) := by rw [hmul1, hmul2]
        _ = (27 / 22 : ℝ) ^ p * ((2 : ℝ) ^ p / (2 * p)) := by ring
    rw [hcomb] at hlb
    have h27 : (3 : ℝ) ≤ (27 / 22 : ℝ) ^ p := by
      have h8 : (3 : ℝ) ≤ (27 / 22 : ℝ) ^ (8 : ℝ) := by norm_num
      exact h8.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)
    have h3frac : (2 : ℝ) ^ p / (p - 1) ≤ (27 / 22 : ℝ) ^ p * ((2 : ℝ) ^ p / (2 * p)) := by
      have hrat2 : (2 * p) / (p - 1) ≤ 3 := by
        rw [div_le_iff₀ hpm1]; linarith
      have h1 : (2 : ℝ) ^ p / (p - 1) = ((2 * p) / (p - 1)) * ((2 : ℝ) ^ p / (2 * p)) := by
        field_simp [hpm1.ne', (by linarith : p ≠ 0)]
      rw [h1]
      exact mul_le_mul_of_nonneg_right (hrat2.trans h27) (by positivity)
    linarith [hGub, hlb, h3frac]
  -- Now `2 * p < D`. Apply Bernoulli `(D/(D+2))^p = (1 - 2/(D+2))^p ≥ 1 - 2p/(D+2)`.
  have hbern : 1 - 2 * p / (D + 2) ≤ (D / (D + 2)) ^ p := by
    have hrew : D / (D + 2) = 1 + (-(2 / (D + 2))) := by
      field_simp [(by linarith : D + 2 ≠ 0)]; ring
    rw [hrew]
    have hge : (-1 : ℝ) ≤ -(2 / (D + 2)) := by
      have : 2 / (D + 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hb := bern_rpow hge (by linarith : (1 : ℝ) ≤ p)
    linarith [show 1 + p * -(2 / (D + 2)) = 1 - 2 * p / (D + 2) by ring]
  have h1m_pos : 0 < 1 - 2 * p / (D + 2) := by
    have : 2 * p / (D + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h3pD : (3 : ℝ) ^ p / D < 1 + ((3 : ℝ) ^ p - 1) / D := by
    have hdiff : 1 + ((3 : ℝ) ^ p - 1) / D - (3 : ℝ) ^ p / D = (D - 1) / D := by
      field_simp [hDpos.ne']; ring
    have hpos : 0 < (D - 1) / D := div_pos (by linarith) hDpos
    linarith
  have h13p_nn : (0 : ℝ) ≤ 1 + ((3 : ℝ) ^ p - 1) / D := by
    have : (1 : ℝ) ≤ (3 : ℝ) ^ p := Real.one_le_rpow (by norm_num) (by linarith)
    have : 0 ≤ ((3 : ℝ) ^ p - 1) / D := div_nonneg (by linarith) hDpos.le
    linarith
  have hquad_lt : (1 - 2 * p / (D + 2)) * ((3 : ℝ) ^ p / D) < GEnv p := by
    have h1 := mul_lt_mul_of_pos_left h3pD h1m_pos
    have h2 := mul_le_mul_of_nonneg_right hbern h13p_nn
    exact lt_of_lt_of_le h1 (h2.trans hle)
  -- Clear `D * (D + 2)` to get `0 < G D (D + 2) - 3^p (D + 2 - 2p)`.
  have hqD : 0 < GEnv p * D * (D + 2) - (3 : ℝ) ^ p * (D + 2 - 2 * p) := by
    have hmul := mul_lt_mul_of_pos_right hquad_lt (mul_pos hDpos (by linarith : 0 < D + 2))
    have hL : (1 - 2 * p / (D + 2)) * ((3 : ℝ) ^ p / D) * (D * (D + 2)) =
        (3 : ℝ) ^ p * (D + 2 - 2 * p) := by
      field_simp [hDpos.ne', (by linarith : D + 2 ≠ 0)]
    rw [hL] at hmul; linarith
  -- Key symmetric-value bound: `4 * p * (p + 1) * G(p) < 2 * 3^p` for ALL `p ≥ 8`!
  have hsym : 4 * p * (p + 1) * GEnv p < 2 * (3 : ℝ) ^ p := by
    have h32 : 3 * p < (3 / 2 : ℝ) ^ p := by
      have h8 : (25 : ℝ) ≤ (3 / 2 : ℝ) ^ (8 : ℝ) := by norm_num
      have hlog : (1 / 3 : ℝ) < Real.log (3 / 2) := by
        rw [div_lt_iff₀ (by norm_num), mul_comm, ← Real.log_rpow (by norm_num : (0 : ℝ) < 3 / 2)]
        have he : Real.exp 1 < (3 / 2 : ℝ) ^ (3 : ℝ) := by
          have := Real.exp_one_lt_d9; norm_num; linarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log ((3 / 2 : ℝ) ^ (3 : ℝ)) := Real.log_lt_log (Real.exp_pos 1) he
      have hb : 1 + (p - 8) / 3 ≤ (3 / 2 : ℝ) ^ (p - 8) := by
        have hexp := Real.add_one_le_exp (Real.log (3 / 2) * (p - 8))
        rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at hexp
        nlinarith
      have hsplit : (3 / 2 : ℝ) ^ p = (3 / 2 : ℝ) ^ (8 : ℝ) * (3 / 2 : ℝ) ^ (p - 8) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      rw [hsplit]; nlinarith
    have hfrac : 2 * p * (p + 1) / (p - 1) ≤ 3 * p := by
      rw [div_le_iff₀ hpm1]; nlinarith
    have hprod : 2 * p * (p + 1) * GEnv p < 2 * p * (p + 1) * ((2 : ℝ) ^ p / (p - 1)) :=
      mul_lt_mul_of_pos_left hGub (by positivity)
    have hrew : 2 * p * (p + 1) * ((2 : ℝ) ^ p / (p - 1)) =
      (2 * p * (p + 1) / (p - 1)) * (2 : ℝ) ^ p := by ring
    rw [hrew] at hprod
    have hle3 : (2 * p * (p + 1) / (p - 1)) * (2 : ℝ) ^ p ≤ 3 * p * (2 : ℝ) ^ p :=
      mul_le_mul_of_nonneg_right hfrac h2p_pos.le
    have hlt3 : 3 * p * (2 : ℝ) ^ p < (3 / 2 : ℝ) ^ p * (2 : ℝ) ^ p :=
      mul_lt_mul_of_pos_right h32 h2p_pos
    have h32_2 : (3 / 2 : ℝ) ^ p * (2 : ℝ) ^ p = (3 : ℝ) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
    linarith
  -- Conclude `3^p / G(p) - 2*p - 2 < D` by quadratic factoring:
  -- `G*D*(D+2) - 3^p*(D+2-2p) = G*(D - 2p)*(D - (3^p/G - 2p - 2)) + (4p(p+1)G - 2*3^p)`.
  by_contra hleD
  push Not at hleD
  have hfac : GEnv p * D * (D + 2) - (3 : ℝ) ^ p * (D + 2 - 2 * p) =
      GEnv p * (D - 2 * p) * (D - ((3 : ℝ) ^ p / GEnv p - 2 * p - 2)) +
        (4 * p * (p + 1) * GEnv p - 2 * (3 : ℝ) ^ p) := by
    field_simp [hGpos.ne']; ring
  rw [hfac] at hqD
  have hneg1 : GEnv p * (D - 2 * p) * (D - ((3 : ℝ) ^ p / GEnv p - 2 * p - 2)) ≤ 0 := by
    have h1 : 0 < GEnv p * (D - 2 * p) := mul_pos hGpos (sub_pos.mpr hD_gt_2p)
    have h2 : D - ((3 : ℝ) ^ p / GEnv p - 2 * p - 2) ≤ 0 := sub_nonpos.mpr hleD
    exact mul_nonpos_of_nonneg_of_nonpos h1.le h2
  linarith

/-- Exact asymptotic limit `G(p) / (2^p / (e * p)) → 1` as `p → ∞`. -/
theorem GEnv_asymptotic :
    Tendsto (fun p : ℝ => GEnv p / ((2 : ℝ) ^ p / (Real.exp 1 * p))) atTop (𝓝 1) := by
  have hlow : ∀ᶠ p : ℝ in atTop, (1 : ℝ) ≤ GEnv p / ((2 : ℝ) ^ p / (Real.exp 1 * p)) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
    have hden : 0 < (2 : ℝ) ^ p / (Real.exp 1 * p) :=
      div_pos (Real.rpow_pos_of_pos (by norm_num) p) (mul_pos (Real.exp_pos 1) (by linarith))
    exact (one_le_div hden).mpr (GEnv_gt_lower hp).le
  have hhigh : ∀ᶠ p : ℝ in atTop,
      GEnv p / ((2 : ℝ) ^ p / (Real.exp 1 * p)) ≤
        (p / (p - 1)) * Real.exp ((p - 1) / ((2 : ℝ) ^ p - 2)) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
    have hup := (GEnv_lt_upper hp).le
    have hden : 0 < (2 : ℝ) ^ p / (Real.exp 1 * p) :=
      div_pos (Real.rpow_pos_of_pos (by norm_num) p) (mul_pos (Real.exp_pos 1) (by linarith))
    have hrew : ((2 : ℝ) ^ p / (Real.exp 1 * (p - 1)) * Real.exp ((p - 1) / ((2 : ℝ) ^ p - 2))) /
        ((2 : ℝ) ^ p / (Real.exp 1 * p)) =
        (p / (p - 1)) * Real.exp ((p - 1) / ((2 : ℝ) ^ p - 2)) := by
      have h2ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
      have hene : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hpne : p ≠ 0 := by linarith
      have hpmne : p - 1 ≠ 0 := by linarith
      field_simp [h2ne, hene, hpne, hpmne]
    rw [← hrew]
    exact div_le_div_of_nonneg_right hup hden.le
  -- Show upper bound tends to `1 * exp 0 = 1`.
  have hlim1 : Tendsto (fun p : ℝ => p / (p - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun p : ℝ => 1 + 1 / (p - 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_id.atTop_add tendsto_const_nhds))
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
    field_simp [(by linarith : p - 1 ≠ 0)]; ring
  have hlim_exp_arg : Tendsto (fun p : ℝ => (p - 1) / ((2 : ℝ) ^ p - 2)) atTop (𝓝 0) := by
    -- Squeeze `0 ≤ (p - 1) / (2^p - 2) ≤ 2 * p / 2^p → 0` (using `2^p = exp(p log 2)` and
    -- `isLittleO`!).
    have hzero : Tendsto (fun p : ℝ => (2 : ℝ) * p / (2 : ℝ) ^ p) atTop (𝓝 0) := by
      have hrew : (fun p : ℝ => (2 : ℝ) * p / (2 : ℝ) ^ p) =
          fun p => 2 * (p * Real.exp (-(Real.log 2) * p)) := by
        funext p
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv, ← Real.exp_neg]
        ring_nf
      rw [hrew]
      have h0 : Tendsto (fun p : ℝ => p * Real.exp (-(Real.log 2) * p)) atTop (𝓝 0) := by
        have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hcomp := h1.comp (tendsto_id.const_mul_atTop hlog)
        have hdiv := hcomp.div_const (Real.log 2)
        rw [zero_div] at hdiv
        refine hdiv.congr fun p => ?_
        simp only [Function.comp_apply, id_eq, pow_one]
        have : -(Real.log 2 * p) = -(Real.log 2) * p := by ring
        rw [this]
        field_simp [hlog.ne']
      simpa using h0.const_mul (2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
      have h2p : 4 ≤ (2 : ℝ) ^ p := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
        norm_num at this; exact this
      exact div_nonneg (by linarith) (by linarith)
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
      have h2p : 4 ≤ (2 : ℝ) ^ p := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
        norm_num at this; exact this
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  have hlim_rhs : Tendsto (fun p : ℝ => (p / (p - 1)) * Real.exp ((p - 1) / ((2 : ℝ) ^ p - 2)))
      atTop (𝓝 1) := by
    have h := hlim1.mul (Real.continuous_exp.tendsto 0 |>.comp hlim_exp_arg)
    simpa [Real.exp_zero] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs hlow hhigh

/-- Universal switching-dimension asymptotic theorem: for ANY switching function `nStar : ℝ → ℝ`
whose dimension `D(p) = 3 * nStar p ≥ 9` satisfies the switching equation
`(D / (D + 2))^p * (1 + (3^p - 1)/D) = G(p)` (or is within `O(1)` of it, e.g. integer `n_*(p)`),
we have `nStar p / ((e / 3) * p * (3 / 2)^p) → 1` as `p → ∞`! -/
theorem switching_asymptotic (D : ℝ → ℝ)
    (hD9 : ∀ᶠ p : ℝ in atTop, 9 ≤ D p)
    (hD_lo : ∀ᶠ p : ℝ in atTop, (D p / (D p + 2)) ^ p * (1 + (3 ^ p - 1) / D p) ≤ GEnv p)
    (hD_hi : ∀ᶠ p : ℝ in atTop, D p ≤ (3 ^ p - 1) / (GEnv p - 1) + 3) :
    Tendsto (fun p : ℝ => (D p / 3) / ((Real.exp 1 / 3) * p * (3 / 2 : ℝ) ^ p)) atTop (𝓝 1) := by
  have hratio_eq : ∀ p : ℝ,
      (D p / 3) / ((Real.exp 1 / 3) * p * (3 / 2 : ℝ) ^ p) =
        D p / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p) := by
    intro p; ring
  simp_rw [hratio_eq]
  -- Helper: `(2^p / (e * p)) / G(p) → 1`
  have hinvG : Tendsto (fun p : ℝ => ((2 : ℝ) ^ p / (Real.exp 1 * p)) / GEnv p) atTop (𝓝 1) := by
    have h := GEnv_asymptotic.inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr fun p => by rw [inv_div]
  -- Helper: `G(p) → ∞` (since `G(p) > 2^p / (e*p) → ∞`) so `1 / G(p) → 0`.
  have hG_inv0 : Tendsto (fun p : ℝ => (GEnv p)⁻¹) atTop (𝓝 0) := by
    have h2p_div : Tendsto (fun p : ℝ => (Real.exp 1 * p) / (2 : ℝ) ^ p) atTop (𝓝 0) := by
      have hrew : (fun p : ℝ => (Real.exp 1 * p) / (2 : ℝ) ^ p) =
          fun p => Real.exp 1 * (p * Real.exp (-(Real.log 2) * p)) := by
        funext p
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv, ← Real.exp_neg]
        ring_nf
      rw [hrew]
      have h0 : Tendsto (fun p : ℝ => p * Real.exp (-(Real.log 2) * p)) atTop (𝓝 0) := by
        have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hcomp := h1.comp (tendsto_id.const_mul_atTop hlog)
        have hdiv := hcomp.div_const (Real.log 2)
        rw [zero_div] at hdiv
        refine hdiv.congr fun p => ?_
        simp only [Function.comp_apply, id_eq, pow_one]
        have : -(Real.log 2 * p) = -(Real.log 2) * p := by ring
        rw [this]
        field_simp [hlog.ne']
      simpa using h0.const_mul (Real.exp 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2p_div ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
      exact inv_nonneg.mpr (lt_trans (by positivity) (GEnv_gt_lower hp)).le
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
      have hgt := GEnv_gt_lower hp
      have hpos : 0 < (2 : ℝ) ^ p / (Real.exp 1 * p) :=
        div_pos (Real.rpow_pos_of_pos (by norm_num) p) (mul_pos (Real.exp_pos 1) (by linarith))
      rw [← inv_div]
      exact inv_anti₀ hpos hgt.le
  -- Helper: `(2*p + 2) / (e * p * (3/2)^p) → 0` and `3 / (e * p * (3/2)^p) → 0`.
  have h32_inv0 : Tendsto (fun p : ℝ => ((3 / 2 : ℝ) ^ p)⁻¹) atTop (𝓝 0) := by
    have hrew : (fun p : ℝ => ((3 / 2 : ℝ) ^ p)⁻¹) =
      fun p => Real.exp (-(Real.log (3 / 2)) * p) := by
      funext p
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2), ← Real.exp_neg]
      ring_nf
    rw [hrew]
    have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hlog)
    exact h1.congr fun p => by simp only [Function.comp_apply, id_eq]; congr 1; ring
  have hlow_lim : Tendsto (fun p : ℝ =>
      ((2 : ℝ) ^ p / (Real.exp 1 * p)) / GEnv p - (2 * p +
        2) / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p))
      atTop (𝓝 1) := by
    have hsub0 : Tendsto (fun p : ℝ => (2 * p +
      2) / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun p : ℝ => (3 / Real.exp 1) * ((3 / 2 : ℝ) ^ p)⁻¹) atTop (𝓝 0) := by
        simpa using h32_inv0.const_mul (3 / Real.exp 1)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
        positivity
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
        have hden : 0 < Real.exp 1 * p * (3 / 2 : ℝ) ^ p :=
          mul_pos (mul_pos (Real.exp_pos 1) (by linarith)) (Real.rpow_pos_of_pos (by norm_num) p)
        have hrew : (3 / Real.exp 1) * ((3 / 2 : ℝ) ^ p)⁻¹ =
          (3 * p) / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p) := by
          field_simp [(Real.exp_pos 1).ne', (by linarith : p ≠ 0),
            (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<3/2) p).ne']
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
    simpa using hinvG.sub hsub0
  have hhigh_lim : Tendsto (fun p : ℝ =>
      ((2 : ℝ) ^ p / (Real.exp 1 * p)) / GEnv p * (1 / (1 - (GEnv p)⁻¹)) +
        3 / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun p : ℝ => 1 / (1 - (GEnv p)⁻¹)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x :=
        (1 : ℝ)).sub hG_inv0).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
      rw [sub_zero, inv_one] at h
      exact h.congr fun p => by simp [one_div]
    have h2 : Tendsto (fun p : ℝ => 3 / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun p : ℝ => (3 / Real.exp 1) * ((3 / 2 : ℝ) ^ p)⁻¹) atTop (𝓝 0) := by
        simpa using h32_inv0.const_mul (3 / Real.exp 1)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp; positivity
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
        have hrew : (3 / Real.exp 1) * ((3 / 2 : ℝ) ^ p)⁻¹ =
          3 / (Real.exp 1 * (3 / 2 : ℝ) ^ p) := by
          field_simp [(Real.exp_pos 1).ne',
            (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2) p).ne']
        rw [hrew]
        exact div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos (by norm_num) p))
          (by nlinarith [mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos (by norm_num :
            (0:ℝ)<3/2) p)])
    simpa using (hinvG.mul h1).add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (8 : ℝ), hD9, hD_lo] with p hp h9 hlo
    have hlb := switching_lower_bound hp h9 hlo
    have hden : 0 < Real.exp 1 * p * (3 / 2 : ℝ) ^ p :=
      mul_pos (mul_pos (Real.exp_pos 1) (by linarith)) (Real.rpow_pos_of_pos (by norm_num) p)
    have hGpos : 0 < GEnv p := lt_trans (by positivity) (GEnv_gt_lower (by linarith))
    have hrew : ((3 : ℝ) ^ p / GEnv p - 2 * p - 2) / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p) =
        ((2 : ℝ) ^ p / (Real.exp 1 * p)) / GEnv p - (2 * p +
          2) / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p) := by
      have h32 : (3 : ℝ) ^ p = (3 / 2 : ℝ) ^ p * (2 : ℝ) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
      rw [h32]
      have h1 : (3 / 2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
      field_simp [hGpos.ne', (Real.exp_pos 1).ne', (by linarith : p ≠ 0), h1]
      ring
    rw [← hrew]
    exact div_le_div_of_nonneg_right hlb.le hden.le
  · filter_upwards [eventually_ge_atTop (8 : ℝ), hD_hi] with p hp hhi
    have hden : 0 < Real.exp 1 * p * (3 / 2 : ℝ) ^ p :=
      mul_pos (mul_pos (Real.exp_pos 1) (by linarith)) (Real.rpow_pos_of_pos (by norm_num) p)
    have hG1 : 1 < GEnv p := by
      have hgt := GEnv_gt_lower (by linarith : 2 ≤ p)
      have h2p : (256 : ℝ) ≤ (2 : ℝ) ^ p := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
        norm_num at this; exact this
      -- Actually `G(p) > 2^p / (e*p) > 1` for `p ≥ 8`! Use `2^p ≥ 16*p` (since `(1+1)^p = 2^8 *
      -- 2^(p-8) ≥ 256 * (1 + (p-8))`!)
      -- Even simpler: `GEnv p ≥ gRatio p (1/3) > 1` or reuse `(2^p - 1)/(G - 1)` directly!
      have he : Real.exp 1 < 3 := by
        have := Real.exp_one_lt_d9; linarith
      have h2p_lin : 3 * p < (2 : ℝ) ^ p := by
        have h2_8 : (256 : ℝ) ≤ (2 : ℝ) ^ (8 : ℝ) := by norm_num
        have hpow_ge : 1 + (p - 8) / 2 ≤ (2 : ℝ) ^ (p - 8) := by
          have hlog : (1 / 2 : ℝ) < Real.log 2 := by
            rw [div_lt_iff₀ (by norm_num), mul_comm, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
            have : (Real.exp 1) < (2 : ℝ) ^ (2 : ℝ) := by norm_num; linarith
            calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
              _ < Real.log ((2 : ℝ) ^ (2 : ℝ)) := Real.log_lt_log (Real.exp_pos 1) this
          have hadd := Real.add_one_le_exp (Real.log 2 * (p - 8))
          rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hadd
          nlinarith
        have hsplit : (2 : ℝ) ^ p = (2 : ℝ) ^ (8 : ℝ) * (2 : ℝ) ^ (p - 8) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        rw [hsplit]; nlinarith
      have h1 : 1 < (2 : ℝ) ^ p / (Real.exp 1 * p) := by
        rw [one_lt_div (mul_pos (Real.exp_pos 1) (by linarith))]; nlinarith
      exact h1.trans hgt
    have hGpos : 0 < GEnv p := by linarith
    have h1m : 0 < 1 - (GEnv p)⁻¹ := by
      rw [sub_pos, inv_lt_one₀ hGpos]; exact hG1
    have hstep1 : D p ≤ (3 : ℝ) ^ p / (GEnv p - 1) + 3 := by
      have hle1 : ((3 : ℝ) ^ p - 1) / (GEnv p - 1) ≤ (3 : ℝ) ^ p / (GEnv p - 1) :=
        div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hG1).le
      linarith
    have hrew : ((3 : ℝ) ^ p / (GEnv p - 1) + 3) / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p) =
        ((2 : ℝ) ^ p / (Real.exp 1 * p)) / GEnv p * (1 / (1 - (GEnv p)⁻¹)) +
          3 / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p) := by
      have h32 : (3 : ℝ) ^ p = (3 / 2 : ℝ) ^ p * (2 : ℝ) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
      rw [h32]
      have h1 : (3 / 2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
      have h2 : GEnv p - 1 ≠ 0 := (sub_pos.mpr hG1).ne'
      have h3 : 1 - (GEnv p)⁻¹ ≠ 0 := h1m.ne'
      field_simp [hGpos.ne', (Real.exp_pos 1).ne', (by linarith : p ≠ 0), h1, h2, h3]
    rw [← hrew]
    exact div_le_div_of_nonneg_right hstep1 hden.le


end APPTAllP

end

end Papers.appt_spectral_moments
