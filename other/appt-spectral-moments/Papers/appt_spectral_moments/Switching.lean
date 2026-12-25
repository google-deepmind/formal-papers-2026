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
public import Papers.appt_spectral_moments.SwitchingBase

/-!
# Switching

Part of the Lean 4 formalization of `other/appt-spectral-moments` (Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open scoped BigOperators
open Filter Topology

/-! ### 2b. Unimodality of `h_p(D)`, Unconditional Continuous Root `D_*(p)`, & Unconditional
    Discrete `n_*(p)` -/

/-- Scaled single-spike switching function `h_p(D) = D^(p-1) A_p(D) = (D/(D+2))^p * (1 + (3^p -
    1)/D)`. -/
noncomputable def hSwitch (p D : ℝ) : ℝ :=
  (D / (D + 2)) ^ p * (1 + ((3 : ℝ) ^ p - 1) / D)

/-- Unique peak of `hSwitch p D` on `(0, ∞)`: `D_peak(p) = 2(p-1)(3^p - 1)/(3^p - 2p - 1)`. -/
noncomputable def dPeak (p : ℝ) : ℝ :=
  2 * (p - 1) * ((3 : ℝ) ^ p - 1) / ((3 : ℝ) ^ p - 2 * p - 1)

theorem three_rpow_gt_two_mul_add_one {p : ℝ} (hp : 2 ≤ p) : 2 * p + 1 < (3 : ℝ) ^ p := by
  have h2p : p + 1 < (2 : ℝ) ^ p := two_rpow_gt_add_one (by linarith)
  have h32 : (9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ p := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2) hp
    norm_num at this; exact this
  have hmul : (3 : ℝ) ^ p = (3 / 2 : ℝ) ^ p * (2 : ℝ) ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
  rw [hmul]
  nlinarith

theorem hSwitch_eq_firstMoment_mul {d : ℕ} {p : ℝ} (hd : 0 < d) :
    hSwitch p (d : ℝ) = (d : ℝ) ^ (p - 1) * firstMoment d p := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  dsimp only [hSwitch, firstMoment]
  rw [Real.div_rpow hd_pos.le hd2.le]
  have hsplit : (d : ℝ) ^ p = (d : ℝ) * (d : ℝ) ^ (p - 1) := by
    calc (d : ℝ) ^ p = (d : ℝ) ^ (1 + (p - 1)) := by congr 1; ring
    _ = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (p - 1) := Real.rpow_add hd_pos _ _
    _ = (d : ℝ) * (d : ℝ) ^ (p - 1) := by rw [Real.rpow_one]
  rw [hsplit]
  have hden : ((d : ℝ) + 2) ^ p ≠ 0 := (Real.rpow_pos_of_pos hd2 p).ne'
  field_simp [hd_pos.ne', hden]
  ring

theorem hSwitch_eq_frac {p D : ℝ} (hD : 0 < D) :
    hSwitch p D = D ^ (p - 1) * (D + (3 : ℝ) ^ p - 1) / (D + 2) ^ p := by
  have hD2 : 0 < D + 2 := by linarith
  dsimp only [hSwitch]
  rw [Real.div_rpow hD.le hD2.le]
  have hsplit : D ^ p = D * D ^ (p - 1) := by
    calc D ^ p = D ^ (1 + (p - 1)) := by congr 1; ring
    _ = D ^ (1 : ℝ) * D ^ (p - 1) := Real.rpow_add hD _ _
    _ = D * D ^ (p - 1) := by rw [Real.rpow_one]
  rw [hsplit]
  have hden : (D + 2) ^ p ≠ 0 := (Real.rpow_pos_of_pos hD2 p).ne'
  field_simp [hD.ne', hden]
  ring

/-- Exact derivative of `hSwitch p` on `(0, ∞)` (linear numerator in `D`!). -/
theorem hasDerivAt_hSwitch {p D : ℝ} (hD : 0 < D) :
    HasDerivAt (hSwitch p)
      (D ^ (p - 2) * (2 * (p - 1) * ((3 : ℝ) ^ p - 1) - ((3 : ℝ) ^ p - 2 * p - 1) * D) /
        (D + 2) ^ (p + 1)) D := by
  have hD2 : 0 < D + 2 := by linarith
  have hcongr : hSwitch p =ᶠ[𝓝 D] fun t => t ^ (p - 1) * (t + (3 : ℝ) ^ p - 1) / (t + 2) ^ p := by
    filter_upwards [eventually_gt_nhds hD] with t ht
    exact hSwitch_eq_frac ht
  have hf1 : HasDerivAt (fun t : ℝ => t ^ (p - 1)) ((p - 1) * D ^ (p - 2)) D := by
    have h := (hasDerivAt_id D).rpow_const (p := p - 1) (Or.inl hD.ne')
    have hsub : p - 1 - 1 = p - 2 := by ring
    simpa [one_mul, hsub, mul_comm] using h
  have hf2 : HasDerivAt (fun t : ℝ => t + (3 : ℝ) ^ p - 1) 1 D := by
    simpa using ((hasDerivAt_id D).add_const ((3 : ℝ) ^ p)).sub_const 1
  have hnum := hf1.mul hf2
  have hden : HasDerivAt (fun t : ℝ => (t + 2) ^ p) (p * (D + 2) ^ (p - 1)) D := by
    have h := ((hasDerivAt_id D).add_const 2).rpow_const (p := p) (Or.inl hD2.ne')
    simpa [one_mul, mul_comm] using h
  have hq := (hnum.div hden (Real.rpow_pos_of_pos hD2 p).ne').congr_of_eventuallyEq hcongr
  have hrew :
      ((((p - 1) * D ^ (p - 2) * (D + (3 : ℝ) ^ p - 1) + D ^ (p - 1) * 1) * (D + 2) ^ p -
        D ^ (p - 1) * (D + (3 : ℝ) ^ p - 1) * (p * (D + 2) ^ (p - 1))) / ((D + 2) ^ p) ^ 2) =
      D ^ (p - 2) * (2 * (p - 1) * ((3 : ℝ) ^ p - 1) - ((3 : ℝ) ^ p - 2 * p - 1) * D) /
        (D + 2) ^ (p + 1) := by
    have hDsp : D ^ (p - 1) = D * D ^ (p - 2) := by
      calc D ^ (p - 1) = D ^ (1 + (p - 2)) := by congr 1; ring
      _ = D ^ (1 : ℝ) * D ^ (p - 2) := Real.rpow_add hD _ _
      _ = D * D ^ (p - 2) := by rw [Real.rpow_one]
    have h2sp1 : (D + 2) ^ p = (D + 2) * (D + 2) ^ (p - 1) := by
      calc (D + 2) ^ p = (D + 2) ^ (1 + (p - 1)) := by congr 1; ring
      _ = (D + 2) ^ (1 : ℝ) * (D + 2) ^ (p - 1) := Real.rpow_add hD2 _ _
      _ = (D + 2) * (D + 2) ^ (p - 1) := by rw [Real.rpow_one]
    have h2sp2 : (D + 2) ^ (p + 1) = (D + 2) * (D + 2) ^ p := by
      calc (D + 2) ^ (p + 1) = (D + 2) ^ (1 + p) := by congr 1; ring
      _ = (D + 2) ^ (1 : ℝ) * (D + 2) ^ p := Real.rpow_add hD2 _ _
      _ = (D + 2) * (D + 2) ^ p := by rw [Real.rpow_one]
    have hsq : ((D + 2) ^ p) ^ 2 = (D + 2) ^ (p - 1) * (D + 2) ^ (p + 1) := by
      rw [sq, h2sp2, h2sp1]; ring
    rw [hsq, hDsp]
    nth_rw 1 [h2sp1]
    have h1 : (D + 2) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hD2 _).ne'
    have h2 : (D + 2) ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos hD2 _).ne'
    field_simp [h1, h2]
    ring
  simp only [Pi.mul_apply] at hq
  rwa [hrew] at hq

theorem dPeak_pos {p : ℝ} (hp : 2 ≤ p) : 0 < dPeak p := by
  dsimp only [dPeak]
  have h3p := three_rpow_gt_two_mul_add_one hp
  exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem hSwitch_strictMonoOn {p a : ℝ} (hp : 2 ≤ p) (ha : 0 < a) :
    StrictMonoOn (hSwitch p) (Set.Icc a (dPeak p)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a (dPeak p))
  · intro x hx
    exact (hasDerivAt_hSwitch (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hxpos : 0 < x := ha.trans hx.1
    rw [(hasDerivAt_hSwitch hxpos).deriv]
    have hden_pos : 0 < (3 : ℝ) ^ p - 2 * p - 1 := by linarith [three_rpow_gt_two_mul_add_one hp]
    have hnum : 0 < 2 * (p - 1) * ((3 : ℝ) ^ p - 1) - ((3 : ℝ) ^ p - 2 * p - 1) * x := by
      have hlt : x < dPeak p := hx.2
      dsimp only [dPeak] at hlt
      rw [lt_div_iff₀ hden_pos] at hlt
      linarith
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hxpos _) hnum)
      (Real.rpow_pos_of_pos (by linarith : 0 < x + 2) _)

theorem hSwitch_strictAntiOn {p : ℝ} (hp : 2 ≤ p) :
    StrictAntiOn (hSwitch p) (Set.Ici (dPeak p)) := by
  have hdp := dPeak_pos hp
  apply strictAntiOn_of_deriv_neg (convex_Ici (dPeak p))
  · intro x hx
    exact (hasDerivAt_hSwitch (lt_of_lt_of_le hdp hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxpos : 0 < x := hdp.trans hx
    rw [(hasDerivAt_hSwitch hxpos).deriv]
    have hden_pos : 0 < (3 : ℝ) ^ p - 2 * p - 1 := by linarith [three_rpow_gt_two_mul_add_one hp]
    have hnum : 2 * (p - 1) * ((3 : ℝ) ^ p - 1) - ((3 : ℝ) ^ p - 2 * p - 1) * x < 0 := by
      have hgt : dPeak p < x := hx
      dsimp only [dPeak] at hgt
      rw [div_lt_iff₀ hden_pos] at hgt
      linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hxpos _) hnum)
      (Real.rpow_pos_of_pos (by linarith : 0 < x + 2) _)

/-- Unimodality endpoint lower bound: for any `p ≥ 2` and `0 < a ≤ D ≤ b`,
`min (hSwitch p a) (hSwitch p b) ≤ hSwitch p D`. -/
theorem min_le_hSwitch_of_mem_Icc {p a b D : ℝ} (hp : 2 ≤ p) (ha : 0 < a) (haD : a ≤
  D) (hDb : D ≤ b) :
    min (hSwitch p a) (hSwitch p b) ≤ hSwitch p D := by
  by_cases hle : D ≤ dPeak p
  · exact (min_le_left _ _).trans ((hSwitch_strictMonoOn hp ha).monotoneOn ⟨le_rfl,
    haD.trans hle⟩ ⟨haD, hle⟩ haD)
  · push Not at hle
    exact (min_le_right _ _).trans ((hSwitch_strictAntiOn hp).antitoneOn hle.le
      (hle.le.trans hDb) hDb)

theorem GEnv_gt_one {p : ℝ} (hp : 2 ≤ p) : 1 < GEnv p := by
  have hle := gRatio_le_GEnv (by linarith : 1 < p) (by norm_num : (0 : ℝ) ≤ 1 / 3)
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
        have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) hp3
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

private theorem three_mul_lt_two_rpow {p : ℝ} (hp : 8 ≤ p) : 3 * p < (2 : ℝ) ^ p := by
  have h2_8 : (256 : ℝ) ≤ (2 : ℝ) ^ (8 : ℝ) := by norm_num
  have hpow_ge : 1 + (p - 8) / 2 ≤ (2 : ℝ) ^ (p - 8) := by
    have hlog : (1 / 2 : ℝ) < Real.log 2 := by
      rw [div_lt_iff₀ (by norm_num), mul_comm, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      have he : Real.exp 1 < (2 : ℝ) ^ (2 : ℝ) := by
        have := Real.exp_one_lt_d9; norm_num; linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log ((2 : ℝ) ^ (2 : ℝ)) := Real.log_lt_log (Real.exp_pos 1) he
    have hadd := Real.add_one_le_exp (Real.log 2 * (p - 8))
    rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hadd
    nlinarith
  have hsplit : (2 : ℝ) ^ p = (2 : ℝ) ^ (8 : ℝ) * (2 : ℝ) ^ (p - 8) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [hsplit]; nlinarith

private theorem three_mul_lt_three_halves_rpow {p : ℝ} (hp : 8 ≤
  p) : 3 * p < (3 / 2 : ℝ) ^ p := by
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

theorem dPeak_lt_two_mul {p : ℝ} (hp : 8 ≤ p) : dPeak p < 2 * p := by
  dsimp only [dPeak]
  have hden : 0 < (3 : ℝ) ^ p - 2 * p - 1 := by
    linarith [three_rpow_gt_two_mul_add_one (by linarith : 2 ≤ p)]
  rw [div_lt_iff₀ hden]
  have h1 := three_mul_lt_two_rpow hp
  have h2 := three_mul_lt_three_halves_rpow hp
  have h3p : (3 : ℝ) ^ p = (3 / 2 : ℝ) ^ p * (2 : ℝ) ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
  have h9p2 : 9 * p ^ 2 < (3 : ℝ) ^ p := by rw [h3p]; nlinarith
  nlinarith

theorem GEnv_lt_hSwitch_of_le_two_mul {p D : ℝ} (hp : 8 ≤ p) (hD9 : 9 ≤ D) (hD2p : D ≤ 2 * p) :
    GEnv p < hSwitch p D := by
  by_contra hle
  push Not at hle
  have hlb := switching_lower_bound hp hD9 hle
  have hGpos : 0 < GEnv p := lt_trans (by positivity) (GEnv_gt_lower (by linarith))
  have hGub : GEnv p < (2 : ℝ) ^ p / (p - 1) := GEnv_lt_two_pow_div (by linarith)
  have h32 : (25 : ℝ) ≤ (3 / 2 : ℝ) ^ p := by
    have h8 : (25 : ℝ) ≤ (3 / 2 : ℝ) ^ (8 : ℝ) := by norm_num
    exact h8.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)
  have h32_lt : 3 * p < (3 / 2 : ℝ) ^ p := three_mul_lt_three_halves_rpow hp
  have h3p : (3 : ℝ) ^ p = (3 / 2 : ℝ) ^ p * (2 : ℝ) ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
  have hdiv : (p - 1) * (3 / 2 : ℝ) ^ p < (3 : ℝ) ^ p / GEnv p := by
    rw [lt_div_iff₀ hGpos, h3p]
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    have hmul :=
      mul_lt_mul_of_pos_left hGub (mul_pos (by linarith : 0 <
      p - 1) (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<3/2) p))
    have hcancel : (p - 1) * (3 / 2 : ℝ) ^ p * ((2 : ℝ) ^ p / (p - 1)) =
      (3 / 2 : ℝ) ^ p * (2 : ℝ) ^ p := by
      field_simp [(by linarith : p - 1 ≠ 0)]
    linarith
  nlinarith

/-- **Unconditional Existence and Uniqueness of the Physical Continuous Switching Root `D_*(p) ≥
  9` (`p ≥ 8`):**
for every real `p ≥ 8`, there is a UNIQUE real `D ≥ 9` solving `hSwitch p D = GEnv p`. -/
theorem existsUnique_continuous_switch {p : ℝ} (hp : 8 ≤ p) :
    ∃! D : ℝ, 9 ≤ D ∧ hSwitch p D = GEnv p := by
  have hG1 : 1 < GEnv p := GEnv_gt_one (by linarith)
  have h3p1 : (1 : ℝ) < (3 : ℝ) ^ p := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) <
      3) (by linarith : (0 : ℝ) < p)
    simpa using this
  set U : ℝ := ((3 : ℝ) ^ p - 1) / (GEnv p - 1)
  have h2p_gt : GEnv p < hSwitch p (2 * p) :=
    GEnv_lt_hSwitch_of_le_two_mul hp (by linarith) le_rfl
  have h2p_lt_U : 2 * p < U := by
    have hpow : (2 * p / (2 * p + 2)) ^ p < 1 :=
      Real.rpow_lt_one (by positivity) ((div_lt_one (by linarith)).mpr (by linarith))
        (by linarith)
    have hfac : 0 < 1 + ((3 : ℝ) ^ p - 1) / (2 * p) := by
      have : 0 < ((3 : ℝ) ^ p - 1) / (2 * p) := div_pos (by linarith) (by linarith)
      linarith
    have hlt : hSwitch p (2 * p) < 1 + ((3 : ℝ) ^ p - 1) / (2 * p) := by
      dsimp only [hSwitch]; exact mul_lt_of_lt_one_left hfac hpow
    have hGlt : GEnv p - 1 < ((3 : ℝ) ^ p - 1) / (2 * p) := by linarith
    dsimp only [U]
    rw [lt_div_iff₀ (sub_pos.mpr hG1)]
    have hm := mul_lt_mul_of_pos_right hGlt (by linarith : 0 < 2 * p)
    rwa [div_mul_cancel₀ _ (by linarith : 2 * p ≠ 0), mul_comm] at hm
  have hU_pos : 0 < U := by linarith
  have hU_lt : hSwitch p U < GEnv p := by
    have hpow : (U / (U + 2)) ^ p < 1 :=
      Real.rpow_lt_one (by positivity) ((div_lt_one (by linarith)).mpr (by linarith))
        (by linarith)
    have hfac : 1 + ((3 : ℝ) ^ p - 1) / U = GEnv p := by
      dsimp only [U]
      field_simp [(sub_pos.mpr hG1).ne', (by linarith : (3 : ℝ) ^ p - 1 ≠ 0)]
      ring
    dsimp only [hSwitch]
    rw [hfac]
    exact mul_lt_of_lt_one_left (by linarith) hpow
  have hcont : ContinuousOn (hSwitch p) (Set.Icc (2 * p) U) := fun x hx =>
    (hasDerivAt_hSwitch (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hmem : GEnv p ∈ Set.Icc (hSwitch p U) (hSwitch p (2 * p)) := ⟨hU_lt.le, h2p_gt.le⟩
  obtain ⟨D, hD_mem, hD_eq⟩ := intermediate_value_Icc' h2p_lt_U.le hcont hmem
  refine ⟨D, ⟨by linarith [hD_mem.1], hD_eq⟩, ?_⟩
  intro D' ⟨hD'9, hD'eq⟩
  have hD_gt_2p : 2 * p < D := by
    by_contra hle; push Not at hle
    linarith [GEnv_lt_hSwitch_of_le_two_mul hp (by linarith [hD_mem.1]) hle]
  have hD'_gt_2p : 2 * p < D' := by
    by_contra hle; push Not at hle
    linarith [GEnv_lt_hSwitch_of_le_two_mul hp hD'9 hle]
  have hdp := dPeak_lt_two_mul hp
  have hinj := (hSwitch_strictAntiOn (by linarith : 2 ≤ p)).injOn
  exact hinj (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith))
    (hD'eq.trans hD_eq.symm)

/-- The canonical continuous switching dimension `D_*(p)` (unique root `≥ 9` for `p ≥ 8`). -/
noncomputable def continuousSwitchDim (p : ℝ) : ℝ :=
  if h : 8 ≤ p then (existsUnique_continuous_switch h).choose else 9

theorem continuousSwitchDim_spec {p : ℝ} (hp : 8 ≤ p) :
    9 ≤ continuousSwitchDim p ∧ hSwitch p (continuousSwitchDim p) = GEnv p := by
  simp only [continuousSwitchDim, dite_eq_left hp]
  exact (existsUnique_continuous_switch hp).choose_spec.1

theorem continuousSwitchDim_bounds {p : ℝ} (hp : 8 ≤ p) :
    (3 : ℝ) ^ p / GEnv p - 2 * p - 2 < continuousSwitchDim p ∧
    continuousSwitchDim p < ((3 : ℝ) ^ p - 1) / (GEnv p - 1) := by
  obtain ⟨h9, heq⟩ := continuousSwitchDim_spec hp
  exact ⟨switching_lower_bound hp h9 heq.le,
    switching_upper_bound (by linarith) (by linarith) heq⟩

/-- **Unconditional Continuous Switching Asymptotic Theorem:**
`n_*^{cont}(p) / ((e/3) * p * (3/2)^p) → 1` as `p → ∞` with ZERO assumptions! -/
theorem continuous_switching_asymptotic :
    Tendsto (fun p : ℝ => (continuousSwitchDim p / 3) / ((Real.exp 1 / 3) * p * (3 / 2 : ℝ) ^ p))
      atTop (𝓝 1) := by
  apply switching_asymptotic continuousSwitchDim
  · filter_upwards [eventually_ge_atTop (8 : ℝ)] with p hp
    exact (continuousSwitchDim_spec hp).1
  · filter_upwards [eventually_ge_atTop (8 : ℝ)] with p hp
    exact (continuousSwitchDim_spec hp).2.le
  · filter_upwards [eventually_ge_atTop (8 : ℝ)] with p hp
    linarith [(continuousSwitchDim_bounds hp).2]

/-- Exact discrete integer switching set: all `n ≥ 3` where some admissible ratio-two state beats
    `A_p(3n)`. -/
def discreteSwitchSet (p : ℝ) : Set ℕ :=
  {n : ℕ | 3 ≤ n ∧ ∃ k : ℕ,
    3 ≤ k ∧ k ≤ 3 * n - 6 ∧ firstMoment (3 * n) p < ratioMoment (3 * n) k p}

/-- Exact discrete integer switching dimension `n_*(p) = inf {n ≥ 3 | max_k F_p(3n, k) >
    A_p(3n)}`. -/
noncomputable def discreteSwitchDim (p : ℝ) : ℕ :=
  sInf (discreteSwitchSet p)

/-- Unconditional discrete switching upper & lower bounds for every real `p ≥ 8`:
`discreteSwitchSet p` is nonempty, and its minimum `n_*(p) = discreteSwitchDim p` obeys
`3^p / G(p) - 2p - 2 < 3 * n_*(p) ≤ (3^p - 1 + 2^p) / (G(p) - 1) + 3`! -/
theorem discreteSwitchDim_bounds {p : ℝ} (hp : 8 ≤ p) :
    discreteSwitchDim p ∈ discreteSwitchSet p ∧
    (3 : ℝ) ^ p / GEnv p - 2 * p - 2 < 3 * (discreteSwitchDim p : ℝ) ∧
    3 * (discreteSwitchDim p : ℝ) ≤ ((3 : ℝ) ^ p - 1 + (2 : ℝ) ^ p) / (GEnv p - 1) + 3 := by
  have hp1 : 1 < p := by linarith
  have hp2 : 2 ≤ p := by linarith
  have hG1 : 1 < GEnv p := GEnv_gt_one hp2
  have hGpos : 0 < GEnv p := by linarith
  have hGub : GEnv p < (2 : ℝ) ^ p / (p - 1) := GEnv_lt_two_pow_div hp2
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have h3p_pos : (0 : ℝ) < (3 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have h3p1 : (1 : ℝ) < (3 : ℝ) ^ p := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) <
      3) (by linarith : (0 : ℝ) < p)
    simpa using this
  -- Choose `n1 = ⌊((3^p - 1 + 2^p)/(GEnv p - 1))/3⌋ + 1` so `D0 < 3*n1 ≤ D0 + 3`!
  set D0 : ℝ := ((3 : ℝ) ^ p - 1 + (2 : ℝ) ^ p) / (GEnv p - 1)
  have hD0_pos : 0 < D0 := div_pos (by linarith) (sub_pos.mpr hG1)
  set n1 : ℕ := Nat.floor (D0 / 3) + 1
  have hn1_gt : D0 < 3 * (n1 : ℝ) := by
    have hfl : D0 / 3 < (n1 : ℝ) := by
      dsimp only [n1]; push_cast; exact Nat.lt_floor_add_one _
    linarith
  have hn1_le : 3 * (n1 : ℝ) ≤ D0 + 3 := by
    have hfl : (Nat.floor (D0 / 3) : ℝ) ≤ D0 / 3 := Nat.floor_le (by positivity)
    dsimp only [n1]; push_cast; linarith
  -- Lower bound `D0 > (p - 1) * (3/2)^p > 175` so `n1 ≥ 59 ≥ 3`!
  have h32_ge : (25 : ℝ) ≤ (3 / 2 : ℝ) ^ p := by
    have h8 : (25 : ℝ) ≤ (3 / 2 : ℝ) ^ (8 : ℝ) := by norm_num
    exact h8.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)
  have hD0_lb : (p - 1) * (3 / 2 : ℝ) ^ p < D0 := by
    have h3p_eq : (3 : ℝ) ^ p = (3 / 2 : ℝ) ^ p * (2 : ℝ) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
    have hlt1 : (3 : ℝ) ^ p / GEnv p < D0 := by
      dsimp only [D0]
      rw [div_lt_div_iff₀ hGpos (sub_pos.mpr hG1)]
      have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := by linarith [three_mul_lt_two_rpow hp]
      nlinarith
    have hlt2 : (p - 1) * (3 / 2 : ℝ) ^ p < (3 : ℝ) ^ p / GEnv p := by
      rw [lt_div_iff₀ hGpos, h3p_eq]
      have hmul :=
        mul_lt_mul_of_pos_left hGub (mul_pos (by linarith : 0 <
        p - 1) (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<3/2) p))
      have hcancel : (p - 1) * (3 / 2 : ℝ) ^ p * ((2 : ℝ) ^ p / (p - 1)) =
        (3 / 2 : ℝ) ^ p * (2 : ℝ) ^ p := by
        field_simp [(by linarith : p - 1 ≠ 0)]
      linarith
    exact hlt2.trans hlt1
  have hd1_175 : (175 : ℝ) < 3 * (n1 : ℝ) := by nlinarith
  have hn1_3 : 3 ≤ n1 := by
    have : (3 : ℝ) ≤ (n1 : ℝ) := by linarith
    exact_mod_cast this
  -- Choose `k0 = ⌊(3 * n1) * xStar p⌋` and show `3 ≤ k0 ≤ 3 * n1 - 6`!
  set d1 : ℕ := 3 * n1
  have hd1_cast : (d1 : ℝ) = 3 * (n1 : ℝ) := by dsimp only [d1]; push_cast; ring
  have hd1_pos : (0 : ℝ) < (d1 : ℝ) := by linarith
  have hxS_pos : 0 < xStar p := xStar_pos hp1
  have hxS_lb : 1 / (2 * (p - 1)) ≤ xStar p := by
    dsimp only [xStar]
    have hc : 0 < (2 : ℝ) ^ p - 1 := by linarith [three_mul_lt_two_rpow hp]
    rw [div_le_div_iff₀ (by linarith) (mul_pos (by linarith) hc)]
    have h3p2 := three_mul_lt_two_rpow hp
    nlinarith
  have hxS_ub : xStar p < 1 / (p - 1) := by
    dsimp only [xStar]
    have hc : 0 < (2 : ℝ) ^ p - 1 := by linarith [three_mul_lt_two_rpow hp]
    rw [div_lt_div_iff₀ (mul_pos (by linarith) hc) (by linarith)]
    nlinarith
  set k0 : ℕ := Nat.floor ((d1 : ℝ) * xStar p)
  have hk0_le : (k0 : ℝ) ≤ (d1 : ℝ) * xStar p := Nat.floor_le (by positivity)
  have hk0_gt : (d1 : ℝ) * xStar p - 1 < (k0 : ℝ) := by
    have := Nat.lt_floor_add_one ((d1 : ℝ) * xStar p)
    dsimp only [k0]; linarith
  have hk0_ge3 : 3 ≤ k0 := by
    have hprod : (4 : ℝ) < (d1 : ℝ) * xStar p := by
      have h1 : (p - 1) * (3 / 2 : ℝ) ^ p * (1 / (2 * (p - 1))) = (3 / 2 : ℝ) ^ p / 2 := by
        field_simp [(by linarith : p - 1 ≠ 0)]
      have h2 : (p - 1) * (3 / 2 : ℝ) ^ p * (1 / (2 * (p - 1))) ≤ (d1 : ℝ) * xStar p := by
        have hle1 : (p - 1) * (3 / 2 : ℝ) ^ p ≤ (d1 : ℝ) := by linarith
        exact mul_le_mul hle1 hxS_lb (by positivity) hd1_pos.le
      linarith
    have : (3 : ℝ) ≤ (k0 : ℝ) := by linarith
    exact_mod_cast this
  have hk0_le_hi : k0 ≤ d1 - 6 := by
    have h1 : (k0 : ℝ) ≤ (d1 : ℝ) / 7 := by
      have hlt : xStar p ≤ 1 / 7 :=
        hxS_ub.le.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
      have := mul_le_mul_of_nonneg_left hlt hd1_pos.le
      linarith
    have : (k0 : ℝ) + 6 ≤ (d1 : ℝ) := by linarith
    have hnat : k0 + 6 ≤ d1 := by exact_mod_cast this
    omega
  -- Show `firstMoment d1 p < ratioMoment d1 k0 p` via zero-calculus algebraic lower bound on
  -- `gRatio`!
  have hn1_mem : n1 ∈ discreteSwitchSet p := by
    refine ⟨hn1_3, k0, hk0_ge3, hk0_le_hi, ?_⟩
    have hdp_pos : (0 : ℝ) < (d1 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hd1_pos _
    rw [ratioMoment_eq_gRatio_div (by omega : 0 < d1)]
    have hA : firstMoment d1 p = hSwitch p (d1 : ℝ) / (d1 : ℝ) ^ (p - 1) := by
      rw [hSwitch_eq_firstMoment_mul (by omega : 0 < d1), mul_div_cancel_left₀ _ hdp_pos.ne']
    rw [hA, div_lt_div_iff_of_pos_right hdp_pos]
    -- Show `hSwitch p d1 < 1 + (3^p - 1)/d1 < GEnv p - 2^p / d1 < gRatio p (k0 / d1)`!
    have hstep1 : hSwitch p (d1 : ℝ) < 1 + ((3 : ℝ) ^ p - 1) / (d1 : ℝ) := by
      have hpow : ((d1 : ℝ) / ((d1 : ℝ) + 2)) ^ p < 1 :=
        Real.rpow_lt_one (by positivity) ((div_lt_one (by linarith)).mpr (by linarith))
          (by linarith)
      have hfac : 0 < 1 + ((3 : ℝ) ^ p - 1) / (d1 : ℝ) := by
        have : 0 < ((3 : ℝ) ^ p - 1) / (d1 : ℝ) := div_pos (by linarith) hd1_pos
        linarith
      dsimp only [hSwitch]; exact mul_lt_of_lt_one_left hfac hpow
    have hstep2 : 1 + ((3 : ℝ) ^ p - 1) / (d1 : ℝ) < GEnv p - (2 : ℝ) ^ p / (d1 : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right (by linarith : D0 < (d1 : ℝ)) (sub_pos.mpr hG1)
      have hD0_mul : D0 * (GEnv p - 1) = (3 : ℝ) ^ p - 1 + (2 : ℝ) ^ p :=
        div_mul_cancel₀ _ (sub_pos.mpr hG1).ne'
      rw [hD0_mul] at hmul
      have hdiv :=
        (div_lt_iff₀ hd1_pos).mpr (by linarith : (3 : ℝ) ^ p - 1 + (2 : ℝ) ^ p <
        (GEnv p - 1) * (d1 : ℝ))
      rw [add_div] at hdiv
      linarith
    have hstep3 : GEnv p - (2 : ℝ) ^ p / (d1 : ℝ) < gRatio p ((k0 : ℝ) / (d1 : ℝ)) := by
      have ha_le : (k0 : ℝ) / (d1 : ℝ) ≤ xStar p := (div_le_iff₀ hd1_pos).mpr (by linarith)
      have ha_gt : xStar p - 1 / (d1 : ℝ) < (k0 : ℝ) / (d1 : ℝ) := by
        rw [lt_div_iff₀ hd1_pos]
        have hrew : (xStar p - 1 / (d1 : ℝ)) * (d1 : ℝ) = (d1 : ℝ) * xStar p - 1 := by
          field_simp [hd1_pos.ne']
        linarith
      have hden_le : (1 + (k0 : ℝ) / (d1 : ℝ)) ^ p ≤ (1 + xStar p) ^ p :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      have hden_pos1 : 0 < (1 + (k0 : ℝ) / (d1 : ℝ)) ^ p := Real.rpow_pos_of_pos (by positivity) p
      have hden_pos2 : 0 < (1 + xStar p) ^ p := Real.rpow_pos_of_pos (by linarith) p
      have hden_gt1 : 1 < (1 + xStar p) ^ p :=
        Real.one_lt_rpow (by linarith) (by linarith)
      have hnum_nn : 0 ≤ 1 + ((2 : ℝ) ^ p - 1) * ((k0 : ℝ) / (d1 : ℝ)) := by
        have : 0 ≤ (2 : ℝ) ^ p - 1 := by linarith [three_mul_lt_two_rpow hp]
        positivity
      have h1 : (1 + ((2 : ℝ) ^ p - 1) * ((k0 : ℝ) / (d1 : ℝ))) / (1 + xStar p) ^ p ≤
          gRatio p ((k0 : ℝ) / (d1 : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nn hden_pos1 hden_le
      have h2 : GEnv p - ((2 : ℝ) ^ p - 1) / ((d1 : ℝ) * (1 + xStar p) ^ p) <
          (1 + ((2 : ℝ) ^ p - 1) * ((k0 : ℝ) / (d1 : ℝ))) / (1 + xStar p) ^ p := by
        rw [← gRatio_xStar_eq_GEnv hp1]
        dsimp only [gRatio]
        have hrew : (1 + ((2 : ℝ) ^ p - 1) * xStar p) / (1 + xStar p) ^ p -
            ((2 : ℝ) ^ p - 1) / ((d1 : ℝ) * (1 + xStar p) ^ p) =
            (1 + ((2 : ℝ) ^ p - 1) * (xStar p - 1 / (d1 : ℝ))) / (1 + xStar p) ^ p := by
          field_simp [hd1_pos.ne', hden_pos2.ne']; ring
        rw [hrew]
        apply div_lt_div_of_pos_right _ hden_pos2
        have hc : 0 < (2 : ℝ) ^ p - 1 := by linarith [three_mul_lt_two_rpow hp]
        linarith [mul_lt_mul_of_pos_left ha_gt hc]
      have h3 : ((2 : ℝ) ^ p - 1) / ((d1 : ℝ) * (1 + xStar p) ^ p) < (2 : ℝ) ^ p / (d1 : ℝ) := by
        rw [div_lt_div_iff₀ (mul_pos hd1_pos hden_pos2) hd1_pos]
        have h1 : ((2 : ℝ) ^ p - 1) * (d1 : ℝ) < (2 : ℝ) ^ p * (d1 : ℝ) :=
          mul_lt_mul_of_pos_right (by linarith) hd1_pos
        have h2 : (2 : ℝ) ^ p * (d1 : ℝ) < (2 : ℝ) ^ p * (d1 : ℝ) * (1 + xStar p) ^ p :=
          lt_mul_of_one_lt_right (mul_pos h2p_pos hd1_pos) hden_gt1
        linarith
      linarith
    exact hstep1.trans (hstep2.trans hstep3)
  have hmem : discreteSwitchDim p ∈ discreteSwitchSet p := Nat.sInf_mem ⟨n1, hn1_mem⟩
  have hle_n1 : discreteSwitchDim p ≤ n1 := Nat.sInf_le hn1_mem
  refine ⟨hmem, ?_, ?_⟩
  · obtain ⟨hn3, k, _, _, hlt⟩ := hmem
    have hd_pos : 0 < 3 * discreteSwitchDim p := by omega
    have hdp_pos : (0 : ℝ) < ((3 * discreteSwitchDim p : ℕ) : ℝ) ^ (p - 1) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd_pos) _
    have hle_G := hlt.le.trans (ratioMoment_le_GEnv hd_pos hp1)
    have hsw : hSwitch p (3 * (discreteSwitchDim p : ℝ)) ≤ GEnv p := by
      have hcast : ((3 * discreteSwitchDim p : ℕ) : ℝ) = 3 * (discreteSwitchDim p : ℝ) := by
        push_cast; ring
      rw [← hcast, hSwitch_eq_firstMoment_mul hd_pos]
      have hm := mul_le_mul_of_nonneg_left hle_G hdp_pos.le
      rwa [mul_div_cancel₀ _ hdp_pos.ne'] at hm
    have h9 : (9 : ℝ) ≤ 3 * (discreteSwitchDim p : ℝ) := by
      have : (3 : ℝ) ≤ (discreteSwitchDim p : ℝ) := by exact_mod_cast hn3
      linarith
    exact switching_lower_bound hp h9 hsw
  · have hcast : (discreteSwitchDim p : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast hle_n1
    linarith

/-- **Unconditional Discrete Integer Switching Asymptotic Theorem:**
For the true discrete integer switching dimension `n_*(p) = discreteSwitchDim p`,
`n_*(p) / ((e/3) * p * (3/2)^p) → 1` as `p → ∞` with ZERO assumptions! -/
theorem discrete_switching_asymptotic :
    Tendsto (fun p : ℝ => (discreteSwitchDim p : ℝ) / ((Real.exp 1 / 3) * p * (3 / 2 : ℝ) ^ p))
      atTop (𝓝 1) := by
  -- Reduce to `continuous_switching_asymptotic`-style squeeze using `discreteSwitchDim_bounds`!
  have hratio_eq : ∀ p : ℝ,
      (discreteSwitchDim p : ℝ) / ((Real.exp 1 / 3) * p * (3 / 2 : ℝ) ^ p) =
        (3 * (discreteSwitchDim p : ℝ)) / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p) := by
    intro p; ring
  simp_rw [hratio_eq]
  have hinvG : Tendsto (fun p : ℝ => ((2 : ℝ) ^ p / (Real.exp 1 * p)) / GEnv p) atTop (𝓝 1) := by
    have h := GEnv_asymptotic.inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr fun p => by rw [inv_div]
  have h23_0 : Tendsto (fun p : ℝ => (2 / 3 : ℝ) ^ p) atTop (𝓝 0) := by
    have hrew : (fun p : ℝ => (2 / 3 : ℝ) ^ p) = fun p => Real.exp (-(Real.log (3 / 2)) * p) := by
      funext p
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      congr 1
      have hlog : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
        rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      rw [hlog]
    rw [hrew]
    have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hlog)).congr
      fun p => by simp only [Function.comp_apply, id_eq]; congr 1; ring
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
        rw [this]; field_simp [hlog.ne']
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
  have hlow_lim : Tendsto (fun p : ℝ =>
      ((2 : ℝ) ^ p / (Real.exp 1 * p)) / GEnv p - (2 * p +
        2) / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p))
      atTop (𝓝 1) := by
    have hsub0 : Tendsto (fun p : ℝ => (2 * p +
      2) / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun p : ℝ => (3 / Real.exp 1) * (2 / 3 : ℝ) ^ p) atTop (𝓝 0) := by
        simpa using h23_0.const_mul (3 / Real.exp 1)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp; positivity
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
        have hden : 0 < Real.exp 1 * p * (3 / 2 : ℝ) ^ p :=
          mul_pos (mul_pos (Real.exp_pos 1) (by linarith)) (Real.rpow_pos_of_pos (by norm_num) p)
        have h23 : (2 / 3 : ℝ) ^ p = ((3 / 2 : ℝ) ^ p)⁻¹ := by
          rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num)]
        have hrew : (3 / Real.exp 1) * (2 / 3 : ℝ) ^ p =
          (3 * p) / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p) := by
          rw [h23]; field_simp [(Real.exp_pos 1).ne', (by linarith : p ≠ 0),
            (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<3/2) p).ne']
        rw [hrew]; exact div_le_div_of_nonneg_right (by linarith) hden.le
    simpa using hinvG.sub hsub0
  have hhigh_lim : Tendsto (fun p : ℝ =>
      ((2 : ℝ) ^ p / (Real.exp 1 * p)) / GEnv p * (1 / (1 - (GEnv p)⁻¹)) * (1 + (2 / 3 : ℝ) ^ p) +
        3 / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun p : ℝ => 1 / (1 - (GEnv p)⁻¹)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x :=
        (1 : ℝ)).sub hG_inv0).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
      rw [sub_zero, inv_one] at h
      exact h.congr fun p => by simp [one_div]
    have h2 : Tendsto (fun p : ℝ => 1 + (2 / 3 : ℝ) ^ p) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add h23_0
    have h3 : Tendsto (fun p : ℝ => 3 / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p)) atTop (𝓝 0) := by
      have hb : Tendsto (fun p : ℝ => (3 / Real.exp 1) * (2 / 3 : ℝ) ^ p) atTop (𝓝 0) := by
        simpa using h23_0.const_mul (3 / Real.exp 1)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp; positivity
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
        have h23 : (2 / 3 : ℝ) ^ p = ((3 / 2 : ℝ) ^ p)⁻¹ := by
          rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num)]
        have hrew : (3 / Real.exp 1) * (2 / 3 : ℝ) ^ p = 3 / (Real.exp 1 * (3 / 2 : ℝ) ^ p) := by
          rw [h23]; field_simp [(Real.exp_pos 1).ne',
            (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<3/2) p).ne']
        rw [hrew]
        exact div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos (by norm_num) p))
          (by nlinarith [mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos (by norm_num :
            (0:ℝ)<3/2) p)])
    simpa using ((hinvG.mul h1).mul h2).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (8 : ℝ)] with p hp
    have hlb := (discreteSwitchDim_bounds hp).2.1
    have hden : 0 < Real.exp 1 * p * (3 / 2 : ℝ) ^ p :=
      mul_pos (mul_pos (Real.exp_pos 1) (by linarith)) (Real.rpow_pos_of_pos (by norm_num) p)
    have hGpos : 0 < GEnv p := lt_trans (by positivity) (GEnv_gt_lower (by linarith))
    have hrew : ((3 : ℝ) ^ p / GEnv p - 2 * p - 2) / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p) =
        ((2 : ℝ) ^ p / (Real.exp 1 * p)) / GEnv p - (2 * p +
          2) / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p) := by
      have h32 : (3 : ℝ) ^ p = (3 / 2 : ℝ) ^ p * (2 : ℝ) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
      rw [h32]
      field_simp [hGpos.ne', (Real.exp_pos 1).ne', (by linarith : p ≠ 0),
        (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<3/2) p).ne']
      ring
    rw [← hrew]
    exact div_le_div_of_nonneg_right hlb.le hden.le
  · filter_upwards [eventually_ge_atTop (8 : ℝ)] with p hp
    have hub := (discreteSwitchDim_bounds hp).2.2
    have hden : 0 < Real.exp 1 * p * (3 / 2 : ℝ) ^ p :=
      mul_pos (mul_pos (Real.exp_pos 1) (by linarith)) (Real.rpow_pos_of_pos (by norm_num) p)
    have hG1 : 1 < GEnv p := GEnv_gt_one (by linarith)
    have hGpos : 0 < GEnv p := by linarith
    have h1m : 0 < 1 - (GEnv p)⁻¹ := by rw [sub_pos, inv_lt_one₀ hGpos]; exact hG1
    have hstep1 : 3 * (discreteSwitchDim p : ℝ) ≤
      ((3 : ℝ) ^ p + (2 : ℝ) ^ p) / (GEnv p - 1) + 3 := by
      have hle1 : ((3 : ℝ) ^ p - 1 + (2 : ℝ) ^ p) / (GEnv p - 1) ≤
        ((3 : ℝ) ^ p + (2 : ℝ) ^ p) / (GEnv p - 1) :=
        div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hG1).le
      linarith
    have hrew : (((3 : ℝ) ^ p + (2 : ℝ) ^ p) / (GEnv p - 1) +
      3) / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p) =
        ((2 : ℝ) ^ p / (Real.exp 1 * p)) / GEnv p * (1 / (1 - (GEnv p)⁻¹)) * (1 +
          (2 / 3 : ℝ) ^ p) +
          3 / (Real.exp 1 * p * (3 / 2 : ℝ) ^ p) := by
      have h32 : (3 : ℝ) ^ p = (3 / 2 : ℝ) ^ p * (2 : ℝ) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
      have h23 : (2 / 3 : ℝ) ^ p = ((3 / 2 : ℝ) ^ p)⁻¹ := by
        rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num)]
      rw [h32, h23]
      have h1 : (3 / 2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
      have h2 : GEnv p - 1 ≠ 0 := (sub_pos.mpr hG1).ne'
      have h3 : 1 - (GEnv p)⁻¹ ≠ 0 := h1m.ne'
      field_simp [hGpos.ne', (Real.exp_pos 1).ne', (by linarith : p ≠ 0), h1, h2, h3]
    rw [← hrew]
    exact div_le_div_of_nonneg_right hstep1 hden.le

/-! ### 3. Exact Integer Switching Dimensions `n_*(p)` for `p = 2, 3, ..., 10` -/

/-- Strengthened exact integer switching specification:
`nStar ≥ 3` is the MINIMAL local dimension at which any ratio-two state beats `A_p(3n)`,
AND `kStar ∈ [3, 3*nStar - 6]` is the GLOBAL maximizer of `ratioMoment (3*nStar) k p` over
all `k` (in particular all admissible `3 ≤ k ≤ 3*nStar - 6`). -/
def IsExactSwitchDim (p : ℕ) (nStar kStar : ℕ) : Prop :=
  3 ≤ nStar ∧
  3 ≤ kStar ∧ kStar ≤ 3 * nStar - 6 ∧
  (∀ m : ℕ, 3 ≤ m → m < nStar →
    ∀ k : ℕ, ratioMoment (3 * m) k (p : ℝ) < firstMoment (3 * m) (p : ℝ)) ∧
  firstMoment (3 * nStar) (p : ℝ) < ratioMoment (3 * nStar) kStar (p : ℝ) ∧
  (∀ k : ℕ, 3 ≤ k → k ≤ 3 * nStar - 6 →
    ratioMoment (3 * nStar) k (p : ℝ) ≤ ratioMoment (3 * nStar) kStar (p : ℝ))

private theorem exact_switch_of_env {p nStar kStar : ℕ} (hp : 2 ≤ p) (hn : 4 ≤ nStar)
    (hk1 : 3 ≤ kStar) (hk2 : kStar ≤ 3 * nStar - 6)
    (h0 : GEnv (p : ℝ) / (9 : ℝ) ^ ((p : ℝ) - 1) < firstMoment 9 (p : ℝ))
    (h1 : GEnv (p : ℝ) / ((3 * (nStar - 1) : ℕ) : ℝ) ^ ((p : ℝ) - 1) <
      firstMoment (3 * (nStar - 1)) (p : ℝ))
    (h2 : firstMoment (3 * nStar) (p : ℝ) < ratioMoment (3 * nStar) kStar (p : ℝ))
    (hL : ratioMoment (3 * nStar) (kStar - 1) (p : ℝ) ≤ ratioMoment (3 * nStar) kStar (p : ℝ))
    (hR : ratioMoment (3 * nStar) (kStar + 1) (p : ℝ) ≤ ratioMoment (3 * nStar) kStar (p : ℝ)) :
    IsExactSwitchDim p nStar kStar := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) < (p : ℝ) := by linarith
  refine ⟨by omega, hk1, hk2, ?_, h2,
    fun k _ _ => ratioMoment_le_of_neighbors hp1 (by omega) (by omega) hL hR k⟩
  intro m hm3 hm_lt k
  have hd_pos : 0 < 3 * m := by omega
  have hdp_pos : (0 : ℝ) < ((3 * m : ℕ) : ℝ) ^ ((p : ℝ) - 1) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd_pos) _
  have hG_9 : GEnv (p : ℝ) < hSwitch (p : ℝ) 9 := by
    have h9p : (0 : ℝ) < (9 : ℝ) ^ ((p : ℝ) - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hm := mul_lt_mul_of_pos_left h0 h9p
    rw [mul_div_cancel₀ _ h9p.ne'] at hm
    have hrew : hSwitch (p : ℝ) 9 = (9 : ℝ) ^ ((p : ℝ) - 1) * firstMoment 9 (p : ℝ) := by
      simpa using hSwitch_eq_firstMoment_mul (d := 9) (p := (p : ℝ)) (by norm_num)
    rwa [hrew]
  have hG_hi : GEnv (p : ℝ) < hSwitch (p : ℝ) ((3 * (nStar - 1) : ℕ) : ℝ) := by
    have hhi_pos : 0 < 3 * (nStar - 1) := by omega
    have hhip : (0 : ℝ) < ((3 * (nStar - 1) : ℕ) : ℝ) ^ ((p : ℝ) - 1) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hhi_pos) _
    have hm := mul_lt_mul_of_pos_left h1 hhip
    rw [mul_div_cancel₀ _ hhip.ne'] at hm
    rwa [hSwitch_eq_firstMoment_mul hhi_pos]
  have hG_m : GEnv (p : ℝ) < hSwitch (p : ℝ) ((3 * m : ℕ) : ℝ) := by
    have hmin := min_le_hSwitch_of_mem_Icc (a := (9 : ℝ)) (b := ((3 * (nStar - 1) : ℕ) : ℝ))
      (D := ((3 * m : ℕ) : ℝ)) hp2 (by norm_num)
      (by exact_mod_cast (by omega : 9 ≤ 3 * m))
      (by exact_mod_cast (by omega : 3 * m ≤ 3 * (nStar - 1)))
    exact lt_of_lt_of_le (lt_min hG_9 hG_hi) hmin
  have hlt_first : GEnv (p : ℝ) / ((3 * m : ℕ) : ℝ) ^ ((p : ℝ) - 1) <
    firstMoment (3 * m) (p : ℝ) := by
    rw [div_lt_iff₀ hdp_pos, mul_comm, ← hSwitch_eq_firstMoment_mul hd_pos]
    exact hG_m
  exact lt_of_le_of_lt (ratioMoment_le_GEnv hd_pos hp1) hlt_first

/-- Exact integer switching dimensions `n_*(p)` and globally optimal multiplicities `k_*(p)`
for `p = 2, 3, 4, 5, 6, 7, 8, 9, 10`: `(9, 9), (14, 12), (23, 17), (38, 24), (63, 34),
(106, 50), (179, 74), (300, 111), (499, 165)`. -/
theorem exact_switch_p2 : IsExactSwitchDim 2 9 9 := by
  apply exact_switch_of_env (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [GEnv, firstMoment]
  · norm_num [GEnv, firstMoment]
  · norm_num [firstMoment, ratioMoment]
  · norm_num [ratioMoment]
  · norm_num [ratioMoment]

theorem exact_switch_p3 : IsExactSwitchDim 3 14 12 := by
  apply exact_switch_of_env (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [GEnv, firstMoment]
  · norm_num [GEnv, firstMoment]
  · norm_num [firstMoment, ratioMoment]
  · norm_num [ratioMoment]
  · norm_num [ratioMoment]

theorem exact_switch_p4 : IsExactSwitchDim 4 23 17 := by
  apply exact_switch_of_env (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [GEnv, firstMoment]
  · norm_num [GEnv, firstMoment]
  · norm_num [firstMoment, ratioMoment]
  · norm_num [ratioMoment]
  · norm_num [ratioMoment]

theorem exact_switch_p5 : IsExactSwitchDim 5 38 24 := by
  apply exact_switch_of_env (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [GEnv, firstMoment]
  · norm_num [GEnv, firstMoment]
  · norm_num [firstMoment, ratioMoment]
  · norm_num [ratioMoment]
  · norm_num [ratioMoment]

theorem exact_switch_p6 : IsExactSwitchDim 6 63 34 := by
  apply exact_switch_of_env (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [GEnv, firstMoment]
  · norm_num [GEnv, firstMoment]
  · norm_num [firstMoment, ratioMoment]
  · norm_num [ratioMoment]
  · norm_num [ratioMoment]

theorem exact_switch_p7 : IsExactSwitchDim 7 106 50 := by
  apply exact_switch_of_env (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [GEnv, firstMoment]
  · norm_num [GEnv, firstMoment]
  · norm_num [firstMoment, ratioMoment]
  · norm_num [ratioMoment]
  · norm_num [ratioMoment]

theorem exact_switch_p8 : IsExactSwitchDim 8 179 74 := by
  apply exact_switch_of_env (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [GEnv, firstMoment]
  · norm_num [GEnv, firstMoment]
  · norm_num [firstMoment, ratioMoment]
  · norm_num [ratioMoment]
  · norm_num [ratioMoment]

theorem exact_switch_p9 : IsExactSwitchDim 9 300 111 := by
  apply exact_switch_of_env (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [GEnv, firstMoment]
  · norm_num [GEnv, firstMoment]
  · norm_num [firstMoment, ratioMoment]
  · norm_num [ratioMoment]
  · norm_num [ratioMoment]

theorem exact_switch_p10 : IsExactSwitchDim 10 499 165 := by
  apply exact_switch_of_env (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [GEnv, firstMoment]
  · norm_num [GEnv, firstMoment]
  · norm_num [firstMoment, ratioMoment]
  · norm_num [ratioMoment]
  · norm_num [ratioMoment]

/-! ### 4. All-Integer `p ≥ 2` Uniqueness of Adjacent Multiplicity in the Ratio-Two Family -/

/-- For EVERY integer `p ≥ 2` and EVERY `d ≥ 9`, `k ≥ 3`, adjacent multiplicities `k` and `k + 1`
in the ratio-two family NEVER tie: `ratioMoment d k p ≠ ratioMoment d (k + 1) p`!
(One-line coprimality generalization of Song's `p = 3, 4, 5` argument to ALL integers `p ≥ 2`.) -/
theorem ratioMoment_no_adjacent_tie_int (p d k : ℕ) (hp : 2 ≤ p) (hd : 9 ≤ d) (hk : 3 ≤ k) :
    ratioMoment d k (p : ℝ) ≠ ratioMoment d (k + 1) (p : ℝ) := by
  intro heq
  dsimp only [ratioMoment] at heq
  have h1 : (0 : ℝ) < (d : ℝ) + (k : ℝ) := by positivity
  have h2 : (0 : ℝ) < (d : ℝ) + ((k + 1 : ℕ) : ℝ) := by positivity
  have hden1 : ((d : ℝ) + (k : ℝ)) ^ (p : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1 _).ne'
  have hden2 : ((d : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ (p : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h2 _).ne'
  -- Clear denominators and cast back to `ℕ`!
  rw [div_eq_div_iff hden1 hden2] at heq
  have hnat : (d + (2 ^ p - 1) * k) * (d + k + 1) ^ p =
      (d + (2 ^ p - 1) * (k + 1)) * (d + k) ^ p := by
    have hcast : (((d + (2 ^ p - 1) * k) * (d + k + 1) ^ p : ℕ) : ℝ) =
        (((d + (2 ^ p - 1) * (k + 1)) * (d + k) ^ p : ℕ) : ℝ) := by
      have h2p : (1 : ℕ) ≤ 2 ^ p := Nat.one_le_two_pow
      push_cast [Nat.cast_sub h2p]
      have hr1 : ((d : ℝ) + (k : ℝ)) ^ (p : ℝ) = ((d : ℝ) + (k : ℝ)) ^ p := Real.rpow_natCast _ p
      have hr2 : ((d : ℝ) + ((k : ℝ) + 1)) ^ (p : ℝ) = ((d : ℝ) + (k : ℝ) + 1) ^ p := by
        rw [Real.rpow_natCast]; ring
      have hr3 : (2 : ℝ) ^ (p : ℝ) = (2 : ℝ) ^ p := Real.rpow_natCast 2 p
      rw [hr1, hr3] at heq
      have hsub : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hsub, hr2] at heq
      linarith
    exact Nat.cast_injective (R := ℝ) hcast
  set s : ℕ := d + k
  set t : ℕ := d + (2 ^ p - 1) * k
  have hs12 : 12 ≤ s := by omega
  have hcop : Nat.Coprime (s ^ p) ((s + 1) ^ p) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right s)).pow p p
  have hdvd_mul : s ^ p ∣ t * (s + 1) ^ p := by
    refine ⟨d + (2 ^ p - 1) * (k + 1), ?_⟩
    simpa [s, t, Nat.mul_comm] using hnat
  have hdvd_t : s ^ p ∣ t := hcop.dvd_of_dvd_mul_right hdvd_mul
  have ht_pos : 0 < t := by omega
  have hle : s ^ p ≤ t := Nat.le_of_dvd ht_pos hdvd_t
  -- Contradiction: `t ≤ 2^p * s`, whereas `s^(p-1) ≥ 12^(p-1) > 2^p` for all `p ≥ 2`!
  have ht_ub : t < 2 ^ p * s := by
    have h2p1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have h2p4 : 4 ≤ 2 ^ p := by
      calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    dsimp only [t, s]
    have : (2 ^ p - 1) * k + k = 2 ^ p * k := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k h2p1)]
    nlinarith
  have hsp_gt : 2 ^ p * s < s ^ p := by
    have hp1 : 1 ≤ p - 1 := by omega
    have hpow : 2 ^ p < s ^ (p - 1) := by
      -- Prove `2^p < 12^(p-1)` for all `p ≥ 2` by induction on `p`!
      have h12 : 2 ^ p < 12 ^ (p - 1) := by
        have hgen : ∀ m : ℕ, 2 ^ (2 + m) < 12 ^ (1 + m) := by
          intro m
          induction m with
          | zero => norm_num
          | succ m ih =>
            rw [show 2 + (m + 1) = (2 + m) + 1 by omega, show 1 + (m + 1) = (1 + m) + 1 by omega,
                pow_succ', pow_succ']
            omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp
        simpa [show 2 + m - 1 = 1 + m by omega] using hgen m
      exact lt_of_lt_of_le h12 (Nat.pow_le_pow_left hs12 (p - 1))
    have hsplit : s ^ p = s ^ (p - 1) * s := by
      nth_rw 1 [show p = (p - 1) + 1 by omega]
      rw [pow_succ]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_right hpow (by omega)
  omega

end APPTAllP

end

end Papers.appt_spectral_moments
