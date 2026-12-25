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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic

/-!
# Order2Master

Part of the Lean 4 formalization of `other/appt-spectral-moments` (Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open scoped BigOperators
open MeasureTheory

/-! ### 1. Exact Order-2 Integral Representation of `x^p` for all real `p > 2` -/

/-- Exact finite-interval integral identity: for every real `p > 2` and `0 ≤ x ≤ a`,
`x ^ p = (p * (p - 1) * (p - 2) / 2) * ∫ t in 0..a, t ^ (p - 3) * (max (x - t) 0) ^ 2`. -/
theorem rpow_eq_integral_excessSq {p x a : ℝ} (hp : 2 < p) (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    x ^ p = (p * (p - 1) * (p - 2) / 2) *
      ∫ t in (0 : ℝ)..a, t ^ (p - 3) * (max (x - t) 0) ^ 2 := by
  have hp1 : (p - 1 : ℝ) ≠ 0 := by linarith
  have hp2 : (p - 2 : ℝ) ≠ 0 := by linarith
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hi3 : (-1 : ℝ) < p - 3 := by linarith
  have hi2 : (-1 : ℝ) < p - 2 := by linarith
  have hi1 : (-1 : ℝ) < p - 1 := by linarith
  have hcont_m : Continuous (fun t : ℝ => (max (x - t) 0) ^ 2) :=
    ((continuous_const.sub continuous_id).max continuous_const).pow 2
  have hint_rpow_0x : IntervalIntegrable (fun t : ℝ => t ^ (p - 3)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' hi3
  have hint_rpow_xa : IntervalIntegrable (fun t : ℝ => t ^ (p - 3)) volume x a :=
    intervalIntegral.intervalIntegrable_rpow' hi3
  have hint_0x : IntervalIntegrable (fun t : ℝ => t ^ (p - 3) * (max (x - t) 0) ^ 2) volume 0 x :=
    hint_rpow_0x.mul_continuousOn hcont_m.continuousOn
  have hint_xa : IntervalIntegrable (fun t : ℝ => t ^ (p - 3) * (max (x - t) 0) ^ 2) volume x a :=
    hint_rpow_xa.mul_continuousOn hcont_m.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_0x hint_xa]
  -- On `[x, a]`, `max (x - t) 0 = 0`.
  have hzero_xa : ∫ t in x..a, t ^ (p - 3) * (max (x - t) 0) ^ 2 = 0 := by
    have hcongr : ∀ t ∈ Set.uIcc x a, t ^ (p - 3) * (max (x - t) 0) ^ 2 = 0 := by
      intro t ht
      rw [Set.uIcc_of_le hxa] at ht
      have hle : x - t ≤ 0 := sub_nonpos.mpr ht.1
      simp [max_eq_right hle]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [hzero_xa, add_zero]
  -- On `[0, x]`, `max (x - t) 0 = x - t`, so expand `t^(p-3) * (x - t)^2`.
  have hcongr_0x : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      t ^ (p - 3) * (max (x - t) 0) ^ 2 =
        x ^ 2 * t ^ (p - 3) - 2 * x * t ^ (p - 2) + t ^ (p - 1) := by
    intro t ht
    rw [Set.uIcc_of_le hx0] at ht
    have hge : 0 ≤ x - t := sub_nonneg.mpr ht.2
    rw [max_eq_left hge]
    have ht0 : 0 ≤ t := ht.1
    have h1 : t ^ (p - 3) * t = t ^ (p - 2) := by
      by_cases htz : t = 0
      · subst htz
        rw [Real.zero_rpow (by linarith : p - 2 ≠ 0), mul_zero]
      · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
        calc
          t ^ (p - 3) * t = t ^ (p - 3) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ (p - 3 + 1) := (Real.rpow_add htp _ _).symm
          _ = t ^ (p - 2) := by congr 1; ring
    have h2 : t ^ (p - 3) * t ^ 2 = t ^ (p - 1) := by
      by_cases htz : t = 0
      · subst htz
        rw [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
        ring
      · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
        calc
          t ^ (p - 3) * t ^ 2 = t ^ (p - 3) * t ^ (2 : ℝ) := by norm_cast
          _ = t ^ (p - 3 + 2) := (Real.rpow_add htp _ _).symm
          _ = t ^ (p - 1) := by congr 1; ring
    calc
      t ^ (p - 3) * (x - t) ^ 2
          = x ^ 2 * t ^ (p - 3) - 2 * x * (t ^ (p - 3) * t) + (t ^ (p - 3) * t ^ 2) := by ring
      _ = x ^ 2 * t ^ (p - 3) - 2 * x * t ^ (p - 2) + t ^ (p - 1) := by rw [h1, h2]
  rw [intervalIntegral.integral_congr hcongr_0x]
  have hI1 : IntervalIntegrable (fun t : ℝ => x ^ 2 * t ^ (p - 3)) volume 0 x :=
    (intervalIntegral.intervalIntegrable_rpow' hi3).const_mul (x ^ 2)
  have hI2 : IntervalIntegrable (fun t : ℝ => 2 * x * t ^ (p - 2)) volume 0 x :=
    (intervalIntegral.intervalIntegrable_rpow' hi2).const_mul (2 * x)
  have hI3 : IntervalIntegrable (fun t : ℝ => t ^ (p - 1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' hi1
  rw [intervalIntegral.integral_add (hI1.sub hI2) hI3,
      intervalIntegral.integral_sub hI1 hI2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl hi3),
      integral_rpow (Or.inl hi2),
      integral_rpow (Or.inl hi1)]
  rw [show p - 3 + 1 = p - 2 by ring,
      show p - 2 + 1 = p - 1 by ring,
      show p - 1 + 1 = p by ring,
      Real.zero_rpow hp2, Real.zero_rpow hp1, Real.zero_rpow hp0]
  simp only [sub_zero]
  by_cases hxz : x = 0
  · subst hxz
    rw [Real.zero_rpow hp0, Real.zero_rpow hp1, Real.zero_rpow hp2]
    ring
  · have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxz)
    have hx2 : x ^ 2 * x ^ (p - 2) = x ^ p := by
      calc
        x ^ 2 * x ^ (p - 2) = x ^ (2 : ℝ) * x ^ (p - 2) := by norm_cast
        _ = x ^ (2 + (p - 2)) := (Real.rpow_add hxp _ _).symm
        _ = x ^ p := by congr 1; ring
    have hx1 : x * x ^ (p - 1) = x ^ p := by
      calc
        x * x ^ (p - 1) = x ^ (1 : ℝ) * x ^ (p - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + (p - 1)) := (Real.rpow_add hxp _ _).symm
        _ = x ^ p := by congr 1; ring
    have hcalc : x ^ 2 * (x ^ (p - 2) / (p - 2)) - 2 * x * (x ^ (p - 1) / (p - 1)) + x ^ p / p =
        (2 / (p * (p - 1) * (p - 2))) * x ^ p := by
      have h1 : x ^ 2 * (x ^ (p - 2) / (p - 2)) = x ^ p / (p - 2) := by
        rw [← mul_div_assoc, hx2]
      have h2 : 2 * x * (x ^ (p - 1) / (p - 1)) = 2 * (x ^ p / (p - 1)) := by
        rw [mul_assoc, ← mul_div_assoc, hx1]
      rw [h1, h2]
      field_simp [hp0, hp1, hp2]
      ring
    rw [hcalc]
    field_simp [hp0, hp1, hp2]

/-- Bernoulli's inequality for all real exponents `p ≥ 1` and `x ≥ -1`:
`1 + p * x ≤ (1 + x) ^ p`. -/
theorem bern_rpow {x p : ℝ} (hx : -1 ≤ x) (hp : 1 ≤ p) : 1 + p * x ≤ (1 + x) ^ p := by
  by_cases hx1 : x = -1
  · subst hx1
    rw [show (1 : ℝ) + -1 = 0 by norm_num, Real.zero_rpow (by linarith : p ≠ 0)]
    linarith
  have h1x : 0 < 1 + x := by
    have : -1 < x := lt_of_le_of_ne hx (Ne.symm hx1)
    linarith
  let g : ℝ → ℝ := fun t => (1 + t) ^ p - (1 + p * t)
  have hg0 : g 0 = 0 := by simp [g]
  have hd : ∀ t : ℝ, -1 < t → HasDerivAt g (p * ((1 + t) ^ (p - 1) - 1)) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => (1 + s) ^ p) (1 * p * (1 + t) ^ (p - 1)) t :=
      h1.rpow_const (Or.inl h1t.ne')
    have h3 : HasDerivAt (fun s : ℝ => 1 + p * s) p t := by
      have := ((hasDerivAt_id t).const_mul p).const_add 1
      simpa using this
    have hsub := h2.sub h3
    rw [show 1 * p * (1 + t) ^ (p - 1) - p = p * ((1 + t) ^ (p - 1) - 1) by ring] at hsub
    exact hsub
  have hcont : ContinuousOn g (Set.Ioi (-1 : ℝ)) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  by_cases hx0 : 0 ≤ x
  · have hmono : MonotoneOn g (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · exact hcont.mono (fun t ht => Set.mem_Ioi.mpr (by linarith [ht.1]))
      · intro t ht
        rw [interior_Icc] at ht
        exact (hd t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hd t (by linarith [ht.1])).deriv]
        have h1 : (1 : ℝ) ≤ (1 + t) ^ (p - 1) :=
          Real.one_le_rpow (by linarith [ht.1]) (by linarith)
        nlinarith
    have hle := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    dsimp only [g] at hle hg0; linarith
  · push Not at hx0
    have hanti : AntitoneOn g (Set.Icc x 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x 0)
      · exact hcont.mono (fun t ht => Set.mem_Ioi.mpr (by linarith [ht.1]))
      · intro t ht
        rw [interior_Icc] at ht
        exact (hd t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hd t (by linarith [ht.1])).deriv]
        have h1 : (1 + t) ^ (p - 1) ≤ (1 : ℝ) :=
          Real.rpow_le_one (by linarith [ht.1]) (by linarith [ht.2]) (by linarith)
        nlinarith
    have hle := hanti ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0.le
    dsimp only [g] at hle hg0; linarith

private theorem continuous_excessSq_sum {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    Continuous (fun t : ℝ => ∑ i, u i * (max (v i - t) 0) ^ 2) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (((continuous_const.sub continuous_id).max continuous_const).pow 2)

private theorem rpow_sum_eq_integral_excessSq {ι : Type*} [Fintype ι] {p a : ℝ}
    (hpgt : 2 < p) (u v : ι → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ a) :
    ∑ i, u i * (v i) ^ p =
      (p * (p - 1) * (p - 2) / 2) *
        ∫ t in (0 : ℝ)..a, t ^ (p - 3) * (∑ i, u i * (max (v i - t) 0) ^ 2) := by
  have hi3 : (-1 : ℝ) < p - 3 := by linarith
  have hterm : ∀ i : ι,
      u i * (v i) ^ p =
        (p * (p - 1) * (p - 2) / 2) *
          ∫ t in (0 : ℝ)..a, u i * (t ^ (p - 3) * (max (v i - t) 0) ^ 2) := by
    intro i
    rw [rpow_eq_integral_excessSq hpgt (hv i).1 (hv i).2,
        intervalIntegral.integral_const_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hint_i : ∀ i ∈ (Finset.univ : Finset ι),
      IntervalIntegrable (fun t : ℝ => u i * (t ^ (p - 3) * (max (v i -
        t) 0) ^ 2)) volume 0 a := by
    intro i _
    have hcont : Continuous (fun t : ℝ => (max (v i - t) 0) ^ 2) :=
      ((continuous_const.sub continuous_id).max continuous_const).pow 2
    exact ((intervalIntegral.intervalIntegrable_rpow' hi3).mul_continuousOn
      hcont.continuousOn).const_mul (u i)
  rw [← intervalIntegral.integral_finsetSum hint_i]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Order-2 Excess-Square Dominance Theorem for ALL real `p ≥ 2`:
if `E_λ(t) ≤ (1 - θ) E_μ₁(t) + θ E_μ₂(t)` for every `t ∈ [0, a]`, with `θ ∈ [0, 1]` and
all entries in `[0, a]`, then `m_p(λ) ≤ (1 - θ) m_p(μ₁) + θ m_p(μ₂) ≤ max (m_p(μ₁)) (m_p(μ₂))`
simultaneously for EVERY real `p ≥ 2`! -/
theorem rpow_sum_le_of_excessSq_le {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (w : ι₁ → ℝ) (x : ι₁ → ℝ) (w1 : ι₂ → ℝ) (x1 : ι₂ → ℝ) (w2 : ι₃ → ℝ) (x2 : ι₃ → ℝ)
    (a θ : ℝ) (ha : 0 ≤ a)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ a)
    (hx1 : ∀ i, 0 ≤ x1 i ∧ x1 i ≤ a)
    (hx2 : ∀ i, 0 ≤ x2 i ∧ x2 i ≤ a)
    (hdom : ∀ t, 0 ≤ t → t ≤ a →
      ∑ i, w i * (max (x i - t) 0) ^ 2 ≤
        (1 - θ) * (∑ i, w1 i * (max (x1 i - t) 0) ^ 2) +
          θ * (∑ i, w2 i * (max (x2 i - t) 0) ^ 2)) :
    ∀ p : ℝ, 2 ≤ p →
      ∑ i, w i * (x i) ^ p ≤
        (1 - θ) * (∑ i, w1 i * (x1 i) ^ p) + θ * (∑ i, w2 i * (x2 i) ^ p) := by
  intro p hp
  rcases eq_or_lt_of_le hp with rfl | hpgt
  · -- Case p = 2: evaluate hdom at t = 0!
    have h0 := hdom 0 le_rfl ha
    have hL : ∑ i, w i * (max (x i - 0) 0) ^ 2 = ∑ i, w i * (x i) ^ (2 : ℝ) := by
      apply Finset.sum_congr rfl; intro i _
      rw [sub_zero, max_eq_left (hx i).1]; norm_cast
    have hR1 : ∑ i, w1 i * (max (x1 i - 0) 0) ^ 2 = ∑ i, w1 i * (x1 i) ^ (2 : ℝ) := by
      apply Finset.sum_congr rfl; intro i _
      rw [sub_zero, max_eq_left (hx1 i).1]; norm_cast
    have hR2 : ∑ i, w2 i * (max (x2 i - 0) 0) ^ 2 = ∑ i, w2 i * (x2 i) ^ (2 : ℝ) := by
      apply Finset.sum_congr rfl; intro i _
      rw [sub_zero, max_eq_left (hx2 i).1]; norm_cast
    rw [hL, hR1, hR2] at h0
    exact h0
  · -- Case p > 2: integrate `t^(p-3) * hdom(t)` over `[0, a]`!
    set C : ℝ := p * (p - 1) * (p - 2) / 2
    have hCpos : 0 < C := by
      dsimp [C]
      have : 0 < p := by linarith
      have : 0 < p - 1 := by linarith
      have : 0 < p - 2 := by linarith
      positivity
    have hi3 : (-1 : ℝ) < p - 3 := by linarith
    rw [rpow_sum_eq_integral_excessSq hpgt w x hx,
        rpow_sum_eq_integral_excessSq hpgt w1 x1 hx1,
        rpow_sum_eq_integral_excessSq hpgt w2 x2 hx2]
    have hint_L : IntervalIntegrable
        (fun t : ℝ => t ^ (p - 3) * ∑ i, w i * (max (x i - t) 0) ^ 2) volume 0 a :=
      (intervalIntegral.intervalIntegrable_rpow' hi3).mul_continuousOn
        (continuous_excessSq_sum w x).continuousOn
    have hint_R1 : IntervalIntegrable
        (fun t : ℝ => t ^ (p - 3) * ∑ i, w1 i * (max (x1 i - t) 0) ^ 2) volume 0 a :=
      (intervalIntegral.intervalIntegrable_rpow' hi3).mul_continuousOn
        (continuous_excessSq_sum w1 x1).continuousOn
    have hint_R2 : IntervalIntegrable
        (fun t : ℝ => t ^ (p - 3) * ∑ i, w2 i * (max (x2 i - t) 0) ^ 2) volume 0 a :=
      (intervalIntegral.intervalIntegrable_rpow' hi3).mul_continuousOn
        (continuous_excessSq_sum w2 x2).continuousOn
    have hrhs :
        (1 - θ) * (C * ∫ t in (0 : ℝ)..a, t ^ (p - 3) * ∑ i, w1 i * (max (x1 i - t) 0) ^ 2) +
        θ * (C * ∫ t in (0 : ℝ)..a, t ^ (p - 3) * ∑ i, w2 i * (max (x2 i - t) 0) ^ 2) =
        C * ∫ t in (0 : ℝ)..a, t ^ (p - 3) *
          ((1 - θ) * (∑ i, w1 i * (max (x1 i - t) 0) ^ 2) +
            θ * (∑ i, w2 i * (max (x2 i - t) 0) ^ 2)) := by
      have h1 : (1 - θ) * (C * ∫ t in (0 : ℝ)..a, t ^ (p - 3) * ∑ i,
        w1 i * (max (x1 i - t) 0) ^ 2) =
          C * ∫ t in (0 : ℝ)..a, (1 - θ) * (t ^ (p - 3) * ∑ i,
            w1 i * (max (x1 i - t) 0) ^ 2) := by
        rw [intervalIntegral.integral_const_mul]; ring
      have h2 : θ * (C * ∫ t in (0 : ℝ)..a, t ^ (p - 3) * ∑ i, w2 i * (max (x2 i - t) 0) ^ 2) =
          C * ∫ t in (0 : ℝ)..a, θ * (t ^ (p - 3) * ∑ i, w2 i * (max (x2 i - t) 0) ^ 2) := by
        rw [intervalIntegral.integral_const_mul]; ring
      rw [h1, h2, ← mul_add,
        ← intervalIntegral.integral_add (hint_R1.const_mul _) (hint_R2.const_mul _)]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _; ring
    rw [hrhs]
    apply mul_le_mul_of_nonneg_left _ hCpos.le
    apply intervalIntegral.integral_mono_on ha hint_L
      ((intervalIntegral.intervalIntegrable_rpow' hi3).mul_continuousOn
        ((continuous_const.mul (continuous_excessSq_sum w1 x1)).add
          (continuous_const.mul (continuous_excessSq_sum w2 x2))).continuousOn)
    intro t ht
    have htr : 0 ≤ t ^ (p - 3) := Real.rpow_nonneg ht.1 _
    exact mul_le_mul_of_nonneg_left (hdom t ht.1 ht.2) htr

/-- Corollary: `m_p(λ) ≤ max (m_p(μ₁)) (m_p(μ₂))` whenever Order-2 excess-square dominance holds. -/
theorem rpow_sum_le_max_of_excessSq_le {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (w : ι₁ → ℝ) (x : ι₁ → ℝ) (w1 : ι₂ → ℝ) (x1 : ι₂ → ℝ) (w2 : ι₃ → ℝ) (x2 : ι₃ → ℝ)
    (a θ : ℝ) (ha : 0 ≤ a) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ a)
    (hx1 : ∀ i, 0 ≤ x1 i ∧ x1 i ≤ a)
    (hx2 : ∀ i, 0 ≤ x2 i ∧ x2 i ≤ a)
    (hdom : ∀ t, 0 ≤ t → t ≤ a →
      ∑ i, w i * (max (x i - t) 0) ^ 2 ≤
        (1 - θ) * (∑ i, w1 i * (max (x1 i - t) 0) ^ 2) +
          θ * (∑ i, w2 i * (max (x2 i - t) 0) ^ 2)) :
    ∀ p : ℝ, 2 ≤ p →
      ∑ i, w i * (x i) ^ p ≤ max (∑ i, w1 i * (x1 i) ^ p) (∑ i, w2 i * (x2 i) ^ p) := by
  intro p hp
  have hmain :=
    rpow_sum_le_of_excessSq_le w x w1 x1 w2 x2 a θ ha hx hx1 hx2 hdom p hp
  have hm1 : ∑ i, w1 i * (x1 i) ^ p ≤ max (∑ i, w1 i * (x1 i) ^ p) (∑ i, w2 i * (x2 i) ^ p) :=
    le_max_left _ _
  have hm2 : ∑ i, w2 i * (x2 i) ^ p ≤ max (∑ i, w1 i * (x1 i) ^ p) (∑ i, w2 i * (x2 i) ^ p) :=
    le_max_right _ _
  nlinarith

/-! ### 2. Pure Two-Level Master Lemma (5-line algebraic proof, zero calculus!) -/

/-- Pointwise quadratic upper bound on `(max (x - t) 0)^2` for `x ∈ [0, a]` and `t ∈ [b, a]`:
`(max (x - t) 0)^2 ≤ ((a - t) / (a - b))^2 * (x - b)^2`. -/
theorem excessSq_le_scaled_sq {a b x t : ℝ} (hba : b < a) (hbt : b ≤ t) (_hta : t ≤ a)
    (hxa : x ≤ a) :
    (max (x - t) 0) ^ 2 ≤ ((a - t) / (a - b)) ^ 2 * (x - b) ^ 2 := by
  have hab_pos : 0 < a - b := sub_pos.mpr hba
  by_cases hxt : x ≤ t
  · rw [max_eq_right (sub_nonpos.mpr hxt)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · push Not at hxt
    rw [max_eq_left (sub_nonneg.mpr hxt.le)]
    have h1 : (x - t) * (a - b) ≤ (a - t) * (x - b) := by nlinarith
    have h2 : 0 ≤ (x - t) * (a - b) := by nlinarith
    have hsq : ((x - t) * (a - b)) ^ 2 ≤ ((a - t) * (x - b)) ^ 2 := by nlinarith
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hab_pos)]
    linarith [hsq]

/-- Pure Two-Level Master Lemma: for ANY two-level distribution `μ` with levels `a > b > 0`,
multiplicities `(m_a, m_b)` summing to `d` and trace `1`, and ANY distribution `λ` with
weights summing to `d`, trace `1`, all entries in `[0, a]`, and `m_2(λ) ≤ m_2(μ)`,
we have `E_λ(t) ≤ E_μ(t)` for EVERY real `t ≥ 0` (and hence `m_p(λ) ≤ m_p(μ)` for ALL real `p ≥
2`)! -/
theorem excessSq_le_two_level {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (ma mb a b d : ℝ)
    (hba : b < a) (hb0 : 0 ≤ b) (hma : 0 ≤ ma) (hmb : 0 ≤ mb)
    (hw : ∀ i, 0 ≤ w i) (hwd : ∑ i, w i = d) (hwx : ∑ i, w i * x i = 1)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ a)
    (hmd : ma + mb = d) (hm1 : ma * a + mb * b = 1)
    (hpur : ∑ i, w i * (x i) ^ 2 ≤ ma * a ^ 2 + mb * b ^ 2) :
    ∀ t : ℝ, 0 ≤ t →
      ∑ i, w i * (max (x i - t) 0) ^ 2 ≤
        ma * (max (a - t) 0) ^ 2 + mb * (max (b - t) 0) ^ 2 := by
  intro t ht
  by_cases htb : t ≤ b
  · -- Region `t ≤ b`: `(max (x - t) 0)^2 ≤ (x - t)^2`, while both levels of `μ` exceed `t`!
    have hta : t ≤ a := htb.trans hba.le
    rw [max_eq_left (sub_nonneg.mpr hta), max_eq_left (sub_nonneg.mpr htb)]
    have hstep1 : ∑ i, w i * (max (x i - t) 0) ^ 2 ≤ ∑ i, w i * (x i - t) ^ 2 := by
      apply Finset.sum_le_sum; intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      by_cases h : x i ≤ t
      · rw [max_eq_right (sub_nonpos.mpr h)]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · push Not at h; rw [max_eq_left (sub_nonneg.mpr h.le)]
    have hexpL : ∑ i, w i * (x i - t) ^ 2 = (∑ i, w i * (x i) ^ 2) - 2 * t + d * t ^ 2 := by
      have : ∀ i, w i * (x i - t) ^ 2 = w i * (x i) ^ 2 - 2 * t * (w i * x i) + t ^ 2 * w i :=
        fun i => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hwx, hwd]
      ring
    have hexpR : ma * (a - t) ^ 2 + mb * (b - t) ^ 2 =
        (ma * a ^ 2 + mb * b ^ 2) - 2 * t + d * t ^ 2 := by
      nlinarith [hmd, hm1]
    linarith [hstep1, hexpL, hexpR, hpur]
  · push Not at htb
    by_cases hta : t ≤ a
    · -- Region `b < t ≤ a`: apply `excessSq_le_scaled_sq`!
      rw [max_eq_left (sub_nonneg.mpr hta), max_eq_right (sub_nonpos.mpr htb.le)]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      have hstep1 : ∑ i, w i * (max (x i - t) 0) ^ 2 ≤
          ((a - t) / (a - b)) ^ 2 * ∑ i, w i * (x i - b) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro i _
        have hpt := excessSq_le_scaled_sq hba htb.le hta (hx i).2
        have := mul_le_mul_of_nonneg_left hpt (hw i)
        linarith
      have hexpL : ∑ i, w i * (x i - b) ^ 2 = (∑ i, w i * (x i) ^ 2) - 2 * b + d * b ^ 2 := by
        have : ∀ i, w i * (x i - b) ^ 2 = w i * (x i) ^ 2 - 2 * b * (w i * x i) + b ^ 2 * w i :=
          fun i => by ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hwx, hwd]
        ring
      have hexpR : ma * (a - b) ^ 2 = (ma * a ^ 2 + mb * b ^ 2) - 2 * b + d * b ^ 2 := by
        nlinarith [hmd, hm1]
      have hratio_nonneg : 0 ≤ ((a - t) / (a - b)) ^ 2 := sq_nonneg _
      have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
      calc
        ∑ i, w i * (max (x i - t) 0) ^ 2
            ≤ ((a - t) / (a - b)) ^ 2 * ((∑ i, w i * (x i) ^ 2) - 2 * b + d * b ^ 2) := by
              rwa [← hexpL]
        _ ≤ ((a - t) / (a - b)) ^ 2 * ((ma * a ^ 2 + mb * b ^ 2) - 2 * b + d * b ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith) hratio_nonneg
        _ = ((a - t) / (a - b)) ^ 2 * (ma * (a - b) ^ 2) := by rw [← hexpR]
        _ = ma * (a - t) ^ 2 := by field_simp [hab_ne]
    · -- Region `t > a`: every term on the LHS is 0!
      push Not at hta
      have hzero : ∑ i, w i * (max (x i - t) 0) ^ 2 = 0 := by
        apply Finset.sum_eq_zero; intro i _
        rw [max_eq_right (sub_nonpos.mpr ((hx i).2.trans hta.le))]
        ring
      rw [hzero]
      positivity

/-! ### 3. Generic Boundary Reductions & 3-Way Quadratic Positivity Lemmas -/

/-- Generic left-interval reduction (`t ∈ [0, b2]`): if `D(0) ≥ 0` and all levels of both
reference distributions are `≥ b2`, then `D(t) ≥ 0` on ALL of `[0, b2]`. -/
theorem excessSq_le_on_left {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (d m1a m1b a1 b1 m2a m2b a2 b2 θ : ℝ)
    (_hθ0 : 0 ≤ θ) (_hθ1 : θ ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hwd : ∑ i, w i = d) (hwx : ∑ i, w i * x i = 1)
    (h1d : m1a + m1b = d) (h11 : m1a * a1 + m1b * b1 = 1)
    (h2d : m2a + m2b = d) (h21 : m2a * a2 + m2b * b2 = 1)
    (hb2_b1 : b2 ≤ b1) (hb1_a1 : b1 ≤ a1) (hb2_a2 : b2 ≤ a2)
    (hD0 : ∑ i, w i * (x i) ^ 2 ≤
      (1 - θ) * (m1a * a1 ^ 2 + m1b * b1 ^ 2) + θ * (m2a * a2 ^ 2 + m2b * b2 ^ 2)) :
    ∀ t : ℝ, 0 ≤ t → t ≤ b2 →
      ∑ i, w i * (max (x i - t) 0) ^ 2 ≤
        (1 - θ) * (m1a * (max (a1 - t) 0) ^ 2 + m1b * (max (b1 - t) 0) ^ 2) +
          θ * (m2a * (max (a2 - t) 0) ^ 2 + m2b * (max (b2 - t) 0) ^ 2) := by
  intro t _ htb2
  rw [max_eq_left (sub_nonneg.mpr (htb2.trans (hb2_b1.trans hb1_a1))),
      max_eq_left (sub_nonneg.mpr (htb2.trans hb2_b1)),
      max_eq_left (sub_nonneg.mpr (htb2.trans hb2_a2)),
      max_eq_left (sub_nonneg.mpr htb2)]
  have hstep1 : ∑ i, w i * (max (x i - t) 0) ^ 2 ≤ ∑ i, w i * (x i - t) ^ 2 := by
    apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    by_cases h : x i ≤ t
    · rw [max_eq_right (sub_nonpos.mpr h)]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · push Not at h; rw [max_eq_left (sub_nonneg.mpr h.le)]
  have hexpL : ∑ i, w i * (x i - t) ^ 2 = (∑ i, w i * (x i) ^ 2) - 2 * t + d * t ^ 2 := by
    have : ∀ i, w i * (x i - t) ^ 2 = w i * (x i) ^ 2 - 2 * t * (w i * x i) + t ^ 2 * w i :=
      fun i => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hwx, hwd]
    ring
  have hexp1 : m1a * (a1 - t) ^ 2 + m1b * (b1 - t) ^ 2 =
      (m1a * a1 ^ 2 + m1b * b1 ^ 2) - 2 * t + d * t ^ 2 := by nlinarith [h1d, h11]
  have hexp2 : m2a * (a2 - t) ^ 2 + m2b * (b2 - t) ^ 2 =
      (m2a * a2 ^ 2 + m2b * b2 ^ 2) - 2 * t + d * t ^ 2 := by nlinarith [h2d, h21]
  rw [hexp1, hexp2]
  linarith [hstep1, hexpL, hD0]

/-- Generic right-interval reduction (`t ≥ a2`): if every `x_i ≤ a1` and `E_λ(a2) ≤
  (1 - θ) (a1 - a2)^2`,
then `E_λ(t) ≤ (1 - θ) (a1 - t)_+^2` for ALL `t ≥ a2`! -/
theorem excessSq_le_on_right {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (a1 a2 θ : ℝ)
    (ha2_lt : a2 < a1) (hθ1 : θ ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, x i ≤ a1)
    (hDa2 : ∑ i, w i * (max (x i - a2) 0) ^ 2 ≤ (1 - θ) * (a1 - a2) ^ 2) :
    ∀ t : ℝ, a2 ≤ t →
      ∑ i, w i * (max (x i - t) 0) ^ 2 ≤ (1 - θ) * (max (a1 - t) 0) ^ 2 := by
  intro t ht
  by_cases hta1 : t ≤ a1
  · rw [max_eq_left (sub_nonneg.mpr hta1)]
    have hstep : ∑ i, w i * (max (x i - t) 0) ^ 2 ≤
        ((a1 - t) / (a1 - a2)) ^ 2 * ∑ i, w i * (max (x i - a2) 0) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      have hpt : (max (x i - t) 0) ^ 2 ≤ ((a1 - t) / (a1 - a2)) ^ 2 * (max (x i - a2) 0) ^ 2 := by
        have hab_pos : 0 < a1 - a2 := sub_pos.mpr ha2_lt
        by_cases hxt : x i ≤ t
        · rw [max_eq_right (sub_nonpos.mpr hxt)]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          positivity
        · push Not at hxt
          have hxa2 : a2 ≤ x i := ht.trans hxt.le
          rw [max_eq_left (sub_nonneg.mpr hxt.le), max_eq_left (sub_nonneg.mpr hxa2)]
          have h1 : (x i - t) * (a1 - a2) ≤ (a1 - t) * (x i - a2) := by nlinarith [hx i]
          have h2 : 0 ≤ (x i - t) * (a1 - a2) := by nlinarith
          have hsq : ((x i - t) * (a1 - a2)) ^ 2 ≤ ((a1 - t) * (x i - a2)) ^ 2 := by nlinarith
          rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hab_pos)]
          linarith [hsq]
      have := mul_le_mul_of_nonneg_left hpt (hw i)
      linarith
    have hne : a1 - a2 ≠ 0 := sub_ne_zero.mpr ha2_lt.ne'
    calc
      ∑ i, w i * (max (x i - t) 0) ^ 2
          ≤ ((a1 - t) / (a1 - a2)) ^ 2 * ∑ i, w i * (max (x i - a2) 0) ^ 2 := hstep
      _ ≤ ((a1 - t) / (a1 - a2)) ^ 2 * ((1 - θ) * (a1 - a2) ^ 2) :=
            mul_le_mul_of_nonneg_left hDa2 (sq_nonneg _)
      _ = (1 - θ) * (a1 - t) ^ 2 := by field_simp [hne]
  · push Not at hta1
    have hzero : ∑ i, w i * (max (x i - t) 0) ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro i _
      rw [max_eq_right (sub_nonpos.mpr ((hx i).trans hta1.le))]
      ring
    rw [hzero]
    have : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    positivity

/-- Quadratic positivity on `[u, v]` via concavity (`P2 ≤ 0` and endpoint nonnegativity). -/
theorem quad_nonneg_of_concave {P2 P1 P0 u v t : ℝ} (huv : u ≤ v) (hut : u ≤ t) (htv : t ≤ v)
    (hP2 : P2 ≤ 0) (hQu : 0 ≤ P2 * u ^ 2 + P1 * u + P0)
    (hQv : 0 ≤ P2 * v ^ 2 + P1 * v + P0) :
    0 ≤ P2 * t ^ 2 + P1 * t + P0 := by
  by_cases heq : u = v
  · have : t = u := le_antisymm (htv.trans heq.symm.le) hut
    subst this; exact hQu
  · have hpos : 0 < v - u := sub_pos.mpr (lt_of_le_of_ne huv heq)
    have hid : (v - u) * (P2 * t ^ 2 + P1 * t + P0) =
        (v - t) * (P2 * u ^ 2 + P1 * u + P0) + (t - u) * (P2 * v ^ 2 + P1 * v + P0) +
          (-P2) * (v - u) * (t - u) * (v - t) := by ring
    have h1 : 0 ≤ (v - t) * (P2 * u ^ 2 + P1 * u + P0) := mul_nonneg (sub_nonneg.mpr htv) hQu
    have h2 : 0 ≤ (t - u) * (P2 * v ^ 2 + P1 * v + P0) := mul_nonneg (sub_nonneg.mpr hut) hQv
    have h3 : 0 ≤ (-P2) * (v - u) * (t - u) * (v - t) := by
      have hnp : 0 ≤ -P2 := neg_nonneg.mpr hP2
      have htu : 0 ≤ t - u := sub_nonneg.mpr hut
      have hvt : 0 ≤ v - t := sub_nonneg.mpr htv
      positivity
    nlinarith

/-- Quadratic positivity on `[u, v]` via degree-2 Bernstein coefficients
`c0 = Q(u) ≥ 0`, `c1 = Q(u) + (v-u)/2 * Q'(u) ≥ 0`, `c2 = Q(v) ≥ 0`. -/
theorem quad_nonneg_of_bernstein {P2 P1 P0 u v t : ℝ} (huv : u ≤ v) (hut : u ≤ t) (htv : t ≤ v)
    (hQu : 0 ≤ P2 * u ^ 2 + P1 * u + P0)
    (hQv : 0 ≤ P2 * v ^ 2 + P1 * v + P0)
    (hBmid : 0 ≤ 2 * (P2 * u ^ 2 + P1 * u + P0) + (v - u) * (2 * P2 * u + P1)) :
    0 ≤ P2 * t ^ 2 + P1 * t + P0 := by
  by_cases heq : u = v
  · have : t = u := le_antisymm (htv.trans heq.symm.le) hut
    subst this; exact hQu
  · have hpos : 0 < v - u := sub_pos.mpr (lt_of_le_of_ne huv heq)
    have hid : (v - u) ^ 2 * (P2 * t ^ 2 + P1 * t + P0) =
        (v - t) ^ 2 * (P2 * u ^ 2 + P1 * u + P0) +
        (t - u) * (v - t) * (2 * (P2 * u ^ 2 + P1 * u + P0) + (v - u) * (2 * P2 * u + P1)) +
        (t - u) ^ 2 * (P2 * v ^ 2 + P1 * v + P0) := by ring
    have htu : 0 ≤ t - u := sub_nonneg.mpr hut
    have hvt : 0 ≤ v - t := sub_nonneg.mpr htv
    have hrhs : 0 ≤ (v - t) ^ 2 * (P2 * u ^ 2 + P1 * u + P0) +
        (t - u) * (v - t) * (2 * (P2 * u ^ 2 + P1 * u + P0) + (v - u) * (2 * P2 * u + P1)) +
        (t - u) ^ 2 * (P2 * v ^ 2 + P1 * v + P0) := by positivity
    nlinarith [sq_pos_of_pos hpos]

/-- Quadratic positivity on ALL of `ℝ` via discriminant `P2 ≥ 0` and `4 P2 P0 - P1^2 ≥ 0`. -/
theorem quad_nonneg_of_disc {P2 P1 P0 t : ℝ} (hP2 : 0 ≤ P2)
    (hP0 : 0 ≤ P0) (hdisc : 0 ≤ 4 * P2 * P0 - P1 ^ 2) :
    0 ≤ P2 * t ^ 2 + P1 * t + P0 := by
  by_cases h0 : P2 = 0
  · subst h0
    have hP1 : P1 = 0 := by nlinarith
    subst hP1; linarith
  · have hP2pos : 0 < P2 := lt_of_le_of_ne hP2 (Ne.symm h0)
    have hid : 4 * P2 * (P2 * t ^ 2 + P1 * t + P0) =
        (2 * P2 * t + P1) ^ 2 + (4 * P2 * P0 - P1 ^ 2) := by ring
    nlinarith [sq_nonneg (2 * P2 * t + P1)]

/-! ### 4. All-Real `p ≥ 1` Convex & Conic Transfer of Spectral-Moment Bounds -/

/-- Convex transfer of real-`p` (`p ≥ 1`) spectral moment bounds from vertices to convex
    combinations. -/
theorem moment_bound_of_convex_rpow {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : ℝ} (hp : 1 ≤ p) (w : ι → ℝ) (x : ι → κ → ℝ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hx : ∀ i j, 0 ≤ x i j) (hbound : ∀ i, ∑ j, (x i j) ^ p ≤ M) :
    ∑ j, (∑ i, w i * x i j) ^ p ≤ M := by
  have hj : ∀ j : κ, (∑ i, w i * x i j) ^ p ≤ ∑ i, w i * (x i j) ^ p := fun j => by
    have h := (convexOn_rpow hp).map_sum_le
      (t := Finset.univ) (w := w) (p := fun i => x i j)
      (fun i _ => hw i) hsum (fun i _ => hx i j)
    simpa only [smul_eq_mul] using h
  calc
    ∑ j, (∑ i, w i * x i j) ^ p
        ≤ ∑ j, ∑ i, w i * (x i j) ^ p := Finset.sum_le_sum fun j _ => hj j
    _ = ∑ i, ∑ j, w i * (x i j) ^ p := Finset.sum_comm
    _ = ∑ i, w i * (∑ j, (x i j) ^ p) := by simp only [Finset.mul_sum]
    _ ≤ ∑ i, w i * M := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbound i) (hw i)
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Conic transfer of real-`p` (`p ≥ 1`) spectral moment bounds from unnormalized rays to any
trace-one conic combination. -/
theorem moment_bound_of_conic_rpow {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : ℝ} (hp : 1 ≤ p) (a : ι → ℝ) (x : ι → κ → ℝ) (l : κ → ℝ) (M : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hx : ∀ i j, 0 ≤ x i j) (hm : ∀ i, 0 < ∑ j, x i j)
    (he : ∀ j, l j = ∑ i, a i * x i j) (hl : ∑ j, l j = 1)
    (hb : ∀ i, ∑ j, (x i j / ∑ k, x i k) ^ p ≤ M) :
    ∑ j, (l j) ^ p ≤ M := by
  let t : ι → ℝ := fun i => ∑ j, x i j
  let w : ι → ℝ := fun i => a i * t i
  let y : ι → κ → ℝ := fun i j => x i j / t i
  have hw : ∀ i, 0 ≤ w i := fun i => mul_nonneg (ha i) (hm i).le
  have hs : ∑ i, w i = 1 := by
    simpa only [w, t, Finset.mul_sum, Finset.sum_comm, ← he] using hl
  have hy : ∀ i j, 0 ≤ y i j := fun i j => div_nonneg (hx i j) (hm i).le
  have hy' : ∀ j, ∑ i, w i * y i j = l j := fun j => by
    rw [he j]
    apply Finset.sum_congr rfl; intro i _
    dsimp [w, y]
    have ht : t i ≠ 0 := (hm i).ne'
    field_simp [ht]
  have h := moment_bound_of_convex_rpow hp w y M hw hs hy hb
  simpa only [hy'] using h

end APPTAllP

end

end Papers.appt_spectral_moments
