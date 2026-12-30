/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.PolynomialCrossoverLimits
public import Papers.arxiv_2612_42617.PolynomialInstanceHead
import Mathlib.Algebra.Order.Floor.Semifield

/-! # The three noise profiles for a fixed polynomial instance -/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace Papers.arxiv_2612_42617

/-- The critical expression equals c² log(e/c) at positive variance. All
three branches extend to zero with value zero. -/
noncomputable def polynomialInstanceNoiseProfile (ν c : ℝ) : ℝ :=
  if ν < 2 then c^ν else if ν = 2 then c^2 * (1+Real.log (1/c)) else c^2

/-- On the unit interval the noise profile lies between c^ν and c. The
upper estimate also covers the critical logarithm. -/
theorem polynomialInstanceNoiseProfile_bounds {ν c : ℝ} (hν : 1 < ν) (hc : 0 ≤ c)
    (h₁ : c ≤ 1) : c^ν ≤ polynomialInstanceNoiseProfile ν c ∧
      polynomialInstanceNoiseProfile ν c ≤ c := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [polynomialInstanceNoiseProfile, Real.zero_rpow (by linarith : ν ≠ 0)]
  have hpow : c^ν ≤ c := Real.rpow_le_self_of_le_one hc.le h₁ hν.le
  unfold polynomialInstanceNoiseProfile
  split_ifs with hl he
  · exact ⟨le_rfl, hpow⟩
  · subst ν
    rw [Real.rpow_two]
    have hlog := Real.log_nonneg ((one_le_div hc).mpr h₁)
    have hup := Real.log_le_sub_one_of_pos (div_pos one_pos hc)
    refine ⟨by nlinarith [mul_nonneg (sq_nonneg c) hlog], ?_⟩
    calc c^2*(1+Real.log (1/c)) ≤ c^2*(1/c) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
         _ = c := by field_simp
  · exact ⟨by simpa only [Real.rpow_two] using
                (Real.rpow_le_rpow_of_exponent_ge hc h₁ (le_of_not_gt hl) : c^ν ≤ c^(2:ℝ)),
           by
             nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h₁)]⟩
/-- Passing from the finite head to the displayed noise profile loses a
constant at the floor. The reverse comparison needs the counting scale to fit
in the ambient dimension. -/
theorem polynomialInstance_head_profile {a ν : ℝ} (ha : 1 < a) :
    ∃ l : ℝ, 0 < l ∧ ∀ {p : ℕ} {c : ℝ}, 0 < p → 0 < c → c ≤ 1 →
      let y := (1/c)^a⁻¹
      let m := min p ⌊y⌋₊
      let s := a*(2-ν)
      let h := polynomialHeadRate s m
      c^2*h ≤ polynomialInstanceNoiseProfile ν c ∧
        (y ≤ (p:ℝ) → l * polynomialInstanceNoiseProfile ν c ≤ c^2*h) := by
  have ha₀ := zero_lt_one.trans ha
  by_cases hν : ν < 2
  · let s := a*(2-ν)
    have hs : 0 < s := mul_pos ha₀ (sub_pos.mpr hν)
    refine ⟨(2:ℝ)^(-s), by positivity, ?_⟩
    intro p c hp hc hc₁ y m s' h
    have hy : 1 ≤ y := Real.one_le_rpow ((one_le_div hc).mpr hc₁) (inv_nonneg.mpr ha₀.le)
    have hmy : (m:ℝ) ≤ y :=
      (Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le (zero_le_one.trans hy))
    have hid : c^2*y^s = c^ν := by
      dsimp only [y]
      rw [← Real.rpow_mul (by positivity : 0 ≤ 1/c), one_div, Real.inv_rpow hc.le,
        ← Real.rpow_neg hc.le, ← Real.rpow_two c, ← Real.rpow_add hc]
      congr 1
      dsimp [s]
      field_simp
      ring
    change c^2*(if 0 < s then (m:ℝ)^s else _) ≤ _ ∧ (_ → _ ≤ c^2*(if 0 < s then (m:ℝ)^s else _))
    simp only [ite_eq_left hs, polynomialInstanceNoiseProfile, ite_eq_left hν]
    constructor
    · rw [← hid]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (Nat.cast_nonneg _) hmy hs.le) (sq_nonneg _)
    · intro hfit
      have hmp : m = ⌊y⌋₊ := min_eq_right (Nat.floor_le_of_le hfit)
      have hh : y/2 ≤ (m:ℝ) := hmp ▸ (Nat.div_two_lt_floor hy).le
      have he : (2:ℝ)^(-s)*y^s = (y/2)^s := by
        rw [Real.div_rpow (zero_le_one.trans hy) (by norm_num), Real.rpow_neg
          (by norm_num : (0:ℝ) ≤ 2)]
        ring
      calc _ = c^2*((2:ℝ)^(-s)*y^s) := by rw [← hid]; ring
           _ ≤ _ := by rw [he]; exact mul_le_mul_of_nonneg_left
                         (Real.rpow_le_rpow
                           (by positivity [zero_le_one.trans hy]) hh hs.le) (sq_nonneg _)
  · by_cases he : ν = 2
    · subst ν
      refine ⟨(2*a)⁻¹, by positivity, ?_⟩
      intro p c hp hc hc₁ y m s h
      have hv := (one_le_div hc).mpr hc₁
      have hy : 1 ≤ y := Real.one_le_rpow hv (inv_nonneg.mpr ha₀.le)
      have hm : 1 ≤ m := le_min hp (Nat.le_floor (by simpa only [Nat.cast_one] using hy))
      have hmy : (m:ℝ) ≤ y :=
        (Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le (zero_le_one.trans hy))
      have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
      have hl := Real.log_nonneg hv
      have hly : Real.log y = a⁻¹ * Real.log (1/c) := Real.log_rpow (by positivity) _
      have hlog := (Real.log_le_log (zero_lt_one.trans_le hm') hmy).trans_eq hly
      have hu : a⁻¹ ≤ 1 := (inv_le_one₀ ha₀).mpr ha.le
      dsimp only [h,s,polynomialHeadRate]
      simp only [sub_self, mul_zero, lt_self_iff_false, ite_false,
        ite_true, polynomialInstanceNoiseProfile]
      constructor
      · exact mul_le_mul_of_nonneg_left
          (by nlinarith [mul_le_mul_of_nonneg_right hu hl]) (sq_nonneg _)
      · intro hfit
        have heq : m = ⌊y⌋₊ := min_eq_right (Nat.floor_le_of_le hfit)
        have h2 : y ≤ 2*(m:ℝ) := by have h := Nat.div_two_lt_floor hy; rw [heq]; linarith
        have hlog₂ := Real.log_le_log (zero_lt_one.trans_le hy) h2
        rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hm').ne', hly] at hlog₂
        have hl₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
        have hma := Real.log_nonneg hm'
        have hstep : (2*a)⁻¹*(1+Real.log (1/c)) ≤ 1+Real.log (m:ℝ) := by
          rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
          have hh := mul_le_mul_of_nonneg_left hlog₂ ha₀.le
          rw [← mul_assoc, mul_inv_cancel₀ ha₀.ne', one_mul] at hh
          nlinarith [mul_le_mul_of_nonneg_left hl₂ ha₀.le, mul_nonneg ha₀.le hma]
        calc _ = c^2*((2*a)⁻¹*(1+Real.log (1/c))) := by ring
             _ ≤ _ := mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
    · refine ⟨1,one_pos,?_⟩
      intro p c hp hc hc₁ y m s h
      have hs : s < 0 := mul_neg_of_pos_of_neg ha₀ (sub_neg.mpr (lt_of_le_of_ne
        (le_of_not_gt hν) (Ne.symm he)))
      simp [h, polynomialHeadRate, hs.not_gt, hs.ne, polynomialInstanceNoiseProfile, hν, he]


/-- If the measurement counting scale exceeds the ambient dimension, then
the variance is at most the last-index power. -/
theorem polynomialInstance_noise_below_cap {c a p : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hp : 0 < p) (h : p ≤ (1 / c) ^ a⁻¹) : c ≤ p^(-a) := by
  have h' := (Real.le_rpow_inv_iff_of_pos hp.le (div_nonneg zero_le_one hc.le) ha).mp h
  rw [Real.rpow_neg hp.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
  simpa only [mul_comm] using (le_div_iff₀ hc).mp h'

/-- At proportional dimension the last-index power is eventually below
even the clean risk scale at the lower crossover candidate. -/
theorem polynomialInstance_cap_below_clean {p : ℕ → ℕ} {a ν l φ : ℝ}
    (ha : 1 < a) (hν : 1 < ν) (hl : 0 < l) (hφ : 0 < φ)
    (haspect : ∀ᶠ n : ℕ in atTop, φ ≤ (p n : ℝ) / n) :
    ∀ᶠ n : ℕ in atTop, (p n:ℝ)^(-a) ≤ (l*(n:ℝ)^(-(a/(a*ν+1)) ))^ν := by
  let e := a/(a*ν+1)
  have ha₀ := zero_lt_one.trans ha
  have hν₀ := zero_lt_one.trans hν
  have hden : 0 < a*ν+1 := by positivity
  have hd : 0 < a-e*ν := by
    dsimp [e]
    rw [div_mul_eq_mul_div, sub_pos, div_lt_iff₀ hden]
    nlinarith [mul_pos (sub_pos.mpr ha) (mul_pos ha₀ hν₀)]
  have ht := (tendsto_rpow_neg_atTop hd).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hK : 0 < l^ν / φ^(-a) := by positivity
  filter_upwards [haspect, eventually_gt_atTop (0:ℕ), ht.eventually_le_const hK] with n hr hn hsmall
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hpn := (le_div_iff₀ hn').mp hr
  have hupper := Real.rpow_le_rpow_of_nonpos (mul_pos hφ hn') hpn (neg_nonpos.mpr ha₀.le)
  rw [Real.mul_rpow hφ.le hn'.le] at hupper
  refine hupper.trans ?_
  rw [Real.mul_rpow hl.le (Real.rpow_nonneg hn'.le _), ← Real.rpow_mul hn'.le]
  change (n:ℝ)^(-(a-e*ν)) ≤ l^ν / φ^(-a) at hsmall
  have hs := (le_div_iff₀ (Real.rpow_pos_of_pos hφ _)).mp hsmall
  have ht' := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hn'.le (-e*ν))
  calc _ = ((n:ℝ)^(-(a-e*ν)) * φ^(-a)) * (n:ℝ)^(-e*ν) := by
              rw [mul_right_comm, ← Real.rpow_add hn']; ring_nf
       _ ≤ _ := ht'

end Papers.arxiv_2612_42617
