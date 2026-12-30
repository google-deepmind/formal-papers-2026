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

public import Papers.arxiv_2612_42617.CrossoverMeasurementBounds

/-! # The location of an eigenvalue that contributes on the measurement scale -/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2612_42617

/-- At positive variance the normalized coordinate contribution depends only
on the ratio between its eigenvalue and the measurement variance. -/
theorem measurement_coordinate_ratio {v x ν : ℝ} (hv : 0 < v) (hx : 0 ≤ x) :
    v^2*x^(ν+1)/(v+x)^3 = v^ν*((x/v)^(ν+1)/(1+x/v)^3) := by
  let r := x/v
  have hr : 0 ≤ r := div_nonneg hx hv.le
  have hx' : x = v*r := by dsimp [r]; field_simp
  change v^2*x^(ν+1)/(v+x)^3 = v^ν*(r^(ν+1)/(1+r)^3)
  conv_lhs => rw [hx',Real.mul_rpow hv.le hr,← mul_one_add, mul_pow,Real.rpow_add_one hv.ne']
  field_simp

/-- A pivot in any fixed positive interval about the variance gives a
uniform lower bound. The eigenvalue may lie on either side of the variance. -/
theorem comparable_pivot_perturbation_lower {p : ℕ} (d : Fin p → ℝ) (i : Fin p)
    (c : ℝ≥0) {a b R ν : ℝ} (ha : 0 < a) (hc : 0 < c) (hν : 1 ≤ ν)
    (hlo : a * (c : ℝ) ≤ d i) (hhi : d i ≤ b * (c : ℝ)) :
    (R^2*a^(ν+1)/(1+b)^3)*(c:ℝ)^ν ≤ sourcePerturbationRate d c ν R := by
  have hv : 0 < (c:ℝ) := hc
  have hx := (mul_pos ha hv).trans_le hlo
  have hl := (le_div_iff₀ hv).mpr hlo
  have hh := (div_le_iff₀ hv).mpr hhi
  have hb := ha.trans_le (hl.trans hh)
  apply le_trans _ (coordinate_le_sourcePerturbation d i c ν R)
  rw [add_comm (d i),measurement_coordinate_ratio hv hx.le]
  calc _ = R^2*((c:ℝ)^ν*(a^(ν+1)/(1+b)^3)) := by ring
       _ ≤ _ := by
         gcongr

/-- Conversely, for subcritical smoothness a measurement contribution of
order c^ν forces a positive eigenvalue in a fixed multiplicative band about c.
Both factors are independent of the dimension, spectrum and variance. -/
theorem comparable_pivot_of_perturbation_lower {p : ℕ} (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (c : ℝ≥0) {ν R k : ℝ} (hν : 1 ≤ ν) (h₂ : ν < 2) (hR : 0 < R) (hk : 0 < k)
    (hc : 0 < c) (hlower : k * (c : ℝ) ^ ν ≤ sourcePerturbationRate d c ν R) :
    ∃ i : Fin p, (k/R^2)^((ν+1)⁻¹)*(c:ℝ) ≤ d i ∧
      d i ≤ (R^2/k)^((2-ν)⁻¹)*(c:ℝ) := by
  have hv : 0 < (c:ℝ) := hc
  have hvν := Real.rpow_pos_of_pos hv ν
  obtain ⟨i,hi,hval⟩ := exists_positive_perturbation_pivot d hd c hν
    ((mul_pos hk hvν).trans_le hlower)
  let r := d i/(c:ℝ)
  have hr : 0 < r := div_pos hi hv
  have he := measurement_coordinate_ratio (ν:=ν) hv hi.le
  change _ = (c:ℝ)^ν*(r^(ν+1)/(1+r)^3) at he
  have hkernel : k ≤ R^2*(r^(ν+1)/(1+r)^3) := by
    apply le_of_mul_le_mul_right (a:= (c:ℝ)^ν) _ hvν
    calc k*(c:ℝ)^ν ≤ _ := hlower.trans_eq hval
         _ = R^2*((c:ℝ)^2*d i^(ν+1)/((c:ℝ)+d i)^3) := by ring
         _ = _ := by rw [he]; ring
  have hden : 0 < (1+r)^3 := by positivity
  have hpow := (le_div_iff₀ hden).mp (show k ≤ R^2*r^(ν+1)/(1+r)^3 by
    simpa only [mul_div_assoc] using hkernel)
  have hR₂ : 0 < R^2 := by positivity
  have hlow : k/R^2 ≤ r^(ν+1) := (div_le_iff₀ hR₂).mpr (by
    rw [mul_comm]; exact (le_mul_of_one_le_right hk.le (one_le_pow₀ (by linarith :
      1 ≤ 1+r))).trans hpow)
  have hupp : r^(2-ν) ≤ R^2/k := by
    apply (le_div_iff₀ hk).mpr
    apply le_of_mul_le_mul_right (a:=r^(ν+1)) _ (Real.rpow_pos_of_pos hr _)
    calc (r^(2-ν)*k)*r^(ν+1) = k*r^((2-ν)+(ν+1)) := by rw [Real.rpow_add hr (2-ν) (ν+1)]; ring
         _ = k*r^3 := by norm_num [show (2-ν)+(ν+1) = (3:ℝ) by ring]
         _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le
           (by linarith : r ≤ 1+r) 3) hk.le).trans hpow
  have h₁ : 0 < ν+1 := by linarith
  have h₂' := sub_pos.mpr h₂
  refine ⟨i,(le_div_iff₀ hv).mp ?_,(div_le_iff₀ hv).mp ?_⟩
  · simpa only [Real.rpow_rpow_inv hr.le h₁.ne'] using
      Real.rpow_le_rpow (div_nonneg hk.le hR₂.le) hlow (inv_pos.mpr h₁).le
  · simpa only [Real.rpow_rpow_inv hr.le h₂'.ne'] using
      Real.rpow_le_rpow (Real.rpow_nonneg hr.le _) hupp (inv_pos.mpr h₂').le

end Papers.arxiv_2612_42617
