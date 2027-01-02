/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Mesh size and Gaussian tails for a two-dimensional penalty net -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter
open scoped Topology

/-- Penalty mesh small compared with the squared smoothing bandwidth. -/
noncomputable def traceNetMesh (η : ℕ → ℝ) (n : ℕ) : ℝ :=
  (η n)^2 / Real.log n

private theorem log_nat_tendsTo_infinity :
    Tendsto (fun n : ℕ ↦ Real.log (n:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem traceNetMesh_eventually_pos_le_one {η : ℕ → ℝ} (hpos : ∀ᶠ n in atTop, 0 < η n)
    (hzero : Tendsto η atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < traceNetMesh η n ∧ traceNetMesh η n ≤ 1 := by
  filter_upwards [hpos, hzero.eventually_lt_const zero_lt_one,
    log_nat_tendsTo_infinity.eventually_ge_atTop 1] with n hn ht hlog
  have hl := zero_lt_one.trans_le hlog
  refine ⟨div_pos (sq_pos_of_pos hn) hl, (div_le_iff₀ hl).mpr ?_⟩
  rw [one_mul]
  exact (pow_le_one₀ hn.le ht.le).trans hlog

/-- The mesh interpolation error with an inverse-square bandwidth factor vanishes
at the explicit rate `1 / log n`. -/
theorem traceNetMesh_div_sq_tendsto_zero {η : ℕ → ℝ} (hpos : ∀ᶠ n in atTop, 0 < η n) :
    Tendsto (fun n ↦ traceNetMesh η n / (η n)^2) atTop (𝓝 0) := by
  apply (tendsto_inv_atTop_zero.comp log_nat_tendsTo_infinity).congr'
  filter_upwards [hpos] with n hn
  change (Real.log n)⁻¹ = (η n)^2 / Real.log n / (η n)^2
  rw [div_right_comm, div_self (pow_ne_zero _ hn.ne'), one_div]

/-- The two-dimensional covering factor is eventually bounded by n squared. -/
theorem traceNetMesh_inv_sq_le {η : ℕ → ℝ} (hpos : ∀ᶠ n in atTop, 0 < η n)
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / Real.log n) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, 1 / (traceNetMesh η n)^2 ≤ (n:ℝ)^2 := by
  filter_upwards [hpos, log_nat_tendsTo_infinity.eventually_gt_atTop 0,
    hquartic.eventually_ge_atTop 1] with n hη hl hq
  have hnl : Real.log (n:ℝ) ≤ (n:ℝ)*(η n)^4 := by
    simpa only [one_mul] using (le_div_iff₀ hl).mp hq
  calc
    1 / (traceNetMesh η n)^2 = (Real.log n)^2/(η n)^4 := by
      rw [traceNetMesh, div_pow, one_div, inv_div]
      ring
    _ ≤ (n:ℝ) * Real.log n := (div_le_iff₀ (pow_pos hη 4)).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hnl hl.le])
    _ ≤ (n:ℝ)^2 := by
      simpa only [sq] using mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg n))
        (Nat.cast_nonneg n : (0:ℝ) ≤ n)

/-- For any fixed positive Gaussian exponent, the union bound over the
two-dimensional penalty net tends to zero under the quartic bandwidth condition. -/
theorem traceNetMesh_exp_tendsto_zero {η : ℕ → ℝ} (hpos : ∀ᶠ n in atTop, 0 < η n)
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / Real.log n) atTop atTop)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (1 / (traceNetMesh η n)^2) * Real.exp (-a * ((n:ℝ)*(η n)^4)))
      atTop (𝓝 0) := by
  have hnlim : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnlim
  · exact .of_forall fun n ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
  filter_upwards [traceNetMesh_inv_sq_le hpos hquartic, hquartic.eventually_ge_atTop (3/a),
    log_nat_tendsTo_infinity.eventually_gt_atTop 0, eventually_gt_atTop (0:ℕ)] with n hcap hq hl hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h₃ : 3 * Real.log n ≤ a * ((n:ℝ)*(η n)^4) := by
    convert mul_le_mul_of_nonneg_left ((le_div_iff₀ hl).mp hq) ha.le using 1
    field_simp
  have htail : Real.exp (-a*((n:ℝ)*(η n)^4)) ≤ ((n:ℝ)^3)⁻¹ := by
    calc
      _ ≤ Real.exp (-(3*Real.log n)) := Real.exp_le_exp.mpr (by linarith only [h₃])
      _ = ((n:ℝ)^3)⁻¹ := by
        rw [Real.exp_neg, ← Real.exp_log (pow_pos hn' 3), Real.log_pow]
        norm_num
  calc
    _ ≤ (n:ℝ)^2 * ((n:ℝ)^3)⁻¹ := mul_le_mul hcap htail (Real.exp_pos _).le (sq_nonneg _)
    _ = _ := by field_simp

end Papers.arxiv_2612_50207
