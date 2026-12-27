/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.GaussSum
import Papers.arxiv_2609_07802.Landau

/-!
# Second-order asymptotics of `c_m = (1/2)_m / m!`

With `q_m := π m c_m²` we prove `|q_m − (1 − 1/(4m) + 1/(32m²))| ≤ 3/m³` for `m ≥ 2`. The proof
telescopes `φ_m := log q_m + 1/(4m)`: the increments `φ_{m+1} − φ_m` are `O(m⁻⁴)` by the
logarithmic series with remainder, and `φ_m → 0` by Wallis' formula.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real Finset Filter Topology

/-- `q_m := π m c_m²`. -/
def qC (m : ℕ) : ℝ := π * m * halfCoeff m ^ 2

theorem qC_def (m : ℕ) : qC m = π * m * halfCoeff m ^ 2 := (rfl)

theorem qC_pos {m : ℕ} (hm : 1 ≤ m) : 0 < qC m := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  have := halfCoeff_pos m
  rw [qC_def]
  positivity

theorem qC_lt_one {m : ℕ} (hm : 1 ≤ m) : qC m < 1 := pi_mul_halfCoeff_sq_lt m hm

theorem qC_ge (m : ℕ) : (m : ℝ) / ((m : ℝ) + 1 / 2) ≤ qC m := by
  have h := halfCoeff_sq_ge m
  have hpi := Real.pi_pos
  rw [qC_def, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem tendsto_qC : Tendsto qC atTop (𝓝 1) := by
  have hlow : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1 / 2)) atTop (𝓝 1) := by
    have h := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (1 / 2 : ℝ)
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (Eventually.of_forall qC_ge) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact (qC_lt_one hm).le

theorem qC_succ {m : ℕ} (hm : 1 ≤ m) :
    qC (m + 1) = qC m * (((m : ℝ) + 1) / m) * ((2 * (m : ℝ) + 1) / (2 * m + 2)) ^ 2 := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  rw [qC_def, qC_def, halfCoeff_succ]
  push_cast
  field_simp

/-- `φ_m := log q_m + 1/(4m)`. -/
def phiC (m : ℕ) : ℝ := Real.log (qC m) + 1 / (4 * (m : ℝ))

theorem phiC_def (m : ℕ) : phiC m = Real.log (qC m) + 1 / (4 * (m : ℝ)) := (rfl)

theorem tendsto_phiC : Tendsto phiC atTop (𝓝 0) := by
  have h1 : Tendsto (fun m ↦ Real.log (qC m)) atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_qC
    rw [Real.log_one] at this
    exact this
  have h2 : Tendsto (fun m : ℕ ↦ 1 / (4 * (m : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 4
    rw [zero_div] at this
    refine this.congr fun m ↦ ?_
    ring
  have := h1.add h2
  rw [add_zero] at this
  exact this.congr fun m ↦ (phiC_def m).symm

/-- The increment `φ_{m+1} − φ_m` in terms of `z = 1/(m+1)`. -/
private theorem phiC_succ_sub_eq {m : ℕ} (hm : 1 ≤ m) :
    phiC (m + 1) - phiC m = 2 * Real.log (1 - 1 / ((m : ℝ) + 1) / 2) -
      Real.log (1 - 1 / ((m : ℝ) + 1)) + 1 / ((m : ℝ) + 1) / 4 -
      1 / ((m : ℝ) + 1) / (4 * (1 - 1 / ((m : ℝ) + 1))) := by
  set z : ℝ := 1 / ((m : ℝ) + 1) with hz
  have hq := qC_pos hm
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [phiC_def, phiC_def, qC_succ hm, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have e1 : ((m : ℝ) + 1) / m = (1 - z)⁻¹ := by
    rw [hz]
    field_simp
    ring_nf
    field_simp
  have e2 : (2 * (m : ℝ) + 1) / (2 * m + 2) = 1 - z / 2 := by
    rw [hz]
    field_simp
    ring
  have e3 : z / (4 * (1 - z)) = 1 / (4 * (m : ℝ)) := by
    rw [hz]
    field_simp
    ring_nf
    field_simp
  have e4 : z / 4 = 1 / (4 * (((m + 1 : ℕ) : ℝ))) := by
    rw [hz]
    push_cast
    field_simp
  rw [e1, e2, e3, e4, Real.log_inv]
  push_cast
  ring

/-- For `0 < z ≤ 1/2`: `|2 log(1 − z/2) − log(1 − z) + z/4 − z/(4(1 − z))| ≤ 3 z⁴`, by the
logarithmic series with remainder. -/
private theorem abs_log_combo_le {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) :
    |2 * Real.log (1 - z / 2) - Real.log (1 - z) + z / 4 - z / (4 * (1 - z))| ≤ 3 * z ^ 4 := by
  have hA := Real.abs_log_sub_add_sum_range_le (x := z / 2)
    (by rw [abs_of_pos (by positivity)]; linarith) 3
  have hB := Real.abs_log_sub_add_sum_range_le (x := z)
    (by rw [abs_of_pos hz0]; linarith) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_of_pos hz0,
    abs_of_pos (half_pos hz0)] at hA hB
  norm_num at hA hB
  have hb1 : (z / 2) ^ 4 / (1 - z / 2) ≤ z ^ 4 / 12 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [pow_pos hz0 4]
  have hb2 : z ^ 4 / (1 - z) ≤ 2 * z ^ 4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_pos hz0 4]
  have hb3 : z ^ 4 / (4 * (1 - z)) ≤ z ^ 4 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [pow_pos hz0 4]
  have hb3' : 0 ≤ z ^ 4 / (4 * (1 - z)) := by
    apply div_nonneg (by positivity); linarith
  have hpoly : -2 * (z / 2 + (z / 2) ^ 2 / 2 + (z / 2) ^ 3 / 3) + (z + z ^ 2 / 2 + z ^ 3 / 3)
      + z / 4 - z / (4 * (1 - z)) = -(z ^ 4 / (4 * (1 - z))) := by
    have : 1 - z ≠ 0 := by linarith
    field_simp
    ring
  obtain ⟨hA1, hA2⟩ := abs_le.mp hA
  obtain ⟨hB1, hB2⟩ := abs_le.mp hB
  rw [abs_le]
  constructor <;> nlinarith [pow_pos hz0 4]

/-- The telescoping step `|φ_{m+1} − φ_m| ≤ 3/(m+1)⁴`. -/
theorem abs_phiC_succ_sub_le {m : ℕ} (hm : 1 ≤ m) :
    |phiC (m + 1) - phiC m| ≤ 3 / ((m : ℝ) + 1) ^ 4 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hz1 : 1 / ((m : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hfinal : 3 / ((m : ℝ) + 1) ^ 4 = 3 * (1 / ((m : ℝ) + 1)) ^ 4 := by
    field_simp
  rw [phiC_succ_sub_eq hm, hfinal]
  exact abs_log_combo_le (by positivity) hz1

theorem three_div_le_sub {m : ℕ} (hm : 1 ≤ m) :
    3 / ((m : ℝ) + 1) ^ 4 ≤ 1 / (m : ℝ) ^ 3 - 1 / ((m : ℝ) + 1) ^ 3 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  have e : (1 * ((m : ℝ) + 1) ^ 3 - (m : ℝ) ^ 3 * 1) * ((m : ℝ) + 1) ^ 4 -
      3 * ((m : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 3) =
      ((m : ℝ) + 1) ^ 3 * (6 * (m : ℝ) ^ 2 + 4 * m + 1) := by ring
  nlinarith [e, show 0 ≤ ((m : ℝ) + 1) ^ 3 * (6 * (m : ℝ) ^ 2 + 4 * m + 1) by positivity]

theorem abs_phiC_sub_le {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    |phiC m - phiC N| ≤ 1 / (m : ℝ) ^ 3 - 1 / (N : ℝ) ^ 3 := by
  induction N, hmN using Nat.le_induction with
  | base => simp
  | succ N hmN ih =>
    have h1 := abs_phiC_succ_sub_le (hm.trans hmN)
    have h2 := three_div_le_sub (hm.trans hmN)
    have : |phiC m - phiC (N + 1)| ≤ |phiC m - phiC N| + |phiC (N + 1) - phiC N| := by
      have := abs_sub_le (phiC m) (phiC N) (phiC (N + 1))
      rwa [abs_sub_comm (phiC N)] at this
    push_cast
    linarith

theorem abs_phiC_le {m : ℕ} (hm : 1 ≤ m) : |phiC m| ≤ 1 / (m : ℝ) ^ 3 := by
  have hlim : Tendsto (fun N ↦ |phiC m - phiC N|) atTop (𝓝 |phiC m - 0|) :=
    (tendsto_const_nhds.sub tendsto_phiC).abs
  rw [sub_zero] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop m] with N hN
  have := abs_phiC_sub_le hm hN
  have : 0 ≤ 1 / (N : ℝ) ^ 3 := by positivity
  linarith

/-- Third-order Taylor bound for `exp`: `|e^u − (1 + u + u²/2)| ≤ (4/18)|u|³` for `|u| ≤ 1`. -/
private theorem abs_exp_sub_quad_le {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ |u| ^ 3 * (4 / 18) := by
  have hexp := Real.exp_bound (x := u) hu (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp
  norm_num at hexp
  convert hexp using 2
  ring

/-- Triangle inequality for the `φ`-part of the expansion of `q_m`. -/
private theorem abs_phi_part_le (φ w : ℝ) (hw0 : 0 < w) :
    |φ + (φ ^ 2 - φ * w / 2) / 2| ≤ |φ| + (|φ| ^ 2 + |φ| * w / 2) / 2 := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_div, abs_two]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine (abs_sub _ _).trans (add_le_add (by rw [abs_pow]) ?_)
  rw [abs_div, abs_mul, abs_two, abs_of_pos hw0]

/-- **Second-order expansion of `c_m`**: `|π m c_m² − (1 − 1/(4m) + 1/(32m²))| ≤ 3/m³`
for `m ≥ 2`. -/
theorem abs_qC_sub_le {m : ℕ} (hm : 2 ≤ m) :
    |qC m - (1 - 1 / (4 * (m : ℝ)) + 1 / (32 * (m : ℝ) ^ 2))| ≤ 3 / (m : ℝ) ^ 3 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set w : ℝ := 1 / (m : ℝ) with hw
  have hw0 : 0 < w := by positivity
  have hw2 : w ≤ 1 / 2 := by
    rw [hw, div_le_div_iff₀ hm0 (by norm_num)]
    linarith
  set φ := phiC m with hφ_def
  have hφ : |φ| ≤ w ^ 3 := by
    have := abs_phiC_le (by omega : 1 ≤ m)
    rwa [hw, div_pow, one_pow]
  set u := φ - w / 4 with hu
  have hq : qC m = Real.exp u := by
    have hq0 := qC_pos (by omega : 1 ≤ m)
    rw [hu, hφ_def, phiC_def, hw, show 1 / (4 * (m : ℝ)) = 1 / (m : ℝ) / 4 by ring,
      add_sub_cancel_right, Real.exp_log hq0]
  have hu_abs : |u| ≤ w / 2 := by
    have : w ^ 3 ≤ w / 4 := by nlinarith [pow_pos hw0 2]
    calc |u| ≤ |φ| + |w / 4| := by rw [hu]; exact abs_sub _ _
      _ ≤ w ^ 3 + w / 4 := by rw [abs_of_pos (by linarith : (0 : ℝ) < w / 4)]; linarith
      _ ≤ w / 2 := by linarith
  have hE := abs_exp_sub_quad_le (u := u) (by linarith [hu_abs])
  have hu3 : |u| ^ 3 ≤ (w / 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hu_abs 3
  have hφ1 : |φ| ≤ 1 := by
    have := pow_le_pow_left₀ hw0.le hw2 3
    norm_num at this
    linarith
  have hφ2 : |φ| ^ 2 ≤ |φ| := by nlinarith [abs_nonneg φ]
  have hkey : qC m - (1 - 1 / (4 * (m : ℝ)) + 1 / (32 * (m : ℝ) ^ 2)) =
      (Real.exp u - (1 + u + u ^ 2 / 2)) + (φ + (φ ^ 2 - φ * w / 2) / 2) := by
    rw [hq, hu, hw]
    field_simp
    ring
  have h3 : 3 / (m : ℝ) ^ 3 = 3 * w ^ 3 := by rw [hw]; field_simp
  rw [hkey, h3]
  have hsplit := (abs_add_le (Real.exp u - (1 + u + u ^ 2 / 2)) _).trans
    (add_le_add le_rfl (abs_phi_part_le φ w hw0))
  have : |φ| * w / 2 ≤ w ^ 3 / 4 := by nlinarith [abs_nonneg φ]
  nlinarith [pow_pos hw0 3, abs_nonneg φ]

end Papers.arxiv_2609_07802
