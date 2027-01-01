/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.GuardedPhaseSharp
public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Three distinct limits in passage 26

The call budget is fixed in the first limit. In the second the visibility
is fixed. For resets I let the budget grow before taking the noise to zero.
-/

open Filter Topology
open QuantumLearning.GuardedPhase QuantumLearning.GuardedPhase.Visibility

noncomputable section
namespace QuantumLearning.PaperAuditQ

/-- Explicit lower and upper estimates on the ratio to the joint optimum.
The comparison uses the actual supremum over joint tests in both bounds. -/
theorem small_visibility_ratio {k : ℕ} (hk : 0 < k) {v : ℝ} (hv : Valid v)
    (hl : 1 ≤ (k : ℝ) * noise v) :
    (finiteFactor (k+1))⁻¹ ≤ uniformH (k+1) (noise v)^2 / uniformJ (k+1) v ∧
    uniformH (k+1) (noise v)^2 / uniformJ (k+1) v ≤
      (finiteFactor (k+1))⁻¹ / (1-v^2) := by
  have hc := finite_joint (α := Fin (k+1)) (v := fun _ => v) (d := fun _ => 1)
    (fun _ => hv) (fun _ => zero_le_one)
  have hlower := independent_uniform (k+1) hv
  have hupper := hc.2.1.trans hc.2.2
  rw [Fintype.card_fin] at hupper
  have hv0 := hv.1
  have hj : 0 < uniformJ (k+1) v := lt_of_lt_of_le (by positivity) hlower
  have hf := finiteFactor_pos (k+1)
  have hq : 0 < 1-v^2 := by nlinarith only [hv.1,hv.2]
  constructor
  · rw [le_div_iff₀ hj,inv_mul_le_iff₀ hf]
    exact hupper
  · have he := uniform_formula hk hv hl
    have hc' := finiteFactor_formula (m := k+1) (by omega)
    rw [Nat.add_sub_cancel,Nat.cast_succ] at hc'
    rw [he,hc',inv_inv,div_le_div_iff₀ hj hq,div_mul_cancel₀ _ hq.ne',mul_comm _ (uniformJ _ _)]
    rw [Nat.cast_succ] at hlower
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_right hlower
      (pow_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))) k)

/-- Small visibility at any fixed length of at least two. -/
theorem small_visibility_limit {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun v : ℝ => uniformH m (noise v)^2 / uniformJ m v)
      (𝓝[>] 0) (𝓝 ((1-(m:ℝ)⁻¹)^(m-1))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hk : 0 < k := by omega
  have h : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hq : Tendsto (fun v : ℝ => 1-v^2) (𝓝[>] 0) (𝓝 1) := by
    simpa using (h.pow 2).const_sub 1
  have he : ∀ᶠ v : ℝ in 𝓝[>] 0,
      (finiteFactor (k+1))⁻¹ ≤ uniformH (k+1) (noise v)^2 / uniformJ (k+1) v ∧
      uniformH (k+1) (noise v)^2 / uniformJ (k+1) v ≤
        (finiteFactor (k+1))⁻¹ / (1-v^2) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with v hv
    have hc : 1 ≤ noise v := (one_le_div (sq_pos_of_pos hv.1)).mpr
      (by nlinarith only [hv.1,hv.2])
    exact small_visibility_ratio hk ⟨hv.1,by linarith [hv.2]⟩
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) hc)
  have hlim := (tendsto_const_nhds (x := (finiteFactor (k+1))⁻¹)).div hq one_ne_zero
  rw [div_one] at hlim
  have hlim' := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (he.mono fun _ ha => ha.1) (he.mono fun _ ha => ha.2)
  rwa [finiteFactor_formula (by omega : 0 < k+1), inv_inv] at hlim'

/-- The reciprocal of the comparison constant approaches the uniform fraction. -/
theorem fraction_limit :
    Tendsto (fun m : ℕ => (finiteFactor m)⁻¹) atTop (𝓝 ((Real.exp 1)⁻¹)) := by
  refine ((factor_limit.inv₀ (Real.exp_pos _).ne').comp (tendsto_sub_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  simp only [Function.comp_apply,Nat.sub_add_cancel hm]

/-- Information per call at a fixed, strictly interior visibility. -/
theorem fixed_visibility_protected {v : ℝ} (hv : Valid v) :
    Tendsto (fun m : ℕ => uniformH m (noise v)^2 / (m:ℝ))
      atTop (𝓝 (v^2 / (Real.exp 1 * (1-v^2)))) := by
  have hl : Tendsto (fun m : ℕ => ((m-1:ℕ):ℝ) * noise v) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)).atTop_mul_const (noise_pos hv)
  have hlim := fraction_limit.const_mul (v^2 / (1-v^2))
  rw [show v^2/(1-v^2)*(Real.exp 1)⁻¹ = v^2 / (Real.exp 1 * (1-v^2)) by
    simp only [div_eq_mul_inv,mul_inv_rev, mul_assoc]] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2,hl.eventually_ge_atTop 1] with m hm h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  change 1 ≤ (k:ℝ) * noise v at h
  rw [uniform_formula (by omega : 0 < k) hv h,finiteFactor_formula (by omega : 0 < k+1),
    Nat.add_sub_cancel,Nat.cast_succ,inv_inv]
  have hq : 0 < 1-v^2 := by nlinarith only [hv.1,hv.2]
  field_simp


/-- The Bellman optimum when the only cap is the entire remaining budget. -/
theorem uncapped_reset_rate {v : ℝ} (hv : Valid v) :
    Tendsto (fun m : ℕ => bellman v m m / (m:ℝ)) atTop
      (𝓝 (v^2 * cutoff v * (1-(1-v^2))^(cutoff v-1))) := by
  let k := cutoff v
  let R := v^2 * k * (1-(1-v^2))^(k-1)
  have hd := ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop ((k:ℝ)*R)).const_sub R
  rw [sub_zero] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hd tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop k] with m hm
    have hm' : 0 < m := (cutoff_positive hv).trans_le hm
    have he : period m v = k := (period_eq hv m).trans (min_eq_right hm)
    have hR : price m v = R := by rw [price_eq,he]
    have h := ((visible hv).error hm' m).2
    rw [he,hR] at h
    rw [le_div_iff₀ (by positivity : 0 < (m:ℝ)),sub_mul,
      div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
    linarith only [h]
  · filter_upwards [eventually_ge_atTop k] with m hm
    have hm' : 0 < m := (cutoff_positive hv).trans_le hm
    have he : period m v = k := (period_eq hv m).trans (min_eq_right hm)
    have h := (visible hv).bellman_upper hm' m
    rw [price_eq,he] at h
    exact (div_le_iff₀ (by positivity : 0 < (m:ℝ))).mpr (h.trans_eq (mul_comm _ _))

/-- `resetFraction` has type `ℝ` in the companion construction. -/
def resetFraction (q : ℝ) : ℝ :=
  let k := ⌊1/q⌋₊
  k*q*(1-q)^(k-1)

/-- The integer part is retained in the second limit. -/
theorem rounded_reset_bounds {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    let k := ⌊1/q⌋₊
    (1-q)*(finiteFactor k)⁻¹ ≤ resetFraction q ∧
      resetFraction q ≤ (finiteFactor (k+1))⁻¹ / (1-q) := by
  let k := ⌊1/q⌋₊
  have hk : 0 < k := Nat.floor_pos.mpr ((one_le_div hq).mpr hq'.le)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have ha : (k:ℝ)*q ≤ 1 := (le_div_iff₀ hq).mp (Nat.floor_le (by positivity))
  have hb : 1 < ((k:ℝ)+1)*q := (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one (1/q))
  have h1 : q ≤ (k:ℝ)⁻¹ := by
    rw [← one_div,le_div_iff₀ hk',mul_comm]
    exact ha
  have h2 : ((k:ℝ)+1)⁻¹ ≤ q := by
    rw [← one_div,div_le_iff₀ (by positivity : 0 < (k:ℝ)+1),mul_comm]
    exact hb.le
  have h3 : 0 ≤ 1-(k:ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hk))
  have hp := sub_pos.mpr hq'
  change (1-q)*(finiteFactor k)⁻¹ ≤ (k:ℝ)*q*(1-q)^(k-1) ∧
    (k:ℝ)*q*(1-q)^(k-1) ≤ (finiteFactor (k+1))⁻¹ / (1-q)
  rw [finiteFactor_formula hk,finiteFactor_formula (Nat.succ_pos k),
    inv_inv,inv_inv,Nat.cast_succ,Nat.succ_sub_one]
  constructor
  · exact mul_le_mul (by linarith only [hb]) (pow_le_pow_left₀ h3
      (sub_le_sub_left h1 1) _) (pow_nonneg h3 _) (by positivity)
  · rw [le_div_iff₀ hp, mul_assoc,← pow_succ,Nat.sub_add_cancel hk]
    exact (mul_le_of_le_one_left (pow_nonneg hp.le _) ha).trans
      (pow_le_pow_left₀ hp.le (sub_le_sub_left h2 1) _)

/-- The asymptotic reset rate as a fraction of the unrestricted per-call
benchmark tends to 1/e, with q tending to zero through positive reals. -/
theorem reset_fraction_limit :
    Tendsto resetFraction (𝓝[>] 0) (𝓝 ((Real.exp 1)⁻¹)) := by
  have hk : Tendsto (fun q : ℝ => ⌊1/q⌋₊) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  have h : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hq := h.const_sub 1
  rw [sub_zero] at hq
  have hlow := hq.mul (fraction_limit.comp hk)
  have hhigh := (fraction_limit.comp ((tendsto_add_atTop_nat 1).comp hk)).div hq one_ne_zero
  rw [one_mul] at hlow
  rw [div_one] at hhigh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with q hq
    exact (rounded_reset_bounds hq.1 hq.2).1
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with q hq
    exact (rounded_reset_bounds hq.1 hq.2).2


end QuantumLearning.PaperAuditQ
end

end Papers.quantum_learning_and_measurement
