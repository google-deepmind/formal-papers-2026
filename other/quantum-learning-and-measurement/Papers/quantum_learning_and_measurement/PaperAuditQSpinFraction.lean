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

public import Papers.quantum_learning_and_measurement.PaperAuditQSpinLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Ratios to the unrestricted optimum in passage 26 -/

open Filter Topology QuantumLearning.GuardedPhase QuantumLearning.GuardedPhase.Visibility
noncomputable section
namespace QuantumLearning.PaperAuditQ.Spin

theorem protected_fraction {v : ℝ} (hv : Valid v) :
    Tendsto (fun m : ℕ => uniformH m (noise v)^2 / uniformJ m v)
      atTop (𝓝 ((Real.exp 1)⁻¹)) := by
  have hv' := hv.1
  have hq : 0 < 1-v^2 := by nlinarith only [hv.1,hv.2]
  have h := (fixed_visibility_protected hv).div (fixed_visibility_joint hv) (by positivity)
  rw [show v^2 / (Real.exp 1 * (1-v^2)) / (v^2/(1-v^2)) = (Real.exp 1)⁻¹ by
    have := Real.exp_pos 1
    field_simp] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact div_div_div_cancel_right₀ (by positivity : (m:ℝ) ≠ 0) _ _

theorem reset_fraction {v : ℝ} (hv : Valid v) :
    Tendsto (fun m : ℕ => bellman v m m / uniformJ m v)
      atTop (𝓝 (resetFraction (1-v^2))) := by
  have hv' := hv.1
  have hq : 0 < 1-v^2 := by nlinarith only [hv.1,hv.2]
  have h := (uncapped_reset_rate hv).div (fixed_visibility_joint hv) (by positivity)
  have he : v^2 * cutoff v * (1-(1-v^2))^(cutoff v - 1) / (v^2/(1-v^2)) =
      resetFraction (1-v^2) := by
    change _ = (cutoff v:ℝ)*(1-v^2)*(1-(1-v^2))^(cutoff v-1)
    field_simp
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact div_div_div_cancel_right₀ (by positivity : (m:ℝ) ≠ 0) _ _

theorem iterated_reset_limit :
    Tendsto (fun q : ℝ => limUnder atTop
      (fun m : ℕ => bellman (√(1-q)) m m / uniformJ m (√(1-q))))
      (𝓝[>] 0) (𝓝 ((Real.exp 1)⁻¹)) := by
  refine reset_fraction_limit.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with q hq
  have hq' := sub_pos.mpr hq.2
  have hv : Valid (√(1-q)) := ⟨Real.sqrt_pos.mpr hq',
    by nlinarith only [Real.sq_sqrt hq'.le,hq.1]⟩
  rw [(reset_fraction hv).limUnder_eq,Real.sq_sqrt hq'.le,sub_sub_cancel]


/-- In the fixed-length experiment in the Article, independent readouts
approach the joint optimum as visibility decreases to zero. -/
theorem independent_fraction {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun v : ℝ => (m:ℝ)*v^2 / uniformJ m v) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hq : Tendsto (fun v : ℝ => 1-v^2) (𝓝[>] 0) (𝓝 1) := by
    simpa using (h.pow 2).const_sub 1
  have hc : Tendsto (fun v : ℝ => uniformH m (noise v)^2 / uniformJ m v)
      (𝓝[>] 0) (𝓝 ((finiteFactor m)⁻¹)) := by
    rw [finiteFactor_formula (by omega),inv_inv]
    exact small_visibility_limit hm
  have hh := (hc.mul_const (finiteFactor m)).mul hq
  rw [inv_mul_cancel₀ (finiteFactor_pos m).ne',one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with v hv
  have hp : Valid v := ⟨hv.1,by linarith [hv.2]⟩
  have hne : 1 ≤ noise v := (one_le_div (sq_pos_of_pos hv.1)).mpr
      (by nlinarith only [hv.1,hv.2])
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hk : 0 < k := by omega
  have he := uniform_identity hk (noise_pos hp)
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) hne)
  have hn : noise v * v^2 = 1-v^2 := div_mul_cancel₀ _ (sq_pos_of_pos hv.1).ne'
  rw [Nat.cast_succ,← he,← hn]
  ring


end QuantumLearning.PaperAuditQ.Spin
end

end Papers.quantum_learning_and_measurement
