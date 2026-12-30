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

public import Papers.quantum_learning_and_measurement.ResetBridgeClockBudget

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharp upper limits on universal guarantees after shortening the lifetime
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


open QuantumLearning.GuardedPhase Phase.UnitaryMemory
namespace Precision.Clock

variable {M : ℕ} {L : Set (List ℕ)} {t : ℝ}


open Filter Topology

lemma spin_power (M : ℕ) (t : ℝ) : (spin t)^M = spin (M*t) := by
  rw [spin,spin,← Complex.exp_natCast_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]

lemma chord (x : ℝ) : ‖spin x - 1‖/2 = |Real.sin (x/2)| := by
  have h : (‖spin x - 1‖/2)^2 = |Real.sin (x/2)|^2 := by
    rw [div_pow,Complex.sq_norm,sq_abs,Real.sin_sq_eq_half_sub,
      show 2*(x/2)=x by ring,Complex.normSq_apply]
    simp [spin,Complex.exp_re,Complex.exp_im]
    linarith only [Real.sin_sq_add_cos_sq x]
  exact (sq_eq_sq₀ (by positivity) (abs_nonneg _)).mp h

theorem power_gap (M : ℕ) (t : ℝ) :
    phaseGap M (X 0) (X t) branch = |Real.sin (M*t/2)| := by
  have he : spin 0 = 1 := by simp [spin]
  rw [phaseGap,spin_read,spin_read,he,one_pow,spin_power,chord]

theorem all_contrast (M : ℕ) (t : ℝ) :
    |Real.sin (M*t/2)| ≤ tAll channelSpace M (X 0) (X t) := by
  rw [← power_gap]
  exact (branch_cross.le_tCross M channel_traceless _ _).trans
    (tCross_le_tAll M channel_traceless (valid 0) (valid t))

theorem contrast_obstruction (hl : Schedules M L) (hm : 0 < M) {c : ℝ}
    (hc : ∀ᶠ t : ℝ in 𝓝[>] 0,
      c * tAll channelSpace M (X 0) (X t) ≤ archiveValue channelSpace L (X 0) (X t)) :
    c ≤ Real.sqrt (weight L)/M := by
  by_cases hh : 0 ≤ c
  case neg => exact (le_of_not_ge hh).trans (by positivity)
  have hd : HasDerivAt (fun t : ℝ => c*Real.sin (M*t/2)) (c*(M/2:ℝ)) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_mul (M:ℝ)).div_const 2).sin.const_mul c)
  have hi : c*((M:ℝ)/2) ≤ Real.sqrt (weight L)/2 := by
    refine le_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [hc,self_mem_nhdsWithin] with t ht hp
    have ht' : 0 < t := hp
    simp only [smul_eq_mul,zero_add,mul_zero,zero_div,Real.sin_zero,sub_zero]
    rw [inv_mul_le_iff₀ ht']
    have h := ht.trans (archive_bound hl hm t)
    rw [abs_of_pos ht',mul_div_assoc] at h
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (all_contrast M t)) hh).trans h
  rw [le_div_iff₀ (Nat.cast_pos.mpr hm)]
  linarith only [hi]

theorem sharp_limits (hl : Schedules M L) (hm : 0 < M) {q c : ℝ}
    (hj : q * jAll channelSpace M (X 0) (D 0) ≤ optimum channelSpace X L 1)
    (ht : ∀ t, c * tAll channelSpace M (X 0) (X t) ≤ archiveValue channelSpace L (X 0) (X t)) :
    q ≤ weight L/(M:ℝ)^2 ∧ c ≤ Real.sqrt (weight L)/M :=
  ⟨information_obstruction hl hm hj,contrast_obstruction hl hm (Eventually.of_forall ht)⟩

end Precision.Clock
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
